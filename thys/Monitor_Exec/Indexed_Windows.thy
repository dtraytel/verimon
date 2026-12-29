(*<*)
theory Indexed_Windows
  imports Window_Dispatch Indexed_Tables Tuple_Trie
begin
(*>*)



section \<open>Indexed Since and Until structures\<close>

text \<open>A window keeps its union as an indexed table, which a join probes directly.  Forgetting
  the indices (@{text isw_abs}) gives @{theory Monitor_Exec.Closed_Left_Windows}.\<close>

subsection \<open>Which windows keep their indices\<close>

text \<open>A window's table comes with a gauge, three numbers @{text n}, @{text d} and @{text t}: its
  size at the last count, and the numbers of tuples that have left it and of time points that have
  passed since.  The table is counted when the first tuple leaves (until then @{text n} is 0), and
  again when as many tuples have left as it had.  Only the choice of indices depends on the
  gauge.\<close>

datatype wtab = WTab (wit: itable) nat nat nat

definition wtab :: "utable \<Rightarrow> wtab" where
  "wtab T = WTab (itab T) 0 0 0"

definition wset :: "wtab \<Rightarrow> utable" where
  "wset A = iset (wit A)"

fun wins :: "event_data tuple \<Rightarrow> wtab \<Rightarrow> wtab" where
  "wins x (WTab A n d t) = WTab (iins x A) n d t"

fun wdel :: "event_data tuple \<Rightarrow> wtab \<Rightarrow> wtab" where
  "wdel x (WTab A n d t) = WTab (idel x A) n (Suc d) t"

fun wadd :: "utable \<Rightarrow> wtab \<Rightarrow> wtab" where
  "wadd X (WTab A n d t) = WTab (iadd X A) n d t"

fun wsub :: "utable \<Rightarrow> wtab \<Rightarrow> wtab" where
  "wsub D (WTab A n d t) = WTab (isub D A) n (d + card D) t"

fun wclear :: "wtab \<Rightarrow> wtab" where
  "wclear (WTab A n d t) = WTab (itab {}) n (d + card (iset A)) t"

lemma wset_wtab[simp]: "wset (wtab T) = T"
  by (simp add: wset_def wtab_def)

lemma wset_wins[simp]: "wset (wins x A) = Set.insert x (wset A)"
  by (cases A) (simp add: wset_def)

lemma wset_wdel[simp]: "wset (wdel x A) = Set.remove x (wset A)"
  by (cases A) (simp add: wset_def)

lemma wset_wadd[simp]: "wset (wadd X A) = wset A \<union> X"
  by (cases A) (simp add: wset_def)

lemma wset_wsub[simp]: "wset (wsub D A) = wset A - D"
  by (cases A) (simp add: wset_def)

lemma wset_wclear[simp]: "wset (wclear A) = {}"
  by (cases A) (simp add: wset_def)

text \<open>The buckets of an index leave together.  Their number of tuples is counted bucket by bucket,
  as they are removed.\<close>

definition bucket_sizes :: "('k, utable) mapping \<Rightarrow> nat" where
  "bucket_sizes M = (\<Sum>k \<in> Mapping.keys M. card (the (Mapping.lookup M k)))"

fun wsub_idx :: "('k, utable) mapping \<Rightarrow> wtab \<Rightarrow> wtab" where
  "wsub_idx M (WTab A n d t) = WTab (isub (set_of_idx M) A) n (d + bucket_sizes M) t"

lemma wset_wsub_idx[simp]: "wset (wsub_idx M A) = wset A - set_of_idx M"
  by (cases A) (simp add: wset_def)

lemma bucket_sizes_RBT:
  fixes t :: "('k :: ccompare, utable) mapping_rbt"
  assumes "ID CCOMPARE('k) \<noteq> None"
  shows "bucket_sizes (RBT_Mapping t) = (\<Sum>p\<leftarrow>RBT_Mapping2.entries t. card (snd p))"
proof -
  let ?es = "RBT_Mapping2.entries t"
  have d: "distinct (map fst ?es)" using assms
    by transfer (auto simp: ord.is_rbt_rbt_sorted
        intro!: linorder.distinct_entries[OF comparator.linorder[OF ID_ccompare']])
  have l: "Mapping.lookup (RBT_Mapping t) = map_of ?es"
    using assms by (simp add: lookup_Mapping_code(1) fun_eq_iff del: RBT_Mapping_def)
  have k: "Mapping.keys (RBT_Mapping t) = set (map fst ?es)"
    by (simp add: Mapping.keys_dom_lookup l dom_map_of_conv_image_fst del: RBT_Mapping_def)
  have "bucket_sizes (RBT_Mapping t) = (\<Sum>k\<leftarrow>map fst ?es. card (the (map_of ?es k)))"
    unfolding bucket_sizes_def k l using d by (rule sum.distinct_set_conv_list)
  also have "\<dots> = (\<Sum>p\<leftarrow>?es. card (snd p))"
    using d by (auto simp: comp_def intro!: arg_cong[of _ _ sum_list] map_cong)
  finally show ?thesis .
qed

lemma fold_wsub_buckets:
  "fold (\<lambda>p. wsub (snd p)) xs (WTab A n d t) =
    WTab (isub (\<Union>(snd ` set xs)) A) n (d + (\<Sum>p\<leftarrow>xs. card (snd p))) t"
  by (induct xs arbitrary: A d) (auto simp: isub_isub)

declare [[code drop: wsub_idx]]

lemma wsub_idx_code[code]:
  fixes t :: "('k :: ccompare, utable) mapping_rbt"
  shows "wsub_idx (RBT_Mapping t) A = (case ID CCOMPARE('k) of
      None \<Rightarrow> Code.abort (STR ''wsub_idx RBT_Mapping: ccompare = None'')
        (\<lambda>_. wsub_idx (RBT_Mapping t) A)
    | Some _ \<Rightarrow> fold (\<lambda>p. wsub (snd p)) (RBT_Mapping2.entries t) A)"
proof (cases "ID CCOMPARE('k)")
  case (Some c)
  have "set_of_idx (RBT_Mapping t) = \<Union>(snd ` set (RBT_Mapping2.entries t))"
    using set_of_idx_code[of t] Some by simp
  with Some show ?thesis
    by (cases A) (simp add: fold_wsub_buckets bucket_sizes_RBT del: RBT_Mapping_def)
qed simp

text \<open>An index saves a join the scan of the window, and costs an update for each tuple that enters
  or leaves.  It pays if the window takes many time points to exchange its tuples.  What counts is
  the tuples that leave: as long as none do, each tuple enters an index once, so a window that
  grows keeps its indices from the start.  They are forgotten when a count comes less than 64 time
  points after the one before or after the start, and built again when 64 time points have passed
  since a count.  Where every time point probes the window, an index pays from about 30 time points
  on; the larger number bounds what an index costs that few joins probe.  A later count forgets only
  the clusterings that are not asked for at present, and between two counts the window gets those that
  are asked for but keeps the others, too.  So between two times that an index is built, as many
  tuples leave as the window had.  The cost of building thus stays within a constant factor of the
  window's own changes, however the rate of change and the requests vary.\<close>

text \<open>Without its aggregations, the whole window is read at every time point.  So they pay much earlier
  than an index: a window that exchanges its tuples in 8 time points or more keeps them.  In a faster one,
  their updates cost up to twice the time of the aggregation.  Of the requests, @{text agg_only} selects the
  aggregations and the derived tables that lead to them.\<close>

fun agg_only :: "ireq list \<Rightarrow> ireq list" where
  "agg_only [] = []"
| "agg_only (IReq (KAgg p) q # rq) = IReq (KAgg p) (Some []) # agg_only rq"
| "agg_only (IReq f (Some q) # rq) =
     (case agg_only q of [] \<Rightarrow> [] | q' \<Rightarrow> [IReq f (Some q')]) @ agg_only rq"
| "agg_only (IReq f None # rq) = agg_only rq"

definition worth :: "nat \<Rightarrow> ireq list \<Rightarrow> ireq list" where
  "worth t rq = (if t < 8 then [] else if t < 64 then agg_only rq else rq)"

fun wtune :: "ireq list \<Rightarrow> wtab \<Rightarrow> wtab" where
  "wtune rq (WTab A n d t) = (let t = Suc t in
     if 0 < d \<and> n \<le> d then WTab (iensure (worth t rq) A) (max 1 (card (iset A))) 0 0
     else WTab (iextend (if 0 < n then worth t rq else rq) A) n d t)"

lemma wset_wtune[simp]: "wset (wtune rq A) = wset A"
  by (cases A) (simp add: wset_def Let_def)

subsection \<open>Count set\<close>

text \<open>The counts are kept in a hash trie.  One descent changes a tuple's count and tells whether the
  tuple enters or leaves the table.\<close>

type_synonym icntset = "nat ttrie \<times> wtab"

definition icnt_abs :: "icntset \<Rightarrow> cntset" where
  "icnt_abs cc = (tmap (fst cc), wset (snd cc))"

fun cnt_up :: "nat option \<Rightarrow> nat option" where
  "cnt_up None = Some 1"
| "cnt_up (Some n) = Some (n + 1)"

fun cnt_down :: "nat option \<Rightarrow> nat option" where
  "cnt_down None = None"
| "cnt_down (Some n) = (if n \<le> 1 then None else Some (n - 1))"

definition icnt_add1 :: "event_data tuple \<Rightarrow> icntset \<Rightarrow> icntset" where
  "icnt_add1 t cc = (case cc of (c, s) \<Rightarrow> case tupdate cnt_up t c of (e, c) \<Rightarrow>
     (c, case e of None \<Rightarrow> wins t s | Some n \<Rightarrow> s))"

definition icnt_del1 :: "event_data tuple \<Rightarrow> icntset \<Rightarrow> icntset" where
  "icnt_del1 t cc = (case cc of (c, s) \<Rightarrow> case tupdate cnt_down t c of (e, c) \<Rightarrow>
     (c, case e of None \<Rightarrow> s | Some n \<Rightarrow> if n \<le> 1 then wdel t s else s))"

definition icnt_add :: "event_data table \<Rightarrow> icntset \<Rightarrow> icntset" where
  "icnt_add T cc = fold icnt_add1 (csl T) cc"

definition icnt_del :: "event_data table \<Rightarrow> icntset \<Rightarrow> icntset" where
  "icnt_del T cc = fold icnt_del1 (csl T) cc"

subsection \<open>Window for closed left operands\<close>

type_synonym iswaux = "ts \<times> (ts \<times> event_data table) queue \<times> (ts \<times> event_data table) queue \<times> icntset"

definition isw_abs :: "iswaux \<Rightarrow> swaux" where
  "isw_abs aux = (case aux of (t, pend, win, cc) \<Rightarrow> (t, pend, win, icnt_abs cc))"

definition isw_emb :: "swaux \<Rightarrow> iswaux" where
  "isw_emb aux = (case aux of (t, pend, win, c, s) \<Rightarrow> (t, pend, win, TNil, wtab s))"

text \<open>The windows are created without tuples.  One that has counts would keep its structure without
  indices.\<close>

definition sw_new :: "swaux \<Rightarrow> bool" where
  "sw_new aux = (case aux of (t, pend, win, c, s) \<Rightarrow> Mapping.is_empty c)"

lemma is_empty_iff_empty: "Mapping.is_empty m \<longleftrightarrow> m = Mapping.empty"
  by (auto simp: Mapping.is_empty_def keys_dom_lookup intro!: mapping_eqI)

lemma isw_abs_emb[simp]: "sw_new aux \<Longrightarrow> isw_abs (isw_emb aux) = aux"
  by (cases aux) (simp add: sw_new_def isw_abs_def isw_emb_def icnt_abs_def is_empty_iff_empty)

function isw_move :: "args \<Rightarrow> ts \<Rightarrow> (ts \<times> event_data table) queue \<Rightarrow>
    (ts \<times> event_data table) queue \<Rightarrow> icntset \<Rightarrow>
    (ts \<times> event_data table) queue \<times> (ts \<times> event_data table) queue \<times> icntset" where
  "isw_move args nt pend win cc =
     (case safe_hd pend of
        (None, pend') \<Rightarrow> (pend', win, cc)
      | (Some e, pend') \<Rightarrow>
        (if memL (args_ivl args) (nt - fst e)
         then (if memR (args_ivl args) (nt - fst e)
               then isw_move args nt (tl_queue pend') (append_queue e win) (icnt_add (snd e) cc)
               else isw_move args nt (tl_queue pend') win cc)
         else (pend', win, cc)))"
  by pat_completeness auto
termination
  using length_tl_queue_safe_hd[OF sym]
  by (relation "measure (\<lambda>(args, nt, pend, win, cc). length (linearize pend))")
     (fastforce split: prod.splits)+

declare isw_move.simps[simp del]

function isw_expire :: "args \<Rightarrow> ts \<Rightarrow> (ts \<times> event_data table) queue \<Rightarrow> icntset \<Rightarrow>
    (ts \<times> event_data table) queue \<times> icntset" where
  "isw_expire args nt win cc =
     (case safe_hd win of
        (None, win') \<Rightarrow> (win', cc)
      | (Some e, win') \<Rightarrow>
        (if memR (args_ivl args) (nt - fst e) then (win', cc)
         else isw_expire args nt (tl_queue win') (icnt_del (snd e) cc)))"
  by pat_completeness auto
termination
  using length_tl_queue_safe_hd[OF sym]
  by (relation "measure (\<lambda>(args, nt, win, cc). length (linearize win))")
     (fastforce split: prod.splits)+

declare isw_expire.simps[simp del]

definition isw_add_new_ts :: "args \<Rightarrow> ts \<Rightarrow> iswaux \<Rightarrow> iswaux" where
  "isw_add_new_ts args nt aux = (case aux of (t, pend, win, cc) \<Rightarrow>
     (case isw_move args nt pend win cc of (pend', win', cc') \<Rightarrow>
      (case isw_expire args nt win' cc' of (win'', cc'') \<Rightarrow> (nt, pend', win'', cc''))))"

definition isw_join :: "args \<Rightarrow> event_data table \<Rightarrow> iswaux \<Rightarrow> iswaux" where
  "isw_join args X aux = (case aux of (t, pend, win, c, s) \<Rightarrow>
     (if (if args_pos args then \<not> Set.is_empty X else Set.is_empty X) then aux
      else (t, empty_queue, empty_queue, TNil, wclear s)))"

definition isw_add_new_table :: "args \<Rightarrow> event_data table \<Rightarrow> iswaux \<Rightarrow> iswaux" where
  "isw_add_new_table args X aux = (case aux of (t, pend, win, cc) \<Rightarrow>
     (if memL (args_ivl args) 0
      then (t, pend, append_queue (t, X) win, icnt_add X cc)
      else (t, append_queue (t, X) pend, win, cc)))"

definition isw_result :: "iswaux \<Rightarrow> itable" where
  "isw_result aux = (case aux of (t, pend, win, cc) \<Rightarrow> wit (snd cc))"

definition isw_tune :: "ireq list \<Rightarrow> iswaux \<Rightarrow> iswaux" where
  "isw_tune rq aux = (case aux of (t, pend, win, c, s) \<Rightarrow> (t, pend, win, c, wtune rq s))"

subsection \<open>Since for general left operands\<close>

type_synonym iemsaux = "ts \<times> ts \<times> bool list \<times>
  (ts \<times> event_data table) queue \<times> (ts \<times> event_data table) queue \<times> wtab \<times>
  (event_data tuple, event_data table) mapping \<times> (event_data tuple, ts) mapping \<times>
  (event_data tuple, event_data table) mapping \<times> (event_data tuple, ts) mapping"

fun ims_abs :: "iemsaux \<Rightarrow> event_data emsaux" where
  "ims_abs (t, gc, msk, dp, di, ti, ii, tui, is, tus) = (t, gc, msk, dp, di, wset ti, ii, tui, is, tus)"

fun ims_emb :: "event_data emsaux \<Rightarrow> iemsaux" where
  "ims_emb (t, gc, msk, dp, di, ti, ii, tui, is, tus) = (t, gc, msk, dp, di, wtab ti, ii, tui, is, tus)"

fun ieshift_end :: "args \<Rightarrow> ts \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "ieshift_end args nt (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (let I = args_ivl args;
     data_prev' = dropWhile_queue (\<lambda>(t, X). \<not> memR I (nt - t)) data_prev;
     (data_in, discard) = takedropWhile_queue (\<lambda>(t, X). \<not> memR I (nt - t)) data_in;
     (tuple_in, del) = fold_filter_set discard (tuple_in, {}) in
     (t, gc, msk, data_prev', data_in, wsub del table_in,
      eidx_upd args (\<lambda>_. eidx_minus idx_in (eidx msk del)), tuple_in, idx_since, tuple_since))"

fun ieadd_new_ts_msaux' :: "args \<Rightarrow> ts \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "ieadd_new_ts_msaux' args nt (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (let I = args_ivl args;
     (data_prev, move) = takedropWhile_queue (\<lambda>(t, X). memL I (nt - t)) data_prev;
     data_in = fold (\<lambda>(t, X) data_in. append_queue (t, X) data_in) move data_in;
     (tuple_in, add) = fold (upd_set_keys (\<lambda>X t. {as \<in> X. valid_tuple tuple_since (t, as)}))
        move (tuple_in, {}) in
     (nt, gc, msk, data_prev, data_in, wadd add table_in,
      eidx_upd args (\<lambda>_. eidx_union idx_in (eidx msk add)), tuple_in, idx_since, tuple_since))"

definition ieadd_new_ts_msaux :: "args \<Rightarrow> ts \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "ieadd_new_ts_msaux args nt daux = ieadd_new_ts_msaux' args nt (ieshift_end args nt daux)"

fun iegc_msaux :: "args \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "iegc_msaux args (nt, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (let all_tuples = \<Union>(snd ` (set (linearize data_prev) \<union> set (linearize data_in)));
     tuple_since' = Mapping.filter (\<lambda>as _. as \<in> all_tuples) tuple_since in
     (nt, nt, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      eidx_upd args (\<lambda>_. eidx msk (Mapping.keys tuple_since')), tuple_since'))"

fun ieadd_new_table_msaux :: "args \<Rightarrow> event_data table \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "ieadd_new_table_msaux args X (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (let X' = minus_keys X tuple_since;
     tuple_since' = upd_set tuple_since (\<lambda>_. t) X';
     idx_since' = eidx_upd args (\<lambda>_. eidx_union idx_since (eidx msk X')) in
     (if memL (args_ivl args) 0 then
        (t, gc, msk, data_prev, append_queue (t, X) data_in, wadd X table_in,
         eidx_upd args (\<lambda>_. eidx_union idx_in (eidx msk X)), upd_set tuple_in (\<lambda>_. t) X,
         idx_since', tuple_since')
      else (t, gc, msk, append_queue (t, X) data_prev, data_in, table_in, idx_in, tuple_in,
         idx_since', tuple_since')))"

fun ieadd_new_table_lz :: "args \<Rightarrow> event_data table \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "ieadd_new_table_lz args X (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (if memL (args_ivl args) 0 then
       (t, gc, msk, data_prev, append_queue (t, X) data_in, wadd X table_in,
        eidx_upd args (\<lambda>_. eidx_union idx_in (eidx msk X)), upd_set tuple_in (\<lambda>_. t) X,
        idx_since, tuple_since)
     else ieadd_new_table_msaux args X (t, gc, msk, data_prev, data_in, table_in, idx_in,
       tuple_in, idx_since, tuple_since))"

fun iejoin_msaux :: "args \<Rightarrow> event_data table \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "iejoin_msaux args Y (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (let pos = args_pos args in
     (if \<forall>i \<in> set msk. \<not> i then
        (let take_all = (([] \<in> Y) = pos) in
         (t, gc, msk, data_prev, data_in,
          if take_all then table_in else wclear table_in,
          if take_all then idx_in else Mapping.empty,
          if take_all then tuple_in else Mapping.empty,
          if take_all then idx_since else Mapping.empty,
          if take_all then tuple_since else Mapping.empty))
      else if \<forall>i \<in> set msk. i then
        (let in_del = (if pos then wset table_in - Y else wset table_in \<inter> Y);
         tuple_in' = mapping_delete_set tuple_in in_del;
         tuple_since' = Mapping.filter (\<lambda>as _. (as \<in> Y) = pos) tuple_since in
         (t, gc, msk, data_prev, data_in, wsub in_del table_in, Mapping.empty, tuple_in',
          Mapping.empty, tuple_since'))
      else
        (let del = Mapping.filter (\<lambda>k _. (k \<in> Y) = (\<not> pos)) idx_in; in_del = set_of_idx del;
         since_del = esemi_idx msk (\<not> pos) idx_since Y in
         (t, gc, msk, data_prev, data_in, wsub_idx del table_in,
          Mapping.filter (\<lambda>k _. (k \<in> Y) = pos) idx_in, mapping_delete_set tuple_in in_del,
          Mapping.filter (\<lambda>k _. (k \<in> Y) = pos) idx_since,
          mapping_delete_set tuple_since since_del))))"

fun iegc_join_msaux :: "args \<Rightarrow> event_data table \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "iegc_join_msaux args Y (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (if \<not> memR (args_ivl args) (t - gc)
     then iejoin_msaux args Y (iegc_msaux args (t, gc, msk, data_prev, data_in, table_in, idx_in,
       tuple_in, idx_since, tuple_since))
     else iejoin_msaux args Y (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
       idx_since, tuple_since))"

definition iegc_join_lz :: "args \<Rightarrow> event_data table \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "iegc_join_lz args Y daux =
    (if memL (args_ivl args) 0 then iejoin_msaux args Y daux else iegc_join_msaux args Y daux)"

fun ieresult_msaux :: "iemsaux \<Rightarrow> itable" where
  "ieresult_msaux (nt, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) = wit table_in"

fun iems_tune :: "ireq list \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "iems_tune rq (nt, gc, msk, dp, di, ti, ii, tui, is, tus) =
     (nt, gc, msk, dp, di, wtune rq ti, ii, tui, is, tus)"

subsubsection \<open>Code of the join\<close>

text \<open>The join's code equation is restated as @{thm [source] ejoin_msaux_code} is.\<close>

definition igjoin_idx :: "bool \<Rightarrow> 'k set \<Rightarrow> ('k, utable) mapping \<Rightarrow>
    wtab \<times> (event_data tuple, 'v) mapping \<Rightarrow>
    ('k, utable) mapping \<times> wtab \<times> (event_data tuple, 'v) mapping" where
  "igjoin_idx pos Y M acc = (mfilter_keys pos Y M,
     (let D = mfilter_keys (\<not> pos) Y M in
      case acc of (A, tm) \<Rightarrow> (wsub_idx D A, del_buckets1 D tm)))"

lemma bucket_sizes_mfilter_keys_False_RBT:
  fixes t :: "('k :: ccompare, utable) mapping_rbt"
  assumes "ID CCOMPARE('k) \<noteq> None"
  shows "bucket_sizes (mfilter_keys False Y (RBT_Mapping t)) =
    (\<Sum>p\<leftarrow>List.filter (\<lambda>p. fst p \<notin> Y) (RBT_Mapping2.entries t). card (snd p))"
proof -
  have "mfilter_keys False Y (RBT_Mapping t) = RBT_Mapping (RBT_Mapping2.filter (\<lambda>p. fst p \<notin> Y) t)"
    using assms by (intro mapping_eqI) (simp add: lookup_mfilter_keys Mapping.lookup.abs_eq split: option.splits)
  then show ?thesis
    using assms by (simp add: bucket_sizes_RBT entries_filter_RBT del: RBT_Mapping_def)
qed

lemma igjoin_idx_code[code]:
  fixes t :: "('k :: ccompare, utable) mapping_rbt"
  shows "igjoin_idx pos Y (RBT_Mapping t) acc = (case ID CCOMPARE('k) of
      None \<Rightarrow> Code.abort (STR ''igjoin_idx RBT_Mapping: ccompare = None'')
        (\<lambda>_. igjoin_idx pos Y (RBT_Mapping t) acc)
    | Some _ \<Rightarrow> (if pos then
        (let D = RBT_Mapping2.fold (\<lambda>k v acc. if k \<in> Y then acc else (k, v) # acc) t [] in
         (foldr (\<lambda>p. Mapping.delete (fst p)) D (RBT_Mapping t),
          case acc of (A, tm) \<Rightarrow> (foldr (\<lambda>p. wsub (snd p)) D A,
            foldr (\<lambda>p tm. mapping_delete_set tm (snd p)) D tm)))
      else (mfilter_keys pos Y (RBT_Mapping t),
        (let D = mfilter_keys (\<not> pos) Y (RBT_Mapping t) in
         case acc of (A, tm) \<Rightarrow> (wsub_idx D A, del_buckets1 D tm)))))"
proof (cases "ID CCOMPARE('k)")
  case (Some c)
  then have n: "ID CCOMPARE('k) \<noteq> None" by simp
  obtain A n d u tm where acc: "acc = (WTab A n d u, tm)" by (metis surj_pair wtab.exhaust)
  show ?thesis
    using Some by (simp add: acc igjoin_idx_def mfilter_keys_True_RBT[OF n]
        set_of_idx_mfilter_keys_False_RBT[OF n] bucket_sizes_mfilter_keys_False_RBT[OF n] fold_wsub_buckets
        del_buckets1_def fold_del_buckets1
        Let_def entries_fails_fold foldr_conv_fold del: RBT_Mapping_def)
qed simp

declare [[code drop: iejoin_msaux]]

lemma iejoin_msaux_code[code]:
  "iejoin_msaux args Y (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (let pos = args_pos args in
     (if \<forall>i \<in> set msk. \<not> i then
        (let take_all = (([] \<in> Y) = pos) in
         (t, gc, msk, data_prev, data_in,
          if take_all then table_in else wclear table_in,
          if take_all then idx_in else Mapping.empty,
          if take_all then tuple_in else Mapping.empty,
          if take_all then idx_since else Mapping.empty,
          if take_all then tuple_since else Mapping.empty))
      else if \<forall>i \<in> set msk. i then
        (let in_del = (if pos then wset table_in - Y else wset table_in \<inter> Y);
         tuple_in' = mapping_delete_set tuple_in in_del;
         tuple_since' = mfilter_keys pos Y tuple_since in
         (t, gc, msk, data_prev, data_in, wsub in_del table_in, Mapping.empty, tuple_in',
          Mapping.empty, tuple_since'))
      else
        (let (idx_in', table_in', tuple_in') = igjoin_idx pos Y idx_in (table_in, tuple_in);
             (idx_since', tuple_since') = gjoin_idx1 pos Y idx_since tuple_since in
         (t, gc, msk, data_prev, data_in, table_in', idx_in', tuple_in', idx_since',
          tuple_since'))))"
  by (simp only: iejoin_msaux.simps Let_def igjoin_idx_def gjoin_idx1_def del_buckets1_def
      mfilter_keys_def esemi_idx_def prod.case)

subsection \<open>Until for closed left operands\<close>

type_synonym iuwaux = "ts queue \<times> uw_entry queue \<times> uw_entry queue \<times> nat \<times> bool \<times> icntset \<times>
  itable list"

definition iuw_abs :: "iuwaux \<Rightarrow> uwaux" where
  "iuw_abs aux = (case aux of (nts, win, rest, len, bend, cc, dn) \<Rightarrow>
     (nts, win, rest, len, bend, icnt_abs cc, map iset dn))"

definition iuw_emb :: "uwaux \<Rightarrow> iuwaux" where
  "iuw_emb aux = (case aux of (nts, win, rest, len, bend, cc, dn) \<Rightarrow>
     (nts, win, rest, len, bend, (TNil, wtab (snd cc)), map itab dn))"

lemma iuw_abs_tuple[simp]:
  "iuw_abs (nts, win, rest, len, bend, cc, dn) = (nts, win, rest, len, bend, icnt_abs cc, map iset dn)"
  by (simp add: iuw_abs_def)

definition uw_new :: "uwaux \<Rightarrow> bool" where
  "uw_new aux = (case aux of (nts, win, rest, len, bend, (c, s), dn) \<Rightarrow> Mapping.is_empty c)"

lemma iuw_abs_emb[simp]: "uw_new a \<Longrightarrow> iuw_abs (iuw_emb a) = a"
  by (cases a) (auto simp: uw_new_def iuw_abs_def iuw_emb_def icnt_abs_def comp_def is_empty_iff_empty)

function iuw_extend :: "args \<Rightarrow> ts \<Rightarrow> uw_entry queue \<Rightarrow> uw_entry queue \<Rightarrow> bool \<Rightarrow> icntset \<Rightarrow>
    uw_entry queue \<times> uw_entry queue \<times> bool \<times> icntset" where
  "iuw_extend args ts0 win rest bend cc =
     (if \<not> bend then (win, rest, bend, cc)
      else (case safe_hd rest of
              (None, rest') \<Rightarrow> (win, rest', bend, cc)
            | (Some e, rest') \<Rightarrow>
                (if memR (args_ivl args) (fst e - ts0)
                 then iuw_extend args ts0 (append_queue e win) (tl_queue rest')
                        (snd (snd e)) (icnt_add (fst (snd e)) cc)
                 else (win, rest', bend, cc))))"
  by pat_completeness auto
termination
  using length_tl_queue_safe_hd[OF sym]
  by (relation "measure (\<lambda>(args, ts0, win, rest, bend, cc). length (linearize rest))")
     (fastforce split: prod.splits)+

declare iuw_extend.simps[simp del]

definition iuw_step :: "args \<Rightarrow> ts \<Rightarrow> iuwaux \<Rightarrow> iuwaux" where
  "iuw_step args ts0 aux = (case aux of (nts, win, rest, len, bend, cc, dn) \<Rightarrow>
     (case iuw_extend args ts0 win rest bend cc of (win, rest, bend, cc) \<Rightarrow>
        (case safe_hd win of
           (None, win') \<Rightarrow> (tl_queue nts, win', rest, len - 1, bend, cc, itab {} # dn)
         | (Some e, win') \<Rightarrow>
           (let win'' = tl_queue win';
                cc' = icnt_del (fst (snd e)) cc;
                bend' = (if Queue.is_empty win'' then True else bend)
            in (tl_queue nts, win'', rest, len - 1, bend', cc', wit (snd cc) # dn)))))"

lemma snd_icnt_abs[simp]: "snd (icnt_abs cc) = wset (snd cc)"
  by (simp add: icnt_abs_def)

function iuw_shift :: "args \<Rightarrow> ts \<Rightarrow> iuwaux \<Rightarrow> iuwaux" where
  "iuw_shift args nt aux = (case aux of (nts, win, rest, len, bend, cc, dn) \<Rightarrow>
     (case safe_hd nts of
        (None, nts') \<Rightarrow> (nts', win, rest, len, bend, cc, dn)
      | (Some ts0, nts') \<Rightarrow>
        (if memR (args_ivl args) (nt - ts0) \<or> len = 0
         then (nts', win, rest, len, bend, cc, dn)
         else iuw_shift args nt (iuw_step args ts0 (nts', win, rest, len, bend, cc, dn)))))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(args, nt, (nts, win, rest, len, bend, cc, dn)). len)")
     (auto simp: iuw_step_def Let_def split: prod.splits option.splits)

declare iuw_shift.simps[simp del]

definition iuw_add_new :: "args \<Rightarrow> event_data table \<Rightarrow> event_data table \<Rightarrow> ts \<Rightarrow> iuwaux \<Rightarrow> iuwaux" where
  "iuw_add_new args rel1 rel2 nt aux =
     (case iuw_shift args nt aux of (nts, win, rest, len, bend, cc, dn) \<Rightarrow>
       (let b = (if args_pos args then \<not> Set.is_empty rel1 else Set.is_empty rel1)
        in (append_queue nt nts, win, append_queue (nt, rel2, b) rest, len + 1, bend, cc, dn)))"

definition iuw_eval :: "args \<Rightarrow> ts \<Rightarrow> iuwaux \<Rightarrow> itable list \<times> iuwaux" where
  "iuw_eval args nt aux =
     (case iuw_shift args nt aux of (nts, win, rest, len, bend, cc, dn) \<Rightarrow>
       (rev dn, (nts, win, rest, len, bend, cc, [])))"

definition iuw_tune :: "ireq list \<Rightarrow> iuwaux \<Rightarrow> iuwaux" where
  "iuw_tune rq aux = (case aux of (nts, win, rest, len, bend, (c, s), dn) \<Rightarrow>
     (nts, win, rest, len, bend, (c, wtune rq s), dn))"

subsection \<open>Dispatched Since structures\<close>

datatype iudsaux_x = IUDSX_u udsaux_x | IUDSX_win iswaux | IUDSX_gen iemsaux

fun riu :: "iudsaux_x \<Rightarrow> udsaux_x" where
  "riu (IUDSX_u d) = d"
| "riu (IUDSX_win w) = UDSX_win (isw_abs w)"
| "riu (IUDSX_gen g) = UDSX_gen (ims_abs g)"

fun iudsx_emb :: "udsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_emb (UDSX_win w) = (if sw_new w then IUDSX_win (isw_emb w) else IUDSX_u (UDSX_win w))"
| "iudsx_emb (UDSX_gen g) = IUDSX_gen (ims_emb g)"
| "iudsx_emb d = IUDSX_u d"

fun iudsx_add_new_ts :: "args \<Rightarrow> ts \<Rightarrow> iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_add_new_ts args nt (IUDSX_u d) = IUDSX_u (udsx_add_new_ts args nt d)"
| "iudsx_add_new_ts args nt (IUDSX_win w) = IUDSX_win (isw_add_new_ts args nt w)"
| "iudsx_add_new_ts args nt (IUDSX_gen g) = IUDSX_gen (ieadd_new_ts_msaux args nt g)"

fun iudsx_join :: "args \<Rightarrow> utable \<Rightarrow> iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_join args X (IUDSX_u d) = IUDSX_u (udsx_join args X d)"
| "iudsx_join args X (IUDSX_win w) = IUDSX_win (isw_join args X w)"
| "iudsx_join args X (IUDSX_gen g) = IUDSX_gen (iegc_join_lz args X g)"

fun iudsx_add_new_table :: "args \<Rightarrow> utable \<Rightarrow> iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_add_new_table args X (IUDSX_u d) = IUDSX_u (udsx_add_new_table args X d)"
| "iudsx_add_new_table args X (IUDSX_win w) = IUDSX_win (isw_add_new_table args X w)"
| "iudsx_add_new_table args X (IUDSX_gen g) = IUDSX_gen (ieadd_new_table_lz args X g)"

fun iudsx_result :: "args \<Rightarrow> iudsaux_x \<Rightarrow> itable" where
  "iudsx_result args (IUDSX_u d) = itab (udsx_result args d)"
| "iudsx_result args (IUDSX_win w) = isw_result w"
| "iudsx_result args (IUDSX_gen g) = ieresult_msaux g"

fun iudsx_tune :: "ireq list \<Rightarrow> iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_tune rq (IUDSX_win w) = IUDSX_win (isw_tune rq w)"
| "iudsx_tune rq (IUDSX_gen g) = IUDSX_gen (iems_tune rq g)"
| "iudsx_tune rq (IUDSX_u d) = IUDSX_u d"

subsection \<open>Dispatched Until structures\<close>

datatype iuduaux_x = IUDUX_u uduaux_x | IUDUX_win iuwaux

fun riud :: "iuduaux_x \<Rightarrow> uduaux_x" where
  "riud (IUDUX_u d) = d"
| "riud (IUDUX_win w) = UDUX_win (iuw_abs w)"

fun iudux_emb :: "uduaux_x \<Rightarrow> iuduaux_x" where
  "iudux_emb (UDUX_win w) = (if uw_new w then IUDUX_win (iuw_emb w) else IUDUX_u (UDUX_win w))"
| "iudux_emb d = IUDUX_u d"

lemma riud_iudux_emb[simp]: "riud (iudux_emb d) = d"
  by (cases d) simp_all

fun iudux_add_new :: "args \<Rightarrow> bool list \<Rightarrow> utable \<Rightarrow> utable \<Rightarrow> ts \<Rightarrow> iuduaux_x \<Rightarrow> iuduaux_x" where
  "iudux_add_new args msk rel1 rel2 nt (IUDUX_u d) = IUDUX_u (udux_add_new args msk rel1 rel2 nt d)"
| "iudux_add_new args msk rel1 rel2 nt (IUDUX_win w) = IUDUX_win (iuw_add_new args rel1 rel2 nt w)"

fun iudux_eval :: "args \<Rightarrow> ts \<Rightarrow> iuduaux_x \<Rightarrow> itable list \<times> iuduaux_x" where
  "iudux_eval args nt (IUDUX_u d) = (let (zs, d') = udux_eval args nt d in (map itab zs, IUDUX_u d'))"
| "iudux_eval args nt (IUDUX_win w) = (let (zs, w') = iuw_eval args nt w in (zs, IUDUX_win w'))"

fun iudux_tune :: "ireq list \<Rightarrow> iuduaux_x \<Rightarrow> iuduaux_x" where
  "iudux_tune rq (IUDUX_win w) = IUDUX_win (iuw_tune rq w)"
| "iudux_tune rq (IUDUX_u d) = IUDUX_u d"

subsection \<open>Traversal of the Since buffer\<close>

text \<open>The indices are chosen once per time point, after its table is added.\<close>

fun iuedsx_eval_since :: "ireq list \<Rightarrow> args \<Rightarrow> itable list \<Rightarrow> uebuf2S \<Rightarrow> iudsaux_x \<Rightarrow>
    itable list \<times> uebuf2S \<times> iudsaux_x" where
  "iuedsx_eval_since rq args rs (xs, ys, ts, skew) aux =
    (case mbuf_t_cases ys of (None, ys') \<Rightarrow>
      (case mbuf_t_cases xs of (Some x, xs') \<Rightarrow>
        (case mbuf_t_cases ts of (Some t, ts') \<Rightarrow>
          (if skew \<or> memL (args_ivl args) 0
           then (rev rs, ((mbuf_t_Cons x xs'), mbuf_t_empty, (mbuf_t_Cons t ts'), skew), aux)
           else (let aux' = iudsx_join args x (iudsx_add_new_ts args t aux)
             in (rev (iudsx_result args aux' # rs), (xs', mbuf_t_empty, ts', True), aux')))
        | (None, ts') \<Rightarrow> (rev rs, ((mbuf_t_Cons x xs'), mbuf_t_empty, mbuf_t_empty, skew), aux))
      | (None, xs') \<Rightarrow> (rev rs, (mbuf_t_empty, mbuf_t_empty, ts, skew), aux))
    | (Some y, ys') \<Rightarrow>
      if skew then iuedsx_eval_since rq args rs (xs, ys', ts, False) (iudsx_tune rq (iudsx_add_new_table args y aux))
      else
      (case mbuf_t_cases xs of (Some x1, xs1) \<Rightarrow>
        (case mbuf_t_cases ts of (Some t1, ts1) \<Rightarrow>
          (let aux1 = iudsx_tune rq
                 (iudsx_add_new_table args y (iudsx_join args x1 (iudsx_add_new_ts args t1 aux)))
           in iuedsx_eval_since rq args (iudsx_result args aux1 # rs) (xs1, ys', ts1, False) aux1)
        | (None, ts1) \<Rightarrow> (rev rs, ((mbuf_t_Cons x1 xs1), (mbuf_t_Cons y ys'), ts1, skew), aux))
      | (None, xs1) \<Rightarrow> (rev rs, (mbuf_t_empty, (mbuf_t_Cons y ys'), ts, skew), aux)))"

declare iuedsx_eval_since.simps[simp del]

(*<*)
end
(*>*)
