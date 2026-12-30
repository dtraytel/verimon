(*<*)
theory Indexed_Windows
  imports Agg_Cache Exec_Until Replay_Window Indexed_Tables Tuple_Trie
begin
(*>*)



section \<open>Indexed Since and Until structures\<close>

text \<open>A window keeps its union as an indexed table, which a join probes directly.\<close>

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

text \<open>The buckets of an index leave together, from the window's table and from a map of its tuples.\<close>

definition idx_tuples :: "eindex \<Rightarrow> utable" where
  "idx_tuples D = set_of_idx (tm_map D)"

fun wsub_idx :: "eindex \<Rightarrow> wtab \<Rightarrow> wtab" where
  "wsub_idx D (WTab A n d t) = WTab (isub (idx_tuples D) A) n (d + (\<Sum>k \<in> tm_keys D. card (ibucket D k))) t"

definition tm_delete_idx :: "eindex \<Rightarrow> 'v tupmap \<Rightarrow> 'v tupmap" where
  "tm_delete_idx D m = tm_delete_set (idx_tuples D) m"

lemma wset_wsub_idx[simp]: "wset (wsub_idx D A) = wset A - idx_tuples D"
  by (cases A) (simp add: wset_def)

lemma idx_tuples_Tm: "idx_tuples (Tm t) = \<Union>(snd ` set (tm_entries t))"
proof -
  have "Mapping.lookup (tm_map (Tm t)) k = Some B \<longleftrightarrow> (k, B) \<in> set (tm_entries t)" for k B
    unfolding tm_get_def[symmetric] tm_entries(2)[symmetric] by (rule map_of_eq_Some_iff[OF tm_entries(1)])
  moreover have "x \<in> set_of_idx M \<longleftrightarrow> (\<exists>k B. Mapping.lookup M k = Some B \<and> x \<in> B)" for x and M :: "(event_data tuple, utable) mapping"
    by transfer (auto simp: ran_def)
  ultimately show ?thesis
    by (intro set_eqI) (simp add: idx_tuples_def Bex_def split_paired_Ex)
qed

lemma fold_wsub_buckets:
  "fold (\<lambda>p. wsub (snd p)) xs (WTab A n d t) =
    WTab (isub (\<Union>(snd ` set xs)) A) n (d + (\<Sum>p\<leftarrow>xs. card (snd p))) t"
  by (induct xs arbitrary: A d) (auto simp: isub_isub)

declare [[code drop: wsub_idx]]

lemma wsub_idx_code[code]: "wsub_idx (Tm t) A = fold (\<lambda>p. wsub (snd p)) (tm_entries t) A"
proof -
  let ?es = "tm_entries t"
  have b: "p \<in> set ?es \<Longrightarrow> ibucket (Tm t) (fst p) = snd p" for p
    using map_of_is_SomeI[OF tm_entries(1), of "fst p" "snd p" t] by (simp add: tm_entries(2) ibucket_def)
  have "tm_keys (Tm t) = set (map fst ?es)"
    by (rule set_eqI) (simp add: tm_entries(2)[symmetric] map_of_eq_None_iff)
  then have "(\<Sum>k \<in> tm_keys (Tm t). card (ibucket (Tm t) k)) = (\<Sum>k\<leftarrow>map fst ?es. card (ibucket (Tm t) k))"
    by (simp only: sum.distinct_set_conv_list[OF tm_entries(1)])
  also have "\<dots> = (\<Sum>p\<leftarrow>?es. card (snd p))"
    using b by (auto simp: comp_def intro!: arg_cong[of _ _ sum_list] map_cong)
  finally show ?thesis by (cases A) (simp add: fold_wsub_buckets idx_tuples_Tm)
qed

lemma tm_delete_idx_code[code]: "tm_delete_idx (Tm t) m = fold (\<lambda>p. tm_delete_set (snd p)) (tm_entries t) m"
proof -
  have "fold (\<lambda>p. tm_delete_set (snd p)) xs m = tm_delete_set (\<Union>(snd ` set xs)) m" for xs :: "(event_data tuple \<times> utable) list"
    by (induct xs arbitrary: m) (auto intro!: tm_eqI simp: tm_get_sets)
  then show ?thesis by (simp add: tm_delete_idx_def idx_tuples_Tm)
qed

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

definition isw_init :: iswaux where
  "isw_init = (0, empty_queue, empty_queue, TNil, wtab {})"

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
  eindex \<times> ts tupmap \<times>
  eindex \<times> ts tupmap"

text \<open>The indices of the window's tuples by the join's columns are those of indexed tables, for all tuples
  rather than on request, since the join removes whole buckets.\<close>

definition ei_add :: "bool list \<Rightarrow> utable \<Rightarrow> eindex \<Rightarrow> eindex" where
  "ei_add msk X m = tm_of (eidx_union (tm_map m) (eidx msk X))"

definition ei_del :: "bool list \<Rightarrow> utable \<Rightarrow> eindex \<Rightarrow> eindex" where
  "ei_del msk X m = tm_of (eidx_minus (tm_map m) (eidx msk X))"

lemma tm_get_ei_add: "tm_get (ei_add msk X m) k =
  (if k \<in> eproj msk ` X then Some (ibucket m k \<union> {y \<in> X. eproj msk y = k}) else tm_get m k)"
  by (auto simp: ei_add_def tm_get_of tm_get_def[of m] eidx_union_def Mapping.lookup_combine lookup_eidx
      combine_options_def ibucket_def obucket_def split: option.splits)

lemma tm_get_ei_del: "tm_get (ei_del msk X m) k =
  (if k \<in> eproj msk ` X then let B = ibucket m k - {y \<in> X. eproj msk y = k} in if B = {} then None else Some B
   else tm_get m k)"
  by (auto simp: ei_del_def tm_get_of tm_get_def[of m] eidx_minus_def Mapping.lookup_filter
      Mapping.lookup_map_values lookup_eidx ebucket_def ibucket_def obucket_def Let_def split: option.splits)

definition ei_leave :: "bool list \<Rightarrow> event_data tuple \<Rightarrow> eindex \<Rightarrow> eindex" where
  "ei_leave msk x m = snd (tm_alter (\<lambda>e. case e of None \<Rightarrow> None
     | Some B \<Rightarrow> let B = Set.remove x B in if Set.is_empty B then None else Some B) (eproj msk x) m)"

lemma ei_add_code[code]: "ei_add msk X m =
  (if finite X then fold (\<lambda>x m. snd (ienter x (eproj msk x) m)) (csl X) m
   else Code.abort (STR ''ei_add: infinite'') (\<lambda>_. ei_add msk X m))"
proof -
  have "fold (\<lambda>x m. snd (ienter x (eproj msk x) m)) xs m = ei_add msk (set xs) m" for xs
  proof (induct xs arbitrary: m)
    case (Cons x xs)
    show ?case unfolding List.fold_simps Cons
      by (rule tm_eqI) (auto simp: tm_get_ei_add ienter ibucket_def image_iff)
  qed (auto intro: tm_eqI simp: tm_get_ei_add)
  then show ?thesis by (simp add: set_csl_ed)
qed

lemma ei_del_code[code]: "ei_del msk X m =
  (if finite X then fold (ei_leave msk) (csl X) m
   else Code.abort (STR ''ei_del: infinite'') (\<lambda>_. ei_del msk X m))"
proof -
  have "fold (ei_leave msk) xs m = ei_del msk (set xs) m" for xs
  proof (induct xs arbitrary: m)
    case (Cons x xs)
    show ?case unfolding List.fold_simps Cons
    proof (rule tm_eqI)
      fix k
      have b: "ibucket (ei_leave msk x m) k = (if k = eproj msk x then ibucket m k - {x} else ibucket m k)"
        by (cases "tm_get m (eproj msk x)")
          (simp_all add: ei_leave_def tm_get_alter ibucket_def Set.is_empty_iff remove_Diff Let_def)
      have g: "tm_get (ei_leave msk x m) k = (if k = eproj msk x then
          if ibucket m k - {x} = {} then None else Some (ibucket m k - {x}) else tm_get m k)"
        by (cases "tm_get m (eproj msk x)")
          (simp_all add: ei_leave_def tm_get_alter ibucket_def Set.is_empty_iff remove_Diff Let_def)
      show "tm_get (ei_del msk (set xs) (ei_leave msk x m)) k = tm_get (ei_del msk (set (x # xs)) m) k"
      proof (cases "k = eproj msk x")
        case True
        have "{y \<in> set (x # xs). eproj msk y = k} = Set.insert x {y \<in> set xs. eproj msk y = k}"
          using True by auto
        then have e: "ibucket m k - {y \<in> set (x # xs). eproj msk y = k} = ibucket m k - {x} - {y \<in> set xs. eproj msk y = k}"
          by blast
        have n: "{y \<in> set xs. eproj msk y = k} = {}" if "k \<notin> eproj msk ` set xs" using that by auto
        show ?thesis
        proof (cases "k \<in> eproj msk ` set xs")
          case i: True
          show ?thesis using True i unfolding tm_get_ei_del b g e by (simp add: Let_def)
        next
          case i: False
          show ?thesis using True i unfolding tm_get_ei_del b g e n[OF i] by (simp add: Let_def)
        qed
      next
        case False
        then have "{y \<in> set (x # xs). eproj msk y = k} = {y \<in> set xs. eproj msk y = k}" by auto
        moreover have "k \<in> eproj msk ` set (x # xs) \<longleftrightarrow> k \<in> eproj msk ` set xs" using False by auto
        ultimately show ?thesis using False by (simp only: tm_get_ei_del b g if_False)
      qed
    qed
  qed (auto intro: tm_eqI simp: tm_get_ei_del)
  then show ?thesis by (simp add: set_csl_ed)
qed

definition ims_init :: "bool list \<Rightarrow> iemsaux" where
  "ims_init msk = (0, 0, msk, empty_queue, empty_queue, wtab {}, tm_empty, tm_empty, tm_empty, tm_empty)"

fun ieshift_end :: "args \<Rightarrow> ts \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "ieshift_end args nt (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (let I = args_ivl args;
     data_prev' = dropWhile_queue (\<lambda>(t, X). \<not> memR I (nt - t)) data_prev;
     (data_in, discard) = takedropWhile_queue (\<lambda>(t, X). \<not> memR I (nt - t)) data_in;
     (tuple_in, del) = fold tm_expire discard (tuple_in, {}) in
     (t, gc, msk, data_prev', data_in, wsub del table_in,
      (if eidx_live args then ei_del msk del idx_in else tm_empty), tuple_in, idx_since, tuple_since))"

fun ieadd_new_ts_msaux' :: "args \<Rightarrow> ts \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "ieadd_new_ts_msaux' args nt (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (let I = args_ivl args;
     (data_prev, move) = takedropWhile_queue (\<lambda>(t, X). memL I (nt - t)) data_prev;
     data_in = fold (\<lambda>(t, X) data_in. append_queue (t, X) data_in) move data_in;
     (tuple_in, add) = fold (\<lambda>(t, X) (m, Z).
       let A = {as \<in> X. case tm_get tuple_since as of None \<Rightarrow> False | Some u \<Rightarrow> u \<le> t} in
       (tm_update_set t A m, Z \<union> A)) move (tuple_in, {}) in
     (nt, gc, msk, data_prev, data_in, wadd add table_in,
      (if eidx_live args then ei_add msk add idx_in else tm_empty), tuple_in, idx_since, tuple_since))"

definition ieadd_new_ts_msaux :: "args \<Rightarrow> ts \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "ieadd_new_ts_msaux args nt daux = ieadd_new_ts_msaux' args nt (ieshift_end args nt daux)"

fun iegc_msaux :: "args \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "iegc_msaux args (nt, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (let all_tuples = \<Union>(snd ` (set (linearize data_prev) \<union> set (linearize data_in)));
     tuple_since' = tm_filter (\<lambda>as. as \<in> all_tuples) tuple_since in
     (nt, nt, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      (if eidx_live args then icluster (Some \<circ> eproj msk) (tm_keys tuple_since') else tm_empty), tuple_since'))"

fun ieadd_new_table_msaux :: "args \<Rightarrow> event_data table \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "ieadd_new_table_msaux args X (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (let X' = {as \<in> X. tm_get tuple_since as = None};
     tuple_since' = tm_update_set t X' tuple_since;
     idx_since' = (if eidx_live args then ei_add msk X' idx_since else tm_empty) in
     (if memL (args_ivl args) 0 then
        (t, gc, msk, data_prev, append_queue (t, X) data_in, wadd X table_in,
         (if eidx_live args then ei_add msk X idx_in else tm_empty), tm_update_set t X tuple_in,
         idx_since', tuple_since')
      else (t, gc, msk, append_queue (t, X) data_prev, data_in, table_in, idx_in, tuple_in,
         idx_since', tuple_since')))"

fun ieadd_new_table_lz :: "args \<Rightarrow> event_data table \<Rightarrow> iemsaux \<Rightarrow> iemsaux" where
  "ieadd_new_table_lz args X (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
      idx_since, tuple_since) =
    (if memL (args_ivl args) 0 then
       (t, gc, msk, data_prev, append_queue (t, X) data_in, wadd X table_in,
        (if eidx_live args then ei_add msk X idx_in else tm_empty), tm_update_set t X tuple_in,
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
          if take_all then idx_in else tm_empty,
          if take_all then tuple_in else tm_empty,
          if take_all then idx_since else tm_empty,
          if take_all then tuple_since else tm_empty))
      else if \<forall>i \<in> set msk. i then
        (let in_del = (if pos then wset table_in - Y else wset table_in \<inter> Y) in
         (t, gc, msk, data_prev, data_in, wsub in_del table_in, tm_empty,
          tm_delete_set in_del tuple_in, tm_empty, snd (tm_split pos Y tuple_since)))
      else
        (let (D, idx_in) = tm_split pos Y idx_in; (E, idx_since) = tm_split pos Y idx_since in
         (t, gc, msk, data_prev, data_in, wsub_idx D table_in, idx_in, tm_delete_idx D tuple_in,
          idx_since, tm_delete_idx E tuple_since))))"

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

subsection \<open>Until for closed left operands\<close>

type_synonym iuwaux = "ts queue \<times> uw_entry queue \<times> uw_entry queue \<times> nat \<times> bool \<times> icntset \<times>
  itable list"

definition iuw_init :: iuwaux where
  "iuw_init = (empty_queue, empty_queue, empty_queue, 0, True, (TNil, wtab {}), [])"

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

text \<open>
  A node carries the general structure or, for a closed left operand (and, for Until, an interval
  containing zero), a sliding window; the choice is made once and the operations dispatch on it.
  A window whose union is only aggregated is computed together with the aggregation, which the compiler
  fuses into the node; a fused Since also carries the node's guard, which only the read uses.
  The copies of a freeze's body start with the structure for replays.
\<close>

datatype iudsaux_x = IUDSX_gen iemsaux | IUDSX_win iswaux | IUDSX_agg eaggp "uconstr option" uswaggc
  | IUDSX_rep "event_data rpwin"

definition iudsx_init :: "args \<Rightarrow> bool list \<Rightarrow> iudsaux_x" where
  "iudsx_init args msk = (if args_L args = [] then IUDSX_win isw_init else IUDSX_gen (ims_init msk))"

definition iudsx_init_agg :: "args \<Rightarrow> eaggp \<Rightarrow> iudsaux_x" where
  "iudsx_init_agg args p = IUDSX_agg p None (usc_init args p None)"

fun iudsx_add_new_ts :: "args \<Rightarrow> ts \<Rightarrow> iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_add_new_ts args nt (IUDSX_gen g) = IUDSX_gen (ieadd_new_ts_msaux args nt g)"
| "iudsx_add_new_ts args nt (IUDSX_win w) = IUDSX_win (isw_add_new_ts args nt w)"
| "iudsx_add_new_ts args nt (IUDSX_agg p q a) = IUDSX_agg p q (usc_add_new_ts args p q nt a)"
| "iudsx_add_new_ts args nt (IUDSX_rep d) = IUDSX_rep (rp_add_new_ts args nt d)"

fun iudsx_join :: "args \<Rightarrow> utable \<Rightarrow> iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_join args X (IUDSX_gen g) = IUDSX_gen (iegc_join_lz args X g)"
| "iudsx_join args X (IUDSX_win w) = IUDSX_win (isw_join args X w)"
| "iudsx_join args X (IUDSX_agg p q a) = IUDSX_agg p q (usc_join args p q X a)"
| "iudsx_join args X (IUDSX_rep d) = IUDSX_rep (rp_join X d)"

fun iudsx_add_new_table :: "args \<Rightarrow> utable \<Rightarrow> iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_add_new_table args X (IUDSX_gen g) = IUDSX_gen (ieadd_new_table_lz args X g)"
| "iudsx_add_new_table args X (IUDSX_win w) = IUDSX_win (isw_add_new_table args X w)"
| "iudsx_add_new_table args X (IUDSX_agg p q a) = IUDSX_agg p q (usc_add_new_table args p q X a)"
| "iudsx_add_new_table args X (IUDSX_rep d) = IUDSX_rep (rp_add_new_table X d)"

fun iudsx_result :: "args \<Rightarrow> iudsaux_x \<Rightarrow> itable" where
  "iudsx_result args (IUDSX_gen g) = ieresult_msaux g"
| "iudsx_result args (IUDSX_win w) = isw_result w"
| "iudsx_result args (IUDSX_agg p q a) = itab (usc_result q args p a)"
| "iudsx_result args (IUDSX_rep d) = itab (rp_result args d)"

fun iudsx_tune :: "ireq list \<Rightarrow> iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_tune rq (IUDSX_gen g) = IUDSX_gen (iems_tune rq g)"
| "iudsx_tune rq (IUDSX_win w) = IUDSX_win (isw_tune rq w)"
| "iudsx_tune rq (IUDSX_agg p q a) = IUDSX_agg p q a"
| "iudsx_tune rq (IUDSX_rep d) = IUDSX_rep d"

text \<open>An initial structure becomes one for replays.  Once a replay continues step by step, the tables
  that it has kept enter the structure that the node has otherwise.\<close>

fun iudsx_replay :: "iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_replay (IUDSX_agg p q a) = IUDSX_agg p q a"
| "iudsx_replay _ = IUDSX_rep rp_init"

definition iudsx_event :: "args \<Rightarrow> utable + ts \<times> utable \<Rightarrow> iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_event args e d = (case e of Inl X \<Rightarrow> iudsx_join args X d
     | Inr (t, Y) \<Rightarrow> iudsx_add_new_table args Y (iudsx_add_new_ts args t d))"

fun iudsx_index :: "args \<Rightarrow> iudsaux_x \<Rightarrow> iudsaux_x" where
  "iudsx_index args (IUDSX_rep (t, q)) = iudsx_add_new_ts args t
     (fold (iudsx_event args) (linearize q) (iudsx_init args (emsk (args_R args) (args_L args))))"
| "iudsx_index args d = d"

subsection \<open>Dispatched Until structures\<close>

datatype iuduaux_x = IUDUX_gen "event_data mmuaux_dq" | IUDUX_win iuwaux | IUDUX_agg eaggp uuwagg

definition iudux_init :: "args \<Rightarrow> iuduaux_x" where
  "iudux_init args = (if args_L args = [] \<and> memL (args_ivl args) 0 then IUDUX_win iuw_init
     else IUDUX_gen (ginit_dq args))"

definition iudux_init_agg :: "args \<Rightarrow> eaggp \<Rightarrow> iuduaux_x" where
  "iudux_init_agg args p = IUDUX_agg p (uua_init args p)"

fun iudux_add_new :: "args \<Rightarrow> bool list \<Rightarrow> utable \<Rightarrow> utable \<Rightarrow> ts \<Rightarrow> iuduaux_x \<Rightarrow> iuduaux_x" where
  "iudux_add_new args msk rel1 rel2 nt (IUDUX_gen d) = IUDUX_gen (prune_a1_dq args (gadd_new_dq args msk rel1 rel2 nt d))"
| "iudux_add_new args msk rel1 rel2 nt (IUDUX_win w) = IUDUX_win (iuw_add_new args rel1 rel2 nt w)"
| "iudux_add_new args msk rel1 rel2 nt (IUDUX_agg p a) =
     IUDUX_agg p (uua_add_new args p (args_n args) rel1 rel2 nt a)"

fun iudux_eval :: "args \<Rightarrow> ts \<Rightarrow> iuduaux_x \<Rightarrow> itable list \<times> iuduaux_x" where
  "iudux_eval args nt (IUDUX_gen d) = (let (zs, d') = geval_dq args nt d in (map itab zs, IUDUX_gen d'))"
| "iudux_eval args nt (IUDUX_win w) = (let (zs, w') = iuw_eval args nt w in (zs, IUDUX_win w'))"
| "iudux_eval args nt (IUDUX_agg p a) =
     (let (zs, a') = uua_eval args p (args_n args) nt a in (map itab zs, IUDUX_agg p a'))"

fun iudux_tune :: "ireq list \<Rightarrow> iuduaux_x \<Rightarrow> iuduaux_x" where
  "iudux_tune rq (IUDUX_win w) = IUDUX_win (iuw_tune rq w)"
| "iudux_tune rq d = d"

subsection \<open>Buffers\<close>

type_synonym uebuf2 = "event_data mebuf2"
type_synonym uebufn = "event_data mebufn"
type_synonym uebuf2S = "event_data mebuf2S"

subsection \<open>Traversal of the Since buffer\<close>

text \<open>The indices are chosen once per time point, after its table is added.  The parameter @{text rd}
  reads the result, either at once or by keeping the structure to read it later.\<close>

fun iuedsx_eval_since :: "(args \<Rightarrow> iudsaux_x \<Rightarrow> 'z) \<Rightarrow> ireq list \<Rightarrow> args \<Rightarrow> 'z list \<Rightarrow> uebuf2S \<Rightarrow>
    iudsaux_x \<Rightarrow> 'z list \<times> uebuf2S \<times> iudsaux_x" where
  "iuedsx_eval_since rd rq args rs (xs, ys, ts, skew) aux =
    (case mbuf_t_cases ys of (None, ys') \<Rightarrow>
      (case mbuf_t_cases xs of (Some x, xs') \<Rightarrow>
        (case mbuf_t_cases ts of (Some t, ts') \<Rightarrow>
          (if skew \<or> memL (args_ivl args) 0
           then (rev rs, ((mbuf_t_Cons x xs'), mbuf_t_empty, (mbuf_t_Cons t ts'), skew), aux)
           else (let aux' = iudsx_join args x (iudsx_add_new_ts args t aux)
             in (rev (rd args aux' # rs), (xs', mbuf_t_empty, ts', True), aux')))
        | (None, ts') \<Rightarrow> (rev rs, ((mbuf_t_Cons x xs'), mbuf_t_empty, mbuf_t_empty, skew), aux))
      | (None, xs') \<Rightarrow> (rev rs, (mbuf_t_empty, mbuf_t_empty, ts, skew), aux))
    | (Some y, ys') \<Rightarrow>
      if skew then iuedsx_eval_since rd rq args rs (xs, ys', ts, False) (iudsx_tune rq (iudsx_add_new_table args y aux))
      else
      (case mbuf_t_cases xs of (Some x1, xs1) \<Rightarrow>
        (case mbuf_t_cases ts of (Some t1, ts1) \<Rightarrow>
          (let aux1 = iudsx_tune rq
                 (iudsx_add_new_table args y (iudsx_join args x1 (iudsx_add_new_ts args t1 aux)))
           in iuedsx_eval_since rd rq args (rd args aux1 # rs) (xs1, ys', ts1, False) aux1)
        | (None, ts1) \<Rightarrow> (rev rs, ((mbuf_t_Cons x1 xs1), (mbuf_t_Cons y ys'), ts1, skew), aux))
      | (None, xs1) \<Rightarrow> (rev rs, (mbuf_t_empty, (mbuf_t_Cons y ys'), ts, skew), aux)))"

declare iuedsx_eval_since.simps[simp del]

(*<*)
end
(*>*)
