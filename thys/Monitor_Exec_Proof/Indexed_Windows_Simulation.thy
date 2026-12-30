(*<*)
theory Indexed_Windows_Simulation
  imports Window_Dispatch_Simulation "Monitor_Impl_Proof.Monitor_Instance_Valid"
begin
(*>*)

section \<open>Correctness of the indexed windows\<close>

subsection \<open>Forgetting the indices\<close>

definition icnt_abs :: "icntset \<Rightarrow> cntset" where
  "icnt_abs cc = (tmap (fst cc), wset (snd cc))"

definition isw_abs :: "iswaux \<Rightarrow> swaux" where
  "isw_abs aux = (case aux of (t, pend, win, cc) \<Rightarrow> (t, pend, win, icnt_abs cc))"

fun ims_abs :: "iemsaux \<Rightarrow> event_data emsaux" where
  "ims_abs (t, gc, msk, dp, di, ti, ii, tui, is, tus) =
     (t, gc, msk, dp, di, wset ti, tm_map ii, tm_map tui, tm_map is, tm_map tus)"

definition iuw_abs :: "iuwaux \<Rightarrow> uwaux" where
  "iuw_abs aux = (case aux of (nts, win, rest, len, bend, cc, dn) \<Rightarrow>
     (nts, win, rest, len, bend, icnt_abs cc, map iset dn))"

lemma iuw_abs_tuple[simp]:
  "iuw_abs (nts, win, rest, len, bend, cc, dn) = (nts, win, rest, len, bend, icnt_abs cc, map iset dn)"
  by (simp add: iuw_abs_def)

lemma snd_icnt_abs[simp]: "snd (icnt_abs cc) = wset (snd cc)"
  by (simp add: icnt_abs_def)

subsection \<open>Count set\<close>

lemma icnt_abs_add1: "icnt_abs (icnt_add1 t cc) = cnt_add1 t (icnt_abs cc)"
proof -
  obtain c s where cc: "cc = (c, s)" by (cases cc)
  have "tmap (snd (tupdate cnt_up t c)) = Mapping.update t (case Mapping.lookup (tmap c) t of None \<Rightarrow> 1 | Some k \<Rightarrow> k + 1) (tmap c)"
    by (rule mapping_eqI) (auto simp: tupdate lookup_update' split: option.split)
  then show ?thesis using tupdate(1)[of cnt_up t c]
    by (cases "tupdate cnt_up t c") (auto simp: cc icnt_abs_def icnt_add1_def cnt_add1_def split: option.splits)
qed

lemma icnt_abs_del1: "icnt_abs (icnt_del1 t cc) = cnt_del1 t (icnt_abs cc)"
proof -
  obtain c s where cc: "cc = (c, s)" by (cases cc)
  have "tmap (snd (tupdate cnt_down t c)) = (case Mapping.lookup (tmap c) t of None \<Rightarrow> tmap c
      | Some k \<Rightarrow> if k \<le> 1 then Mapping.delete t (tmap c) else Mapping.update t (k - 1) (tmap c))"
    by (rule mapping_eqI) (auto simp: tupdate lookup_update' Mapping_lookup_delete split: option.split)
  then show ?thesis using tupdate(1)[of cnt_down t c]
    by (cases "tupdate cnt_down t c") (auto simp: cc icnt_abs_def icnt_del1_def cnt_del1_def split: option.splits)
qed

lemma icnt_abs_fold_add1: "icnt_abs (fold icnt_add1 xs cc) = fold cnt_add1 xs (icnt_abs cc)"
  by (induct xs arbitrary: cc) (simp_all add: icnt_abs_add1)

lemma icnt_abs_fold_del1: "icnt_abs (fold icnt_del1 xs cc) = fold cnt_del1 xs (icnt_abs cc)"
  by (induct xs arbitrary: cc) (simp_all add: icnt_abs_del1)

lemma icnt_abs_add: "icnt_abs (icnt_add T cc) = cnt_add T (icnt_abs cc)"
  by (simp add: icnt_add_def cnt_add_def icnt_abs_fold_add1)

lemma icnt_abs_del: "icnt_abs (icnt_del T cc) = cnt_del T (icnt_abs cc)"
  by (simp add: icnt_del_def cnt_del_def icnt_abs_fold_del1)

subsection \<open>Window of a closed left operand\<close>

lemma isw_move_abs:
  "isw_move args nt pend win cc = (pend', win', cc') \<Longrightarrow>
     sw_move args nt pend win (icnt_abs cc) = (pend', win', icnt_abs cc')"
proof (induct args nt pend win cc arbitrary: pend' win' cc' rule: isw_move.induct)
  case (1 args nt pend win cc)
  obtain eo pq where h: "safe_hd pend = (eo, pq)" by (cases "safe_hd pend")
  show ?case
  proof (cases eo)
    case None
    then show ?thesis using 1(3) by (simp add: sw_move.simps[of args nt pend] isw_move.simps[of args nt pend] h)
  next
    case (Some e)
    then show ?thesis
      using 1(1)[OF h[symmetric] Some] 1(2)[OF h[symmetric] Some] 1(3)
      by (simp add: sw_move.simps[of args nt pend] isw_move.simps[of args nt pend] h icnt_abs_add
          split: if_splits)
  qed
qed

lemma isw_expire_abs:
  "isw_expire args nt win cc = (win', cc') \<Longrightarrow>
     sw_expire args nt win (icnt_abs cc) = (win', icnt_abs cc')"
proof (induct args nt win cc arbitrary: win' cc' rule: isw_expire.induct)
  case (1 args nt win cc)
  show ?case
    using 1 by (subst sw_expire.simps, subst (asm) isw_expire.simps)
      (auto simp: icnt_abs_del split: prod.splits option.splits if_splits)
qed

lemma isw_abs_add_new_ts: "isw_abs (isw_add_new_ts args nt aux) = sw_add_new_ts args nt (isw_abs aux)"
  by (auto simp: isw_abs_def isw_add_new_ts_def sw_add_new_ts_def
      dest!: isw_move_abs isw_expire_abs split: prod.splits)

lemma isw_abs_join: "isw_abs (isw_join args X aux) = sw_join args X (isw_abs aux)"
  by (simp add: isw_abs_def isw_join_def sw_join_def icnt_abs_def split: prod.splits)

lemma isw_abs_add_new_table:
  "isw_abs (isw_add_new_table args X aux) = sw_add_new_table args X (isw_abs aux)"
  by (simp add: isw_abs_def isw_add_new_table_def sw_add_new_table_def icnt_abs_add split: prod.splits)

lemma iset_isw_result: "iset (isw_result aux) = sw_result args (isw_abs aux)"
  by (simp add: isw_abs_def isw_result_def sw_result_def icnt_abs_def wset_def split: prod.splits)

subsection \<open>Since of a general left operand\<close>

lemma iemsaux_cases:
  fixes daux :: iemsaux
  obtains t gc msk data_prev data_in table_in idx_in tuple_in idx_since tuple_since
  where "daux = (t, gc, msk, data_prev, data_in, table_in, idx_in, tuple_in,
    idx_since, tuple_since)"
  by (metis prod.collapse)

lemma tm_map_simps:
  "tm_map tm_empty = Mapping.empty"
  "tm_map (ei_add msk X i) = eidx_union (tm_map i) (eidx msk X)"
  "tm_map (ei_del msk X i) = eidx_minus (tm_map i) (eidx msk X)"
  "tm_map (icluster (Some \<circ> eproj msk) X) = eidx msk X"
  "tm_map (tm_update_set v X m) = upd_set (tm_map m) (\<lambda>_. v) X"
  "tm_map (tm_delete_set X m) = mapping_delete_set (tm_map m) X"
  "tm_map (tm_filter P m) = Mapping.filter (\<lambda>k _. P k) (tm_map m)"
  by (simp_all add: tm_empty_def ei_add_def ei_del_def icluster_def eidx_def tm_update_set_def
      tm_delete_set_def tm_filter_def tm_of_inverse)

lemma tm_map_queries:
  "tm_keys m = Mapping.keys (tm_map m)"
  "{x \<in> X. tm_get m x = None} = minus_keys X (tm_map m)"
  by (auto simp: tm_keys_def tm_get_def minus_keys_def Mapping.keys_dom_lookup)

lemma fold_filter_set_tm: "fold filter_set xs (tm_map m, D) = map_prod tm_map id (fold tm_expire xs (m, D))"
proof (induct xs arbitrary: m D)
  case (Cons x xs)
  obtain m' D' where e: "tm_expire x (m, D) = (m', D')" by fastforce
  then have "filter_set x (tm_map m, D) = (tm_map m', D')"
    by (cases "filter_set x (tm_map m, D)") (auto simp: tm_expire_def tm_of_inverse)
  then show ?case by (simp add: e Cons)
qed simp

lemma fold_move_tm: "fold (upd_set_keys (\<lambda>X t. {as \<in> X. valid_tuple (tm_map s) (t, as)})) xs (tm_map m, D) =
  map_prod tm_map id (fold (\<lambda>(t, X) (m, Z).
    let A = {as \<in> X. case tm_get s as of None \<Rightarrow> False | Some u \<Rightarrow> u \<le> t} in
    (tm_update_set t A m, Z \<union> A)) xs (m, D))"
  by (induct xs arbitrary: m D)
    (auto simp: upd_set_keys.simps valid_tuple_def tm_get_def Let_def tm_map_simps(5)[symmetric])

lemma ims_abs_shift_end: "ims_abs (ieshift_end args nt a) = eshift_end args nt (ims_abs a)"
  by (cases a rule: iemsaux_cases)
    (simp add: Let_def fold_filter_set_tm tm_map_simps eidx_upd_def split: prod.splits)

lemma ims_abs_add_new_ts': "ims_abs (ieadd_new_ts_msaux' args nt a) = eadd_new_ts_msaux' args nt (ims_abs a)"
proof (cases a rule: iemsaux_cases)
  case (1 t gc msk dp di ti ii tui iu tus)
  obtain q move where q: "takedropWhile_queue (\<lambda>(t, X). memL (args_ivl args) (nt - t)) dp = (q, move)" by fastforce
  show ?thesis
    unfolding 1 ims_abs.simps ieadd_new_ts_msaux'.simps eadd_new_ts_msaux'.simps Let_def q prod.case
      fold_move_tm[unfolded Let_def]
    by (simp add: tm_map_simps eidx_upd_def split: prod.split)
qed

lemma ims_abs_add_new_ts: "ims_abs (ieadd_new_ts_msaux args nt a) = eadd_new_ts_msaux args nt (ims_abs a)"
  by (simp add: ieadd_new_ts_msaux_def eadd_new_ts_msaux_def ims_abs_shift_end ims_abs_add_new_ts')

lemma ims_abs_gc: "ims_abs (iegc_msaux args a) = egc_msaux args (ims_abs a)"
  by (cases a rule: iemsaux_cases) (simp add: Let_def tm_map_simps tm_map_queries eidx_upd_def)

lemma ims_abs_add_new_table_lz:
  "ims_abs (ieadd_new_table_lz args X a) = eadd_new_table_lz args X (ims_abs a)"
  by (cases a rule: iemsaux_cases) (simp add: Let_def tm_map_simps tm_map_queries eidx_upd_def)

lemma ims_abs_join: "ims_abs (iejoin_msaux args Y a) = ejoin_msaux args Y (ims_abs a)"
proof (cases a rule: iemsaux_cases)
  case (1 t gc msk dp di ti ii tui iu tus)
  show ?thesis
    unfolding 1 ims_abs.simps iejoin_msaux.simps ejoin_msaux.simps Let_def tm_split_def prod.case snd_conv
      tm_delete_idx_def idx_tuples_def esemi_idx_def
    by (simp only: if_distrib[of ims_abs] if_distrib[of tm_map] if_distrib[of wset] ims_abs.simps
        tm_map_simps wset_wsub_idx wset_wsub wset_wclear idx_tuples_def cong: if_cong)
qed

lemma ims_abs_gc_join: "ims_abs (iegc_join_msaux args Y a) = egc_join_msaux args Y (ims_abs a)"
  by (cases a rule: iemsaux_cases) (simp only: iegc_join_msaux.simps egc_join_msaux.simps ims_abs.simps
      if_distrib[of "ims_abs"] ims_abs_join ims_abs_gc)

lemma ims_abs_gc_join_lz: "ims_abs (iegc_join_lz args Y a) = egc_join_lz args Y (ims_abs a)"
  by (simp add: iegc_join_lz_def egc_join_lz_def ims_abs_join ims_abs_gc_join)

lemma iset_ieresult: "iset (ieresult_msaux a) = eresult_msaux args (ims_abs a)"
  by (cases a rule: iemsaux_cases) (simp add: wset_def)

subsection \<open>Until of a closed left operand\<close>

lemma iuw_extend_abs:
  "uw_extend args ts0 win rest bend (icnt_abs cc) =
     (case iuw_extend args ts0 win rest bend cc of (w, r, b, c) \<Rightarrow> (w, r, b, icnt_abs c))"
proof (induct args ts0 win rest bend cc rule: iuw_extend.induct)
  case (1 args ts0 win rest bend cc)
  show ?case
    by (subst uw_extend.simps, subst iuw_extend.simps)
      (use 1 in \<open>auto simp: icnt_abs_add split: prod.splits option.splits\<close>)
qed

lemma iuw_abs_step: "iuw_abs (iuw_step args ts0 aux) = uw_step args ts0 (iuw_abs aux)"
proof -
  obtain nts win rest len bend cc dn where a: "aux = (nts, win, rest, len, bend, cc, dn)"
    by (cases aux) auto
  obtain win1 rest1 bend1 cc1 where x: "iuw_extend args ts0 win rest bend cc = (win1, rest1, bend1, cc1)"
    by (cases "iuw_extend args ts0 win rest bend cc") auto
  have u: "uw_extend args ts0 win rest bend (icnt_abs cc) = (win1, rest1, bend1, icnt_abs cc1)"
    by (simp add: iuw_extend_abs x)
  obtain eo w' where h: "safe_hd win1 = (eo, w')" by (cases "safe_hd win1")
  show ?thesis
    by (cases eo) (simp_all add: a x u h iuw_abs_def iuw_step_def uw_step_def Let_def icnt_abs_del
        wset_def[symmetric])
qed

lemma iuw_abs_shift: "iuw_abs (iuw_shift args nt aux) = uw_shift args nt (iuw_abs aux)"
proof (induct args nt aux rule: iuw_shift.induct)
  case (1 args nt aux)
  obtain nts win rest len bend cc dn where a: "aux = (nts, win, rest, len, bend, cc, dn)"
    by (cases aux) auto
  obtain to nts' where h: "safe_hd nts = (to, nts')" by (cases "safe_hd nts")
  show ?case
  proof (cases to)
    case None
    then show ?thesis
      by (subst iuw_shift.simps, subst uw_shift.simps) (simp add: a h)
  next
    case (Some ts0)
    show ?thesis
    proof (cases "memR (args_ivl args) (nt - ts0) \<or> len = 0")
      case True
      then show ?thesis using Some
        by (subst iuw_shift.simps, subst uw_shift.simps) (simp add: a h)
    next
      case False
      note IH = 1[OF a[symmetric] refl refl refl refl refl h[symmetric] Some False]
      show ?thesis using Some False IH[unfolded iuw_abs_step]
        by (subst iuw_shift.simps, subst uw_shift.simps)
          (simp add: a h)
    qed
  qed
qed

lemma iuw_abs_add_new: "iuw_abs (iuw_add_new args rel1 rel2 nt aux) = uw_add_new args rel1 rel2 nt (iuw_abs aux)"
  using iuw_abs_shift[of args nt aux]
  by (auto simp: iuw_add_new_def uw_add_new_def iuw_abs_def Let_def split: prod.splits)

lemma iuw_eval_abs: "iuw_eval args nt aux = (zs, aux') \<Longrightarrow>
    uw_eval args nt (iuw_abs aux) = (map iset zs, iuw_abs aux')"
  using iuw_abs_shift[of args nt aux]
  by (auto simp: iuw_eval_def uw_eval_def iuw_abs_def rev_map split: prod.splits)

subsection \<open>Dispatched structures\<close>

fun riu :: "iudsaux_x \<Rightarrow> udsaux_x" where
  "riu (IUDSX_gen g) = UDSX_gen (ims_abs g)"
| "riu (IUDSX_win w) = UDSX_win (isw_abs w)"
| "riu (IUDSX_agg p q a) = UDSX_wagg p q a"
| "riu (IUDSX_rep d) = UDSX_rep d"

fun riud :: "iuduaux_x \<Rightarrow> uduaux_x" where
  "riud (IUDUX_gen d) = UDUX_gen d"
| "riud (IUDUX_win w) = UDUX_win (iuw_abs w)"
| "riud (IUDUX_agg p a) = UDUX_wagg p a"

lemma riu_init[simp]: "riu (iudsx_init args msk) = udsx_init args msk"
  by (simp add: iudsx_init_def udsx_init_def isw_init_def ims_init_def isw_abs_def icnt_abs_def sw_init_def einit_msaux_def tm_map_simps(1))

lemma riu_init_agg[simp]: "riu (iudsx_init_agg args p) = udsx_init_agg args p None"
  by (simp add: iudsx_init_agg_def udsx_init_agg_def)

lemma riud_init[simp]: "riud (iudux_init args) = udux_init args"
  by (simp add: iudux_init_def udux_init_def iuw_init_def iuw_abs_def icnt_abs_def uw_init_def)

lemma riud_init_agg[simp]: "riud (iudux_init_agg args p) = udux_init_agg args p"
  by (simp add: iudux_init_agg_def udux_init_agg_def)

lemma riu_add_new_ts[simp]: "riu (iudsx_add_new_ts args nt d) = udsx_add_new_ts args nt (riu d)"
  by (cases d) (simp_all add: isw_abs_add_new_ts ims_abs_add_new_ts)

lemma riu_join[simp]: "riu (iudsx_join args X d) = udsx_join args X (riu d)"
  by (cases d) (simp_all add: isw_abs_join ims_abs_gc_join_lz)

lemma riu_add_new_table[simp]: "riu (iudsx_add_new_table args X d) = udsx_add_new_table args X (riu d)"
  by (cases d) (simp_all add: isw_abs_add_new_table ims_abs_add_new_table_lz)

lemma riu_replay[simp]: "riu (iudsx_replay d) = udsx_replay (riu d)"
  by (cases d) simp_all

lemma riu_index[simp]: "riu (iudsx_index args d) = udsx_index args (riu d)"
proof -
  have "riu (fold (iudsx_event args) es d) = fold (udsx_event args) es (riu d)" for es d
    by (induct es arbitrary: d) (simp_all add: iudsx_event_def udsx_event_def split: sum.split)
  then show ?thesis
    by (cases "(args, d)" rule: iudsx_index.cases) simp_all
qed

lemma iset_iudsx_result[simp]: "iset (iudsx_result args d) = udsx_result args (riu d)"
  by (cases d) (simp_all add: iset_isw_result iset_ieresult)

lemma isw_abs_tune: "isw_abs (isw_tune rq a) = isw_abs a"
  by (simp add: isw_abs_def isw_tune_def icnt_abs_def split: prod.splits)

lemma ims_abs_tune: "ims_abs (iems_tune rq a) = ims_abs a"
  by (cases a rule: iemsaux_cases) simp

lemma iuw_abs_tune: "iuw_abs (iuw_tune rq a) = iuw_abs a"
  by (simp add: iuw_abs_def iuw_tune_def icnt_abs_def split: prod.splits)

lemma riu_tune[simp]: "riu (iudsx_tune rq d) = riu d"
  by (cases d) (simp_all add: isw_abs_tune ims_abs_tune)

lemma riud_tune[simp]: "riud (iudux_tune rq d) = riud d"
  by (cases d) (simp_all add: iuw_abs_tune)

lemma riud_add_new: "udux_add_new args msk rel1 rel2 nt (riud d) = riud (iudux_add_new args msk rel1 rel2 nt d)"
  by (cases d) (simp_all add: iuw_abs_add_new)

lemma riud_eval:
  "udux_eval args nt (riud d) = (case iudux_eval args nt d of (zs, d') \<Rightarrow> (map iset zs, riud d'))"
proof (cases d)
  case (IUDUX_win w)
  then show ?thesis
    using iuw_eval_abs[of args nt w] by (cases "iuw_eval args nt w") simp
next
  case (IUDUX_gen g)
  then show ?thesis by (cases "geval_dq args nt g") (simp add: comp_def)
next
  case (IUDUX_agg p a)
  then show ?thesis by (cases "uua_eval args p (args_n args) nt a") (simp add: comp_def)
qed

text \<open>The results are read by @{text rd}, and @{text h} is the table that this gives.\<close>

lemma iuedsx_eval_since_abs:
  assumes rd: "\<And>args d. h (rd args d) = udsx_result args (riu d)"
  shows "uedsx_eval_since args (map h rs) buf (riu aux) =
     (case iuedsx_eval_since rd rq args rs buf aux of (zs, b, a) \<Rightarrow> (map h zs, b, riu a))"
  using assms
proof (induct rd rq args rs buf aux rule: iuedsx_eval_since.induct)
  case (1 rd rq args rs xs ys ts skew aux)
  obtain y ys' where y: "mbuf_t_cases ys = (y, ys')" by (cases "mbuf_t_cases ys")
  obtain x xs' where x: "mbuf_t_cases xs = (x, xs')" by (cases "mbuf_t_cases xs")
  obtain t ts' where t: "mbuf_t_cases ts = (t, ts')" by (cases "mbuf_t_cases ts")
  note simps = uedsx_eval_since.simps[of args _ xs ys ts skew]
    iuedsx_eval_since.simps[of rd rq args _ xs ys ts skew]
  show ?case
  proof (cases y)
    case None
    then show ?thesis
      unfolding simps using x y t by (cases x; cases t) (simp_all add: rev_map Let_def 1(3))
  next
    case Y: (Some y1)
    show ?thesis
    proof (cases skew)
      case True
      have IH: "uedsx_eval_since args (map h rs) (xs, ys', ts, False)
          (udsx_add_new_table args y1 (riu aux)) =
        (case iuedsx_eval_since rd rq args rs (xs, ys', ts, False) (iudsx_tune rq (iudsx_add_new_table args y1 aux)) of
          (zs, b, a) \<Rightarrow> (map h zs, b, riu a))"
        using 1(1)[OF y[symmetric] Y True] by (simp add: 1(3))
      show ?thesis
        unfolding simps using y Y True IH by simp
    next
      case False
      show ?thesis
      proof (cases x)
        case None
        then show ?thesis unfolding simps using x y Y False by (simp add: rev_map)
      next
        case X: (Some x1)
        show ?thesis
        proof (cases t)
          case None
          then show ?thesis unfolding simps using x y t Y X False by (simp add: rev_map)
        next
          case T: (Some t1)
          let ?a = "iudsx_tune rq
            (iudsx_add_new_table args y1 (iudsx_join args x1 (iudsx_add_new_ts args t1 aux)))"
          have IH: "uedsx_eval_since args (map h (rd args ?a # rs)) (xs', ys', ts', False)
              (riu ?a) =
            (case iuedsx_eval_since rd rq args (rd args ?a # rs) (xs', ys', ts', False) ?a of
              (zs, b, a) \<Rightarrow> (map h zs, b, riu a))"
            by (rule 1(2)[OF y[symmetric] Y False x[symmetric] X t[symmetric] T refl 1(3)])
          show ?thesis
            unfolding simps using x y t Y X T False IH by (simp add: Let_def 1(3))
        qed
      qed
    qed
  qed
qed
(*<*)
end
(*>*)
