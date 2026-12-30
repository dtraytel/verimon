(*<*)
theory Efficient_Summaries
  imports Efficient_Map_Updates
begin
(*>*)

section \<open>Code for summaries of groups\<close>

subsection \<open>Groups and result tuples\<close>

definition at_least :: "nat \<Rightarrow> 'a list \<Rightarrow> bool" where
  "at_least n xs \<longleftrightarrow> n \<le> length xs"

lemma at_least_code[code]: "at_least n xs \<longleftrightarrow> n = 0 \<or> (case xs of [] \<Rightarrow> False | _ # xs \<Rightarrow> at_least (n - 1) xs)"
  by (cases n; cases xs) (simp_all add: at_least_def)

lemma gkey_code[code]: "gkey k pos x = (if k = 0 then if at_least pos x then Some x else None
    else case x of [] \<Rightarrow> None | _ # x \<Rightarrow> gkey (k - 1) pos x)"
  by (cases k; cases x) (simp_all add: gkey_def at_least_def)

lemma mkr_code[code]: "mkr p g v = ins_at p v g"
  by (simp add: mkr_def ins_at_eq)

lemma ugmr_eq: "ugmr_q None pos u m = {mkr pos g (u s) | g s. Mapping.lookup m g = Some s}"
  by (force simp: ugmr_q_def ugmr_def uqok_def gmr_def mkr_def Mapping.keys_dom_lookup dom_def image_iff
      split: option.splits)

lemma ares_code[code]: "ares (g0, \<omega>, f, k, pos) m = (if g0 \<and> Mapping.is_empty m then {[eval_agg_op \<omega> {}]}
    else ugmr_q None pos (aval (fst \<omega>)) m)"
  by (simp only: ares_eq ugmr_eq)

subsection \<open>Values of groups of floats\<close>

text \<open>The entries of the tree of values are the sorted values with their numbers of occurrences.\<close>

lemma csorted_vpairs: "csorted_list_of_set (vpairs (RBT_Mapping t)) = map (\<lambda>(v, c). (v, enat c)) (RBT_Mapping2.entries t)"
proof -
  let ?c = "comparator_event_data" and ?es = "RBT_Mapping2.entries t"
  let ?p = "comparator_prod ?c (\<lambda>x y :: enat. if x = y then order.Eq else if x < y then order.Lt else order.Gt)" and ?xs = "map (\<lambda>(v, c). (v, enat c)) ?es"
  have c: "ID CCOMPARE(event_data) = Some ?c" by (simp add: ID_def ccompare_event_data_def)
  have p: "ID CCOMPARE(event_data \<times> enat) = Some ?p"
    by (simp add: ID_def ccompare_prod_def ccompare_event_data_def ccompare_enat_def)
  note lin = ID_ccompare[OF p]
  have lt: "lt_of_comp ?p (x, n) (y, k)" if "lt_of_comp ?c x y" for x y n k
    using that by (cases "?c x y") (simp_all add: lt_of_comp_def comparator_prod_def comp_lex_unfolds)
  have "sorted_wrt (le_of_comp ?c) (map fst ?es)" and d: "distinct (map fst ?es)"
    using mapping_rbt.impl_of[of t] linorder.rbt_sorted_entries[OF ID_ccompare[OF c]]
      linorder.distinct_entries[OF ID_ccompare[OF c]]
    by (auto simp: RBT_Mapping2.entries.rep_eq c dest: ord.is_rbt_rbt_sorted)
  then have "sorted_wrt (lt_of_comp ?c) (map fst ?es)"
    using linorder.strict_sorted_iff[OF ID_ccompare[OF c]] by blast
  then have "sorted_wrt (lt_of_comp ?p) ?xs"
    by (auto simp: sorted_wrt_map intro: lt elim!: sorted_wrt_mono_rel[rotated])
  then have s: "sorted_wrt (le_of_comp ?p) ?xs" "distinct ?xs"
    using linorder.strict_sorted_iff[OF lin] by blast+
  have k: "(v, k) \<in> set ?es \<longleftrightarrow> Mapping.lookup (RBT_Mapping t) v = Some k" for v k
    unfolding lookup_Mapping_code(1) using map_of_eq_Some_iff[OF d, of v k] by (simp add: c)
  have "vpairs (RBT_Mapping t) = set ?xs"
  proof (rule set_eqI)
    fix x
    show "x \<in> vpairs (RBT_Mapping t) \<longleftrightarrow> x \<in> set ?xs"
      by (cases x) (auto simp: vpairs_def Mapping.keys_dom_lookup k image_iff simp del: RBT_Mapping_def split: prod.split; force)
  qed
  then show ?thesis using csorted_list_of_set_set[OF p s] by (simp add: csorted_list_of_set_def p del: RBT_Mapping_def)
qed

lemma vlist_code[code]:
  "vlist (RBT_Mapping t) = concat (map (\<lambda>(v, c). replicate c v) (RBT_Mapping2.entries t))"
  by (auto simp: vlist_def flatten_multiset_def csorted_vpairs simp del: RBT_Mapping_def intro!: arg_cong[of _ _ concat])

subsection \<open>Steps in one descent\<close>

text \<open>A step finds its group once; only the last tuple of a group takes a second descent, which deletes the
  group.  A result tuple is built only if the group's value changes.\<close>

lemma chg_code[code]: "chg (x, b) T = (if b then Set.insert x T else Set.remove x T)"
  by auto

lemma replace_code[code]: "replace old new = (case old of
     None \<Rightarrow> (case new of None \<Rightarrow> [] | Some y \<Rightarrow> [(y, True)])
   | Some x \<Rightarrow> (case new of None \<Rightarrow> [(x, False)]
     | Some y \<Rightarrow> if x = y then [] else [(x, False), (y, True)]))"
  by (simp add: replace_def split: option.split)

definition no_group :: "bool \<Rightarrow> ty Formula.agg_op \<Rightarrow> asums \<Rightarrow> event_data tuple option" where
  "no_group g0 \<omega> m = (if g0 \<and> Mapping.is_empty m then Some [eval_agg_op \<omega> {}] else None)"

lemma astep_code[code]: "astep (g0, \<omega>, f, k, pos) (x, b) (n, m) = (case gkey k pos x of
     None \<Rightarrow> ((n, m), [])
   | Some g \<Rightarrow> let v = umeval_trm f x in if agood \<omega> v then
       (case mupd2 g (\<lambda>s. let s = (case s of None \<Rightarrow> snil \<omega> | Some s \<Rightarrow> s) in if b then sins v s else sdel v s) m of
         (old, s, m') \<Rightarrow> if ssize s = 0 then (let m' = Mapping.delete g m in ((n, m'), replace
             (case old of None \<Rightarrow> no_group g0 \<omega> m | Some r \<Rightarrow> Some (mkr pos g (aval (fst \<omega>) r))) (no_group g0 \<omega> m')))
           else ((n, m'), case old of
             None \<Rightarrow> replace (no_group g0 \<omega> m) (Some (mkr pos g (aval (fst \<omega>) s)))
           | Some r \<Rightarrow> (let u = aval (fst \<omega>) r; u' = aval (fst \<omega>) s in
               if u = u' then [] else [(mkr pos g u, False), (mkr pos g u', True)])))
       else ((if b then Suc n else n - 1, m), []))"
proof -
  have "replace (Some (mkr pos g u)) (Some (mkr pos g u')) =
      (if u = u' then [] else [(mkr pos g u, False), (mkr pos g u', True)])" for g u u'
    by (simp add: replace_def)
  then show ?thesis
    by (auto simp: astep.simps mupd2_def mupd_def no_group_def Let_def Mapping_lookup_delete Mapping.lookup_update
        split: option.split)
qed

text \<open>Most changes of a table do not reach its derived tables.\<close>

definition krun :: "tkey \<Rightarrow> change list \<Rightarrow> kstate \<Rightarrow> kstate \<times> change list" where
  "krun f = crun (kstep f)"

lemma krun_code[code]: "krun f cs s = (case (f, s) of
     (KAgg p, KSums n m) \<Rightarrow> (case crun (astep p) cs (n, m) of ((n, m), ds) \<Rightarrow> (KSums n m, ds))
   | _ \<Rightarrow> crun (kstep f) cs s)"
proof -
  have "crun (kstep (KAgg p)) cs (KSums n m) = (case crun (astep p) cs (n, m) of ((n, m), ds) \<Rightarrow> (KSums n m, ds))" for p n m
    by (induct cs arbitrary: n m) (simp_all add: Let_def split: prod.split)
  then show ?thesis by (simp add: krun_def split: tkey.split kstate.split)
qed

lemma upd_code[code]:
  "tupd cs A = (if cs = [] then A else case A of ITab T V \<Rightarrow> ITab (chgs cs T) (map (clu_upd cs) V))"
  "clu_upd cs (ICl f m B) = (let (m, ds) = krun f cs m in ICl f m (map_option (tupd ds) B))"
  by (cases A) (auto simp: upd_Nil(1)[of "ITab _ _", simplified] krun_def)

subsection \<open>The state of a table\<close>

definition astep_ins :: "eaggp \<Rightarrow> event_data tuple \<Rightarrow> nat \<times> asums \<Rightarrow> nat \<times> asums" where
  "astep_ins p x st = fst (astep p (x, True) st)"

lemma astep_ins_code[code]: "astep_ins (g0, \<omega>, f, k, pos) x (n, m) = (case gkey k pos x of
     None \<Rightarrow> (n, m)
   | Some g \<Rightarrow> let v = umeval_trm f x in if agood \<omega> v
       then (n, mupdw g (\<lambda>s. sins v (case s of None \<Rightarrow> snil \<omega> | Some s \<Rightarrow> s)) m) else (Suc n, m))"
proof -
  have i: "insort1 y ys \<noteq> []" for y :: "'c :: linorder" and ys by (cases ys) simp_all
  have "get_length (rank_ins v l) \<noteq> 0" for v l
    by (cases l) (simp_all add: get_length_def length_treelist_def insert_treelist.rep_eq i)
  then have "ssize (sins v s) = 0 \<longleftrightarrow> False" for v s by (cases s) simp_all
  note [simp] = this[unfolded eq_False]
  show ?thesis
    by (auto simp: astep_ins_def astep.simps mupdw_def Let_def split: option.split)
qed

lemma astate_code[code]: "astate p T = (if finite T then fold (astep_ins p) (csl T) (0, Mapping.empty)
    else (1, Mapping.empty))"
proof (cases "finite T")
  case True
  have e: "astate p {} = (0, Mapping.empty)"
  proof -
    have "abad p {} = {}" "agrp p {} g = {}" for g by (cases p; simp)+
    then show ?thesis by (simp add: astate_def Mapping.empty_def Mapping_inject mapping_eqI Mapping.lookup.abs_eq)
  qed
  have r: "fst (crun s (map (\<lambda>x. (x, True)) xs) m) = fold (\<lambda>x. fst \<circ> s (x, True)) xs m" for s xs m
    by (induct xs arbitrary: m) (simp_all add: Let_def case_prod_beta)
  have "exact (map (\<lambda>x. (x, True)) (csl T)) {}" "chgs (map (\<lambda>x. (x, True)) (csl T)) {} = T"
    using exact_csl(1)[OF True, of "{}"] by (simp_all add: chgs_all set_csl_ed[OF True])
  then have "astate p T = fst (crun (astep p) (map (\<lambda>x. (x, True)) (csl T)) (astate p {}))"
    using crun_follows[OF follows_astep[of p], of "{}" "map (\<lambda>x. (x, True)) (csl T)"] by auto
  moreover have "(\<lambda>x. fst \<circ> astep p (x, True)) = astep_ins p" by (simp add: fun_eq_iff astep_ins_def)
  ultimately show ?thesis using True by (simp only: r e if_True)
qed (simp add: astate_def)

subsection \<open>Aggregation of a table\<close>

text \<open>An aggregation that is not kept is computed from the summaries, too.  If some value has no
  summary, it is computed from the groups' tuples (@{text uagg_gen}).\<close>

definition uagg_gen :: "eaggp \<Rightarrow> utable \<Rightarrow> utable" where
  "uagg_gen = uagg"

lemmas uagg_gen_code[code] = uagg.simps[folded uagg_gen_def]

definition uagg_sum :: "eaggp \<Rightarrow> utable \<Rightarrow> utable" where
  "uagg_sum = uagg"

lemma uagg_sum_code[code]: "uagg_sum p T = (case astate p T of (n, m) \<Rightarrow> if n = 0 then ares p m else uagg_gen p T)"
  using ares_uagg[of p T] by (cases "astate p T") (simp add: uagg_gen_def uagg_sum_def)

text \<open>The empty mappings are built once.\<close>

definition no_sums :: asums where "no_sums = Mapping.empty"

definition no_ints :: "(event_data tuple, integer) mapping" where "no_ints = Mapping.empty"

lemma no_sums_code[code]: "no_sums = RBT_Mapping RBT_Mapping2.empty"
  by (simp only: no_sums_def RBT_Mapping_empty)

lemma no_ints_code[code]: "no_ints = RBT_Mapping RBT_Mapping2.empty"
  by (simp only: no_ints_def RBT_Mapping_empty)

lemma empty_unfold[code_unfold]:
  "(mapping_empty (of_phantom MAPPING_IMPL(event_data list)) :: asums) = no_sums"
  "(mapping_empty (of_phantom MAPPING_IMPL(event_data list)) :: (event_data tuple, integer) mapping) = no_ints"
  by (simp_all add: no_sums_def no_ints_def)

subsubsection \<open>MIN and MAX of integers\<close>

text \<open>One pass over the table keeps per group the extreme seen so far.\<close>

definition mm_step :: "(integer \<Rightarrow> integer \<Rightarrow> integer) \<Rightarrow> (event_data tuple \<Rightarrow> integer) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> event_data tuple \<Rightarrow>
    (event_data tuple, integer) mapping \<Rightarrow> (event_data tuple, integer) mapping" where
  "mm_step op ev k pos t m = (case gkey k pos t of None \<Rightarrow> m
     | Some g \<Rightarrow> mupdw g (\<lambda>u. case u of None \<Rightarrow> ev t | Some u \<Rightarrow> op u (ev t)) m)"

lemma lookup_fold_mm_step: "Mapping.lookup (fold (mm_step op ev k pos) xs m) g =
    foldl (\<lambda>u t. Some (case u of None \<Rightarrow> ev t | Some u \<Rightarrow> op u (ev t))) (Mapping.lookup m g)
      (filter (\<lambda>t. gkey k pos t = Some g) xs)"
  by (induct xs arbitrary: m) (auto simp: mm_step_def mupdw_def lookup_update' split: option.split)

lemma foldl_mm_Some: "foldl (\<lambda>u t. Some (case u of None \<Rightarrow> ev t | Some u \<Rightarrow> op u (ev t))) (Some u) ts =
    Some (foldl op u (map ev ts))"
  by (induct ts arbitrary: u) simp_all

lemma foldl_max_Max: "foldl max u xs = Max (Set.insert u (set xs))" for u :: "'a :: linorder"
proof -
  have "foldl max u xs = fold max xs u"
    by (induct xs arbitrary: u) (simp_all add: max.commute)
  then show ?thesis
    by (simp add: Max.set_eq_fold[symmetric])
qed

lemma foldl_min_Min: "foldl min u xs = Min (Set.insert u (set xs))" for u :: "'a :: linorder"
proof -
  have "foldl min u xs = fold min xs u"
    by (induct xs arbitrary: u) (simp_all add: min.commute)
  then show ?thesis
    by (simp add: Min.set_eq_fold[symmetric])
qed

text \<open>The order on @{typ event_data} is not total, so only integer values are handled.\<close>

lemma eval_agg_op_uagg_values_Max_Min:
  assumes G: "finite G" "G \<noteq> {}" and i: "\<forall>x \<in> G. is_eint (umeval_trm f x)"
  shows "eval_agg_op (Formula.Agg_Max, ty) (uagg_values f G) = EInt (Max (ival ` umeval_trm f ` G))"
    and "eval_agg_op (Formula.Agg_Min, ty) (uagg_values f G) = EInt (Min (ival ` umeval_trm f ` G))"
proof -
  let ?xs = "sorted_list_of_multiset (image_mset ival (gvals f G))"
  have "umeval_trm f ` G \<subseteq> range EInt" using i by (fastforce simp: is_eint_def split: event_data.splits)
  note xs = flatten_values(1)[OF G(1) this]
  have s: "set ?xs = ival ` umeval_trm f ` G" using G(1) by (simp add: gvals_def image_image)
  obtain y ys where y: "?xs = y # ys" using s G(2) by (cases ?xs) auto
  show "eval_agg_op (Formula.Agg_Max, ty) (uagg_values f G) = EInt (Max (ival ` umeval_trm f ` G))"
    "eval_agg_op (Formula.Agg_Min, ty) (uagg_values f G) = EInt (Min (ival ` umeval_trm f ` G))"
    using s[symmetric] valid_uagg_values(2)[OF G(1), of f]
    by (simp_all add: xs y foldl_min_max_hom foldl_max_Max foldl_min_Min)
qed

fun uagg_mm :: "(integer \<Rightarrow> integer \<Rightarrow> integer) \<Rightarrow> eaggp \<Rightarrow> event_data list list \<Rightarrow> utable" where
  "uagg_mm op (g0, \<omega>, f, k, pos) xs =
     (let m = fold (mm_step op (\<lambda>t. ival (umeval_trm f t)) k pos) xs Mapping.empty in
      if g0 \<and> Mapping.is_empty m then {[eval_agg_op \<omega> {}]} else ugmr_q None pos EInt m)"

lemma uagg_mm:
  fixes F :: "integer set \<Rightarrow> integer"
  assumes fX: "finite X" and i: "\<forall>x \<in> X. is_eint (umeval_trm f x)"
    and ev: "\<And>G. finite G \<Longrightarrow> G \<noteq> {} \<Longrightarrow> \<forall>x \<in> G. is_eint (umeval_trm f x) \<Longrightarrow>
      eval_agg_op \<omega> (uagg_values f G) = EInt (F (ival ` umeval_trm f ` G))"
    and op: "\<And>u xs. foldl op u xs = F (Set.insert u (set xs))"
  shows "uagg (g0, \<omega>, f, k, pos) X = uagg_mm op (g0, \<omega>, f, k, pos) (csl X)"
proof -
  let ?ev = "\<lambda>t. ival (umeval_trm f t)" and ?G = "grp k pos X"
  let ?m = "fold (mm_step op ?ev k pos) (csl X) Mapping.empty"
  have l: "Mapping.lookup ?m g = (if ?G g = {} then None else Some (F (ival ` umeval_trm f ` ?G g)))" for g
  proof -
    have s: "set (filter (\<lambda>t. gkey k pos t = Some g) (csl X)) = ?G g" by (auto simp: set_csl_ed[OF fX])
    show ?thesis
    proof (cases "filter (\<lambda>t. gkey k pos t = Some g) (csl X)")
      case Nil
      then show ?thesis unfolding s[symmetric] by (simp add: lookup_fold_mm_step)
    next
      case (Cons t ts)
      have "Set.insert (?ev t) (set (map ?ev ts)) = ival ` umeval_trm f ` ?G g"
        unfolding s[symmetric] Cons by (simp add: image_image)
      moreover have "?G g \<noteq> {}" unfolding s[symmetric] Cons by simp
      ultimately show ?thesis
        by (simp add: lookup_fold_mm_step Cons foldl_mm_Some[where op = op and ev = ?ev] op del: Collect_empty_eq)
    qed
  qed
  have e: "Mapping.is_empty ?m \<longleftrightarrow> (\<forall>g. ?G g = {})"
    unfolding Mapping.is_empty_def
    by (auto simp: Mapping.keys_dom_lookup l dom_def simp del: Collect_empty_eq split: if_splits)
  have v: "eval_agg_op \<omega> (uagg_values f (?G g)) = EInt (F (ival ` umeval_trm f ` ?G g))" if "?G g \<noteq> {}" for g
    using that fX i by (intro ev) auto
  have "(\<exists>g. y = mkr pos g (eval_agg_op \<omega> (uagg_values f (?G g))) \<and> ?G g \<noteq> {}) \<longleftrightarrow>
      (\<exists>g s. y = mkr pos g (EInt s) \<and> Mapping.lookup ?m g = Some s)" for y
    by (rule ex_cong1, rename_tac g, case_tac "?G g = {}") (simp_all add: l v del: Collect_empty_eq)
  then show ?thesis unfolding uagg_eq uagg_mm.simps Let_def e ugmr_eq by (simp del: Collect_empty_eq)
qed

setup \<open>Monomorphize.monomorphize_cmd
  [("upd_w", "edl_upd_w_int", [edl, "integer"]), ("mupdw", "edl_mupdw_int", [edl, "integer"])]
  ["etuple_dict_simps"]\<close>

lemma uagg_code[code]: "uagg p X = (case p of (g0, (a, ty), f, k, pos) \<Rightarrow>
     let mm = (\<lambda>op. let xs = csl X in if finite X \<and> list_all (\<lambda>t. is_eint (umeval_trm f t)) xs
       then uagg_mm op p xs else uagg_sum p X)
     in case a of Formula.Agg_Max \<Rightarrow> mm max | Formula.Agg_Min \<Rightarrow> mm min | _ \<Rightarrow> uagg_sum p X)"
proof -
  obtain g0 a ty f k pos where p: "p = (g0, (a, ty), f, k, pos)" by (metis surj_pair)
  have "uagg_mm max (g0, (Formula.Agg_Max, ty), f, k, pos) (csl X) = uagg (g0, (Formula.Agg_Max, ty), f, k, pos) X"
    "uagg_mm min (g0, (Formula.Agg_Min, ty), f, k, pos) (csl X) = uagg (g0, (Formula.Agg_Min, ty), f, k, pos) X"
    if "finite X" "list_all (\<lambda>t. is_eint (umeval_trm f t)) (csl X)"
    using that set_csl_ed[OF that(1)]
    by (intro uagg_mm[symmetric, where F = Max] uagg_mm[symmetric, where F = Min]
        eval_agg_op_uagg_values_Max_Min foldl_max_Max foldl_min_Min; simp add: list_all_iff)+
  then show ?thesis by (auto simp: p Let_def uagg_sum_def split: Formula.agg_type.split)
qed

(*<*)
end
(*>*)
