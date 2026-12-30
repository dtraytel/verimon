(*<*)
theory Agg_Summary
  imports Table_Changes "Monitor_Impl.Optimized_Agg_Valid"
begin
(*>*)

section \<open>Summaries of groups\<close>

text \<open>An aggregation keeps for each group a summary of its tuples from which the group's value is
  read: their number, for a sum or an average also the sum, and for a minimum, a maximum or a median
  the sorted list of the values.  A sum of floats depends on the order of the additions; so a group of
  floats keeps its values and how often each of them occurs, and is evaluated anew when it changes.
  A summary is a function of the group, so that it does not depend on the order in which tuples
  entered and left.\<close>

datatype asum = SCnt nat | SSum nat integer | SRank list_aux | SVals nat "(event_data, nat) mapping"

subsection \<open>Values that a summary represents\<close>

text \<open>Well-typed values all have a summary.\<close>

fun ival :: "event_data \<Rightarrow> integer" where
  "ival (EInt i) = i" | "ival _ = 0"

fun sval :: "event_data \<Rightarrow> string8" where
  "sval (EString s) = s" | "sval _ = empty_string"

fun agood :: "ty Formula.agg_op \<Rightarrow> event_data \<Rightarrow> bool" where
  "agood (Formula.Agg_Cnt, ty) v = True"
| "agood (Formula.Agg_Sum, ty) v = (ty = TFloat \<or> (case v of EInt _ \<Rightarrow> True | _ \<Rightarrow> False))"
| "agood (Formula.Agg_Avg, ty) v = (ty = TFloat \<or> (case v of EInt _ \<Rightarrow> True | _ \<Rightarrow> False))"
| "agood (_, ty) v = (ty = TFloat \<or> (case v of
     EInt _ \<Rightarrow> ty \<noteq> TString | EString _ \<Rightarrow> ty = TString | _ \<Rightarrow> False))"

subsection \<open>Steps\<close>

fun rank_ins :: "event_data \<Rightarrow> list_aux \<Rightarrow> list_aux" where
  "rank_ins v (LInt l) = LInt (insert_treelist (ival v) l)"
| "rank_ins v (LString l) = LString (insert_treelist (sval v) l)"

fun rank_del :: "event_data \<Rightarrow> list_aux \<Rightarrow> list_aux" where
  "rank_del v (LInt l) = LInt (remove_treelist (ival v) l)"
| "rank_del v (LString l) = LString (remove_treelist (sval v) l)"

definition snil :: "ty Formula.agg_op \<Rightarrow> asum" where
  "snil \<omega> = (if fst \<omega> \<noteq> Formula.Agg_Cnt \<and> snd \<omega> = TFloat then SVals 0 Mapping.empty
     else case fst \<omega> of
       Formula.Agg_Cnt \<Rightarrow> SCnt 0
     | Formula.Agg_Sum \<Rightarrow> SSum 0 0 | Formula.Agg_Avg \<Rightarrow> SSum 0 0
     | _ \<Rightarrow> SRank (if snd \<omega> = TString then LString empty_treelist else LInt empty_treelist))"

definition vins :: "event_data \<Rightarrow> (event_data, nat) mapping \<Rightarrow> (event_data, nat) mapping" where
  "vins v m = Mapping.update v (case Mapping.lookup m v of None \<Rightarrow> 1 | Some c \<Rightarrow> Suc c) m"

definition vdel :: "event_data \<Rightarrow> (event_data, nat) mapping \<Rightarrow> (event_data, nat) mapping" where
  "vdel v m = (case Mapping.lookup m v of None \<Rightarrow> m
     | Some c \<Rightarrow> if c \<le> 1 then Mapping.delete v m else Mapping.update v (c - 1) m)"

fun sins :: "event_data \<Rightarrow> asum \<Rightarrow> asum" where
  "sins v (SCnt n) = SCnt (Suc n)"
| "sins v (SSum n i) = SSum (Suc n) (i + ival v)"
| "sins v (SRank l) = SRank (rank_ins v l)"
| "sins v (SVals n m) = SVals (Suc n) (vins v m)"

fun sdel :: "event_data \<Rightarrow> asum \<Rightarrow> asum" where
  "sdel v (SCnt n) = SCnt (n - 1)"
| "sdel v (SSum n i) = SSum (n - 1) (i - ival v)"
| "sdel v (SRank l) = SRank (rank_del v l)"
| "sdel v (SVals n m) = SVals (n - 1) (vdel v m)"

fun ssize :: "asum \<Rightarrow> nat" where
  "ssize (SCnt n) = n"
| "ssize (SSum n i) = n"
| "ssize (SRank l) = get_length l"
| "ssize (SVals n m) = n"

definition med :: "list_aux \<Rightarrow> event_data" where
  "med l = (let u = get_length l; u' = u div 2 in EFloat (if even u
     then (double_of_event_data_agg (get_edata_list l (u' - 1)) +
         double_of_event_data_agg (get_edata_list l u')) / double_of_int 2
     else double_of_event_data_agg (get_edata_list l u')))"

definition vpairs :: "(event_data, nat) mapping \<Rightarrow> (event_data \<times> enat) set" where
  "vpairs m = (\<lambda>v. (v, enat (the (Mapping.lookup m v)))) ` Mapping.keys m"

definition vlist :: "(event_data, nat) mapping \<Rightarrow> event_data list" where
  "vlist m = flatten_multiset (vpairs m)"

definition eval_vals :: "Formula.agg_type \<Rightarrow> event_data list \<Rightarrow> event_data" where
  "eval_vals a vs = (case vs of [] \<Rightarrow> Formula.aggreg_default_value a TFloat
     | v # us \<Rightarrow> (case a of Formula.Agg_Cnt \<Rightarrow> EInt (integer_of_int (length vs))
       | Formula.Agg_Min \<Rightarrow> foldl min v us
       | Formula.Agg_Max \<Rightarrow> foldl max v us
       | Formula.Agg_Sum \<Rightarrow> foldl (+) v us
       | Formula.Agg_Avg \<Rightarrow> EFloat (double_of_event_data_agg (foldl (+) v us) / double_of_int (length vs))
       | Formula.Agg_Med \<Rightarrow> EFloat (let u = length vs; u' = u div 2 in
           if even u then (double_of_event_data_agg (vs ! (u' - 1)) + double_of_event_data_agg (vs ! u')) / double_of_int 2
           else double_of_event_data_agg (vs ! u'))))"

lemma eval_agg_op_vals: "finite_multiset M \<Longrightarrow> eval_agg_op (a, TFloat) M = eval_vals a (flatten_multiset M)"
  by (cases a) (simp_all add: eval_vals_def Let_def split: list.split)

fun aval :: "Formula.agg_type \<Rightarrow> asum \<Rightarrow> event_data" where
  "aval a (SCnt n) = EInt (integer_of_int n)"
| "aval a (SSum n i) = (if a = Formula.Agg_Avg
     then EFloat (double_of_event_data_agg (EInt i) / double_of_int n) else EInt i)"
| "aval a (SRank l) = (case a of Formula.Agg_Min \<Rightarrow> get_edata_list l 0
     | Formula.Agg_Max \<Rightarrow> get_edata_list l (get_length l - 1) | _ \<Rightarrow> med l)"
| "aval a (SVals n m) = eval_vals a (vlist m)"

subsection \<open>The summary of a group\<close>

definition tlm :: "'a :: linorder multiset \<Rightarrow> 'a treelist" where
  "tlm M = Abs_treelist (sorted_list_of_multiset M)"

lemma sorted_list_of_multiset_eqI: "sorted xs \<Longrightarrow> mset xs = M \<Longrightarrow> sorted_list_of_multiset M = xs"
  by (metis mset_sorted_list_of_multiset properties_for_sort sorted_list_of_multiset_mset sorted_sort_id)

lemma slm_Nil[simp]: "sorted_list_of_multiset M = [] \<longleftrightarrow> M = {#}"
  by (metis mset_sorted_list_of_multiset mset_zero_iff_right sorted_list_of_multiset_empty)

lemma tlm_empty[simp]: "tlm {#} = empty_treelist"
  by (simp add: tlm_def empty_treelist_def)

lemma insert_tlm[simp]: "insert_treelist x (tlm M) = tlm (add_mset x M)"
  by (simp add: tlm_def insert_treelist.abs_eq insort_eq2)

lemma remove_tlm[simp]: "remove_treelist x (tlm M) = tlm (M - {#x#})"
proof -
  have "sorted_list_of_multiset (M - {#x#}) = del_list x (sorted_list_of_multiset M)"
    by (rule sorted_list_of_multiset_eqI) (simp_all add: mset_del_list sorted_wrt_sorted_delete)
  then show ?thesis by (simp add: tlm_def remove_treelist.abs_eq)
qed

lemma length_tlm[simp]: "length_treelist (tlm M) = size M"
  by (simp add: tlm_def length_treelist.abs_eq) (metis mset_sorted_list_of_multiset size_mset)

lemma get_tlm: "get_treelist (tlm M) n = sorted_list_of_multiset M ! n"
  by (simp add: tlm_def get_treelist.abs_eq sorted_sort_id)

definition vcount :: "event_data multiset \<Rightarrow> (event_data, nat) mapping" where
  "vcount M = Mapping.Mapping (\<lambda>v. if v \<in># M then Some (count M v) else None)"

lemma lookup_vcount: "Mapping.lookup (vcount M) v = (if v \<in># M then Some (count M v) else None)"
  by (simp add: vcount_def Mapping.lookup.abs_eq)

lemma vcount_empty[simp]: "vcount {#} = Mapping.empty"
  by (rule mapping_eqI) (simp add: lookup_vcount)

lemma vins_vcount[simp]: "vins v (vcount M) = vcount (add_mset v M)"
  by (rule mapping_eqI) (auto simp: vins_def lookup_vcount lookup_update' not_in_iff)

lemma vdel_vcount[simp]: "vdel v (vcount (add_mset v M)) = vcount M"
  by (rule mapping_eqI) (auto simp: vdel_def lookup_vcount lookup_update' Mapping_lookup_delete not_in_iff)

definition smry :: "ty Formula.agg_op \<Rightarrow> event_data multiset \<Rightarrow> asum" where
  "smry \<omega> M = (if fst \<omega> \<noteq> Formula.Agg_Cnt \<and> snd \<omega> = TFloat then SVals (size M) (vcount M)
     else case fst \<omega> of Formula.Agg_Cnt \<Rightarrow> SCnt (size M)
     | Formula.Agg_Sum \<Rightarrow> SSum (size M) (sum_mset (image_mset ival M))
     | Formula.Agg_Avg \<Rightarrow> SSum (size M) (sum_mset (image_mset ival M))
     | _ \<Rightarrow> SRank (if snd \<omega> = TString then LString (tlm (image_mset sval M))
         else LInt (tlm (image_mset ival M))))"

lemma smry_empty: "smry \<omega> {#} = snil \<omega>"
  by (simp add: smry_def snil_def split: Formula.agg_type.split)

lemma smry_add: "sins v (smry \<omega> M) = smry \<omega> (add_mset v M)"
  by (simp add: smry_def add.commute split: Formula.agg_type.split)

lemma smry_del: "sdel v (smry \<omega> (add_mset v M)) = smry \<omega> M"
  by (simp add: smry_def split: Formula.agg_type.split)

lemma ssize_smry[simp]: "ssize (smry \<omega> M) = size M"
  by (simp add: smry_def get_length_def split: Formula.agg_type.split)

subsection \<open>The value of a group\<close>

definition gvals :: "Formula.trm \<Rightarrow> utable \<Rightarrow> event_data multiset" where
  "gvals f G = image_mset (umeval_trm f) (mset_set G)"

lemma mset_flatten:
  assumes "finite M"
  shows "mset (flatten_multiset M) = (\<Sum>(x, c) \<in> M. replicate_mset (the_enat c) x)"
proof -
  obtain c :: "(event_data \<times> enat) comparator" where c: "ID ccompare = Some c"
    by (auto simp: ID_def ccompare_prod_def ccompare_event_data_def ccompare_enat_def)
  note l = linorder.set_sorted_list_of_set[OF ID_ccompare[OF c]] linorder.distinct_sorted_list_of_set[OF ID_ccompare[OF c]]
  have *: "mset (concat (map (\<lambda>(x, c). replicate (the_enat c) x) xs)) = (\<Sum>(x, c)\<leftarrow>xs. replicate_mset (the_enat c) x)" for xs
    by (induct xs) auto
  show ?thesis
    using assms unfolding flatten_multiset_def csorted_list_of_set_def c option.case if_P[OF assms] *
    by (simp add: sum_list_distinct_conv_sum_set l)
qed

lemma mset_flatten_values:
  assumes "finite G"
  shows "mset (flatten_multiset (uagg_values f G)) = gvals f G"
proof (rule multiset_eqI)
  fix v
  let ?c = "\<lambda>v. card {x \<in> G. umeval_trm f x = v}"
  have "mset (flatten_multiset (uagg_values f G)) = (\<Sum>(x, c) \<in> uagg_values f G. replicate_mset (the_enat c) x)"
    using assms by (intro mset_flatten) (simp add: uagg_values)
  also have "\<dots> = (\<Sum>v \<in> umeval_trm f ` G. replicate_mset (?c v) v)"
    unfolding uagg_values using assms
    by (subst sum.reindex) (auto simp: inj_on_def ecard_def Set.filter_eq intro!: sum.cong)
  finally have "count (mset (flatten_multiset (uagg_values f G))) v = (\<Sum>u \<in> umeval_trm f ` G. if u = v then ?c u else 0)"
    by (simp add: count_sum) (rule sum.cong, simp_all)
  also have "\<dots> = (if v \<in> umeval_trm f ` G then ?c v else 0)" using assms by simp
  also have "\<dots> = count (gvals f G) v"
    using assms by (auto simp: gvals_def count_image_mset' card_eq_0_iff intro!: arg_cong[of _ _ card])
  finally show "count (mset (flatten_multiset (uagg_values f G))) v = count (gvals f G) v" .
qed

lemma valid_uagg_values: "finite G \<Longrightarrow> valid_finite_mset (uagg_values f G)" "finite G \<Longrightarrow> finite_multiset (uagg_values f G)"
  by (auto simp: uagg_values valid_finite_mset_def finite_multiset_def ecard_def card_eq_0_iff zero_enat_def)

lemma sorted_flatten:
  assumes "valid_finite_mset M" "\<And>v m. (v, m) \<in> M \<Longrightarrow> v \<in> range C"
    and c: "ID ccompare = Some (c :: event_data comparator)"
    and u: "\<And>x. u (C x) = Some (x :: 'a :: linorder)"
    and cmp: "\<And>x y. c (C x) (C y) = comp_of_ords (\<le>) (<) x y"
  shows "sorted (map (the \<circ> u) (flatten_multiset M))"
proof -
  have "unpack (sort_treelist (Abs_treelist (sorted_list_of_multiset (mset_conv u M)))) = map (\<lambda>a. the (u a)) (flatten_multiset M)"
  proof (rule sort_flatten_mset_eq[OF c _ assms(1)])
    show "\<forall>t1 m1 t2 m2. (t1, m1) \<in> M \<and> (t2, m2) \<in> M \<longrightarrow> c t1 t2 = comp_of_ords (\<le>) (<) (the (u t1)) (the (u t2))"
    proof (intro allI impI)
      fix t1 m1 t2 m2
      assume "(t1, m1) \<in> M \<and> (t2, m2) \<in> M"
      then obtain x y where "t1 = C x" "t2 = C y" using assms(2) by blast
      then show "c t1 t2 = comp_of_ords (\<le>) (<) (the (u t1)) (the (u t2))" by (simp add: u cmp)
    qed
  qed (use assms(2) u in \<open>fastforce simp: valid_list_aux'_def mset_treelist.abs_eq\<close>)+
  then show ?thesis unfolding comp_def by (metis unpack.rep_eq sort_treelist.rep_eq id_apply sorted_sort)
qed

lemma flatten_values:
  assumes G: "finite G"
  shows "umeval_trm f ` G \<subseteq> range EInt \<Longrightarrow>
      flatten_multiset (uagg_values f G) = map EInt (sorted_list_of_multiset (image_mset ival (gvals f G)))"
    and "umeval_trm f ` G \<subseteq> range EString \<Longrightarrow>
      flatten_multiset (uagg_values f G) = map EString (sorted_list_of_multiset (image_mset sval (gvals f G)))"
proof -
  let ?xs = "flatten_multiset (uagg_values f G)"
  obtain c where c: "ID ccompare = Some (c :: event_data comparator)"
    by (simp add: ID_def ccompare_event_data_def)
  have s: "set ?xs = umeval_trm f ` G"
    using mset_flatten_values[OF G, of f] G by (metis gvals_def set_image_mset set_mset_mset finite_set_mset_mset_set)
  have *: "?xs = map C (sorted_list_of_multiset (image_mset w (gvals f G)))"
    if sub: "umeval_trm f ` G \<subseteq> range C" and w: "\<And>x. w (C x) = x" "\<And>x. u (C x) = Some (x :: 'a :: linorder)"
      and cmp: "\<And>x y. c (C x) (C y) = comp_of_ords (\<le>) (<) x y" for C w and u :: "event_data \<Rightarrow> 'a :: linorder option"
  proof -
    have eq: "map (the \<circ> u) ?xs = map w ?xs" using sub w unfolding s[symmetric] by (auto intro!: map_cong)
    have "sorted (map w ?xs)" unfolding eq[symmetric]
      by (rule sorted_flatten[OF valid_uagg_values(1)[OF G] _ c w(2) cmp]) (use sub in \<open>auto simp: uagg_values\<close>)
    then have "sorted_list_of_multiset (image_mset w (gvals f G)) = map w ?xs"
      by (rule sorted_list_of_multiset_eqI) (simp add: mset_flatten_values[OF G])
    moreover have "map C (map w ?xs) = ?xs" using sub w unfolding s[symmetric] by (auto intro!: map_idI)
    ultimately show ?thesis by simp
  qed
  show "umeval_trm f ` G \<subseteq> range EInt \<Longrightarrow> ?xs = map EInt (sorted_list_of_multiset (image_mset ival (gvals f G)))"
    by (rule *[of EInt ival unpack_int]) (simp_all add: unpack_int_def int_cmp_eq[OF c])
  show "umeval_trm f ` G \<subseteq> range EString \<Longrightarrow> ?xs = map EString (sorted_list_of_multiset (image_mset sval (gvals f G)))"
    by (rule *[of EString sval unpack_string]) (simp_all add: unpack_string_def str_cmp_eq[OF c])
qed

lemma foldl_EInt: "foldl (+) (EInt i) (map EInt xs) = EInt (i + sum_list xs)"
  by (induct xs arbitrary: i) (simp_all add: add.assoc)

lemma foldl_min_max_hom:
  assumes "\<And>x y. C x \<le> C y \<longleftrightarrow> x \<le> (y :: 'a :: linorder)"
  shows "foldl min (C x) (map C xs) = C (foldl min x xs)" "foldl max (C x) (map C xs) = C (foldl max x xs)"
proof -
  have m: "min (C x) (C y) = C (min x y)" "max (C x) (C y) = C (max x y)" for x y
    by (simp_all add: min_def max_def assms)
  show "foldl min (C x) (map C xs) = C (foldl min x xs)" "foldl max (C x) (map C xs) = C (foldl max x xs)"
    by (induct xs arbitrary: x) (simp_all add: m)
qed

lemma foldl_min_sorted: "sorted (x # xs) \<Longrightarrow> foldl min x xs = (x :: 'a :: linorder)"
  by (induct xs arbitrary: x) (auto simp: min_def)

lemma foldl_max_sorted: "sorted (x # xs) \<Longrightarrow> foldl max x xs = last (x # (xs :: 'a :: linorder list))"
  by (induct xs arbitrary: x) (auto simp: max_def)

lemma eval_rank:
  assumes xs: "flatten_multiset M = map C xs" "finite_multiset M" "xs \<noteq> []" "sorted xs"
    and l: "get_length l = length xs" "\<And>n. get_edata_list l n = C ((xs :: 'a :: linorder list) ! n)"
    and C: "\<And>x y. C x \<le> C y \<longleftrightarrow> x \<le> y"
    and a: "a \<in> {Formula.Agg_Min, Formula.Agg_Max, Formula.Agg_Med}"
  shows "eval_agg_op (a, ty) M = aval a (SRank l)"
proof -
  obtain y ys where y: "xs = y # ys" using xs(3) by (cases xs) auto
  have n: "length xs div 2 < length xs" "length xs div 2 - 1 < length xs" using xs(3) by (auto simp: less_imp_diff_less)
  let ?F = "flatten_multiset M"
  have ne: "?F \<noteq> []" using xs(1,3) by simp
  have "eval_agg_op (Formula.Agg_Med, ty) M = EFloat (let u = length ?F; u' = u div 2 in if even u
      then (double_of_event_data_agg (?F ! (u' - 1)) + double_of_event_data_agg (?F ! u')) / double_of_int 2
      else double_of_event_data_agg (?F ! u'))"
    using ne xs(2) by (cases ?F) (simp_all add: Let_def)
  then have m: "eval_agg_op (Formula.Agg_Med, ty) M = med l"
    by (simp only: med_def l Let_def xs(1) length_map nth_map[OF n(1)] nth_map[OF n(2)])
  show ?thesis
    using a xs(1,2) xs(4)[unfolded y] m foldl_min_sorted[of y ys] foldl_max_sorted[of y ys]
    by (auto simp: y l foldl_min_max_hom[OF C] last_conv_nth simp del: last.simps)
qed

theorem eval_agg_op_smry:
  assumes G: "finite G" "G \<noteq> {}" and good: "\<And>x. x \<in> G \<Longrightarrow> agood \<omega> (umeval_trm f x)"
  shows "eval_agg_op \<omega> (uagg_values f G) = aval (fst \<omega>) (smry \<omega> (gvals f G))"
proof -
  let ?M = "uagg_values f G" and ?V = "gvals f G"
  obtain a ty where w: "\<omega> = (a, ty)" by fastforce
  note fin = valid_uagg_values(2)[OF G(1), of f]
  have sz: "size ?V = length (flatten_multiset ?M)"
    using mset_flatten_values[OF G(1), of f] by (metis size_mset)
  have ne: "?V \<noteq> {#}" using G by (simp add: gvals_def mset_set_empty_iff)
  consider (f) "ty = TFloat" "a \<noteq> Formula.Agg_Cnt" | (c) "a = Formula.Agg_Cnt"
    | (s) "ty \<noteq> TFloat" "a = Formula.Agg_Sum \<or> a = Formula.Agg_Avg"
    | (r) "ty \<noteq> TFloat" "a \<in> {Formula.Agg_Min, Formula.Agg_Max, Formula.Agg_Med}" by (cases a) auto
  then show ?thesis
  proof cases
    case f
    have "count ?V v = card (Set.filter (\<lambda>x. umeval_trm f x = v) G)" for v
      using G(1) by (auto simp: gvals_def count_image_mset' Set.filter_eq intro!: arg_cong[of _ _ card])
    then have "vpairs (vcount ?V) = ?M"
      using G(1) by (auto simp: vpairs_def uagg_values gvals_def lookup_vcount Mapping.keys_dom_lookup dom_def
        ecard_def image_iff split: if_splits)
    then show ?thesis using f by (simp add: w smry_def vlist_def eval_agg_op_vals[OF fin])
  next
    case c
    show ?thesis using ne sz fin by (cases "flatten_multiset ?M") (auto simp: w c smry_def)
  next
    case s
    let ?is = "sorted_list_of_multiset (image_mset ival ?V)"
    have "umeval_trm f ` G \<subseteq> range EInt" using good s by (fastforce simp: w split: event_data.splits)
    note xs = flatten_values(1)[OF G(1) this]
    obtain i "is" where i: "?is = i # is" using ne xs sz by (cases ?is) auto
    have "sum_list ?is = sum_mset (image_mset ival ?V)" by (metis mset_sorted_list_of_multiset sum_mset_sum_list)
    then show ?thesis using s fin by (auto simp: w smry_def xs i foldl_EInt sz simp del: of_nat_Suc)
  next
    case r
    show ?thesis
    proof (cases "ty = TString")
      case True
      then have "umeval_trm f ` G \<subseteq> range EString" using good r by (fastforce simp: w split: event_data.splits)
      note xs = flatten_values(2)[OF G(1) this]
      show ?thesis unfolding w
        by (subst eval_rank[OF xs fin, where l = "LString (tlm (image_mset sval ?V))"])
          (use r True ne sz xs in \<open>auto simp: smry_def get_length_def get_tlm slm_Nil\<close>)
    next
      case False
      then have "umeval_trm f ` G \<subseteq> range EInt" using good r by (fastforce simp: w split: event_data.splits)
      note xs = flatten_values(1)[OF G(1) this]
      show ?thesis unfolding w
        by (subst eval_rank[OF xs fin, where l = "LInt (tlm (image_mset ival ?V))"])
          (use r False ne sz xs in \<open>auto simp: smry_def get_length_def get_tlm slm_Nil\<close>)
    qed
  qed
qed

subsection \<open>Groups and the result table\<close>

abbreviation grp :: "nat \<Rightarrow> nat \<Rightarrow> utable \<Rightarrow> event_data tuple \<Rightarrow> utable" where
  "grp k pos T g \<equiv> {x \<in> T. gkey k pos x = Some g}"

lemma uagg_eq: "uagg (g0, \<omega>, f, k, pos) T = (if g0 \<and> (\<forall>g. grp k pos T g = {}) then {[eval_agg_op \<omega> {}]}
    else {mkr pos g (eval_agg_op \<omega> (uagg_values f (grp k pos T g))) | g. grp k pos T g \<noteq> {}})"
proof -
  have l: "Mapping.lookup (cluster (gkey k pos) T) g = (if grp k pos T g = {} then None else Some (grp k pos T g))" for g
    by (auto simp: lookup_cluster image_iff eq_commute)
  have k: "Mapping.keys (cluster (gkey k pos) T) = {g. grp k pos T g \<noteq> {}}"
    by (auto simp: Mapping.keys_dom_lookup l dom_def)
  show ?thesis unfolding uagg.simps Let_def l Mapping.is_empty_def k
    by (auto simp del: Collect_empty_eq)
qed

lemma finite_uagg: "finite T \<Longrightarrow> finite (uagg p T)"
proof -
  assume T: "finite T"
  obtain g0 \<omega> f k pos where p: "p = (g0, \<omega>, f, k, pos)" by (cases p)
  have "{g. grp k pos T g \<noteq> {}} \<subseteq> drop k ` T" by (auto simp: gkey_def split: if_splits)
  then have "finite {g. grp k pos T g \<noteq> {}}" using T by (meson finite_imageI finite_subset)
  then show ?thesis unfolding p uagg_eq by (simp add: setcompr_eq_image)
qed

lemma uagg_empty: "\<not> fst p \<Longrightarrow> uagg p {} = {}"
  by (cases p) (simp only: uagg_eq fst_conv, simp)

subsection \<open>The state of an aggregation\<close>

text \<open>The state has the number of tuples whose value no summary represents and the summaries of
  the other tuples.  As long as there are no such tuples, the table @{text ares} that is read off the summaries
  is the aggregation's result.  An infinite table counts as one that has such tuples.\<close>

type_synonym asums = "(event_data tuple, asum) mapping"

text \<open>Testing a mapping for emptiness does not compare its values, which may be mappings themselves.\<close>

lemma is_empty_Mapping_code[code]:
  fixes t :: "('a :: ccompare, 'b) mapping_rbt"
  shows "Mapping.is_empty (RBT_Mapping t) = (case ID CCOMPARE('a) of
      None \<Rightarrow> Code.abort (STR ''is_empty RBT_Mapping: ccompare = None'') (\<lambda>_. Mapping.is_empty (RBT_Mapping t))
    | Some _ \<Rightarrow> RBT_Mapping2.is_empty t)"
    "Mapping.is_empty (Assoc_List_Mapping al) = (case DAList.impl_of al of [] \<Rightarrow> True | _ # _ \<Rightarrow> False)"
proof -
  have "al = DAList.empty \<longleftrightarrow> DAList.impl_of al = []"
    by (metis DAList.empty.rep_eq impl_of_inject)
  then show "Mapping.is_empty (Assoc_List_Mapping al) = (case DAList.impl_of al of [] \<Rightarrow> True | _ # _ \<Rightarrow> False)"
    unfolding is_empty_Mapping(2) by (simp split: list.split)
qed (rule is_empty_Mapping(1))

fun agrp :: "eaggp \<Rightarrow> utable \<Rightarrow> event_data tuple \<Rightarrow> utable" where
  "agrp (g0, \<omega>, f, k, pos) T g = {x \<in> T. gkey k pos x = Some g \<and> agood \<omega> (umeval_trm f x)}"

fun abad :: "eaggp \<Rightarrow> utable \<Rightarrow> utable" where
  "abad (g0, \<omega>, f, k, pos) T = {x \<in> T. gkey k pos x \<noteq> None \<and> \<not> agood \<omega> (umeval_trm f x)}"

fun asmry :: "eaggp \<Rightarrow> utable \<Rightarrow> asum" where
  "asmry (g0, \<omega>, f, k, pos) G = smry \<omega> (gvals f G)"

definition astate :: "eaggp \<Rightarrow> utable \<Rightarrow> nat \<times> asums" where
  "astate p T = (if finite T then (card (abad p T), Mapping.Mapping (\<lambda>g. let G = agrp p T g in
     if G = {} then None else Some (asmry p G))) else (1, Mapping.empty))"

fun rtup :: "eaggp \<Rightarrow> asums \<Rightarrow> event_data tuple \<Rightarrow> event_data tuple option" where
  "rtup (g0, \<omega>, f, k, pos) m g = (case Mapping.lookup m g of
     Some s \<Rightarrow> Some (mkr pos g (aval (fst \<omega>) s))
   | None \<Rightarrow> if g0 \<and> Mapping.is_empty m then Some [eval_agg_op \<omega> {}] else None)"

fun ares :: "eaggp \<Rightarrow> asums \<Rightarrow> utable" where
  "ares (g0, \<omega>, f, k, pos) m = (if g0 \<and> Mapping.is_empty m then {[eval_agg_op \<omega> {}]}
     else (\<lambda>g. case Mapping.lookup m g of None \<Rightarrow> g | Some s \<Rightarrow> mkr pos g (aval (fst \<omega>) s)) ` Mapping.keys m)"

lemma ares_eq: "ares (g0, \<omega>, f, k, pos) m = (if g0 \<and> Mapping.is_empty m then {[eval_agg_op \<omega> {}]}
    else {mkr pos g (aval (fst \<omega>) s) | g s. Mapping.lookup m g = Some s})"
  by (force simp: Mapping.keys_dom_lookup dom_def image_iff split: option.splits)

theorem ares_uagg:
  assumes "fst (astate p T) = 0"
  shows "ares p (snd (astate p T)) = uagg p T"
proof -
  obtain g0 \<omega> f k pos where p: "p = (g0, \<omega>, f, k, pos)" by (cases p)
  have fin: "finite T" and "card (abad p T) = 0" using assms by (auto simp: astate_def split: if_splits)
  moreover have "abad p T \<subseteq> T" by (auto simp: p)
  ultimately have "abad p T = {}" by (metis card_0_eq finite_subset)
  then have good: "gkey k pos x = Some g \<Longrightarrow> x \<in> T \<Longrightarrow> agood \<omega> (umeval_trm f x)" for x g by (auto simp: p)
  then have G: "agrp p T g = grp k pos T g" for g by (auto simp: p)
  have l: "Mapping.lookup (snd (astate p T)) g = (if grp k pos T g = {} then None else Some (smry \<omega> (gvals f (grp k pos T g))))" for g
    using fin by (simp add: astate_def Mapping.lookup.abs_eq G[symmetric]) (simp add: p)
  have e: "Mapping.is_empty (snd (astate p T)) \<longleftrightarrow> (\<forall>g. grp k pos T g = {})"
    unfolding Mapping.is_empty_def by (auto simp: Mapping.keys_dom_lookup l dom_def simp del: Collect_empty_eq split: if_splits)
  have v: "aval (fst \<omega>) (smry \<omega> (gvals f (grp k pos T g))) = eval_agg_op \<omega> (uagg_values f (grp k pos T g))"
    if "grp k pos T g \<noteq> {}" for g
    using fin good that by (intro eval_agg_op_smry[symmetric]) auto
  show ?thesis unfolding p uagg_eq ares_eq e[unfolded p] l[unfolded p] using v by (auto simp del: Collect_empty_eq)
qed

lemma finite_ares: "finite T \<Longrightarrow> finite (ares p (snd (astate p T)))"
proof -
  assume T: "finite T"
  obtain g0 \<omega> f k pos where p: "p = (g0, \<omega>, f, k, pos)" by (cases p)
  have "Mapping.keys (snd (astate p T)) \<subseteq> drop k ` T"
    using T by (auto simp: astate_def Mapping.keys_dom_lookup Mapping.lookup.abs_eq p gkey_def Let_def split: if_splits)
  then have "finite (Mapping.keys (snd (astate p T)))" using T by (meson finite_imageI finite_subset)
  then show ?thesis unfolding p by simp
qed

subsection \<open>Steps of the state\<close>

fun astep :: "eaggp \<Rightarrow> change \<Rightarrow> nat \<times> asums \<Rightarrow> (nat \<times> asums) \<times> change list" where
  "astep (g0, \<omega>, f, k, pos) (x, b) (n, m) = (case gkey k pos x of None \<Rightarrow> ((n, m), [])
   | Some g \<Rightarrow> let v = umeval_trm f x in
       if agood \<omega> v then
         (let s = (case Mapping.lookup m g of None \<Rightarrow> snil \<omega> | Some s \<Rightarrow> s);
              s' = (if b then sins v s else sdel v s);
              m' = (if ssize s' = 0 then Mapping.delete g m else Mapping.update g s' m)
          in ((n, m'), replace (rtup (g0, \<omega>, f, k, pos) m g) (rtup (g0, \<omega>, f, k, pos) m' g)))
       else ((if b then Suc n else n - 1, m), []))"

definition ares_but :: "eaggp \<Rightarrow> asums \<Rightarrow> event_data tuple \<Rightarrow> utable" where
  "ares_but p m g = (case p of (g0, \<omega>, f, k, pos) \<Rightarrow>
     {mkr pos h (aval (fst \<omega>) s) | h s. h \<noteq> g \<and> Mapping.lookup m h = Some s})"

lemma ares_split: "ares p m = ares_but p m g \<union> set_option (rtup p m g)" "rtup p m g = Some y \<Longrightarrow> y \<notin> ares_but p m g"
proof -
  obtain g0 \<omega> f k pos where p: "p = (g0, \<omega>, f, k, pos)" by (cases p)
  have e: "Mapping.is_empty m \<Longrightarrow> Mapping.lookup m h = None" for h
    by (auto simp: Mapping.is_empty_def Mapping.keys_dom_lookup)
  show "ares p m = ares_but p m g \<union> set_option (rtup p m g)"
    unfolding p ares_eq ares_but_def by (cases "Mapping.is_empty m") (auto simp: e split: option.split)
  show "rtup p m g = Some y \<Longrightarrow> y \<notin> ares_but p m g"
    by (cases "Mapping.is_empty m") (auto simp: p ares_but_def e split: option.splits)
qed

lemma replace_rtup:
  assumes "\<And>h. h \<noteq> g \<Longrightarrow> Mapping.lookup m' h = Mapping.lookup m h"
  shows "exact (replace (rtup p m g) (rtup p m' g)) (ares p m)"
    "chgs (replace (rtup p m g) (rtup p m' g)) (ares p m) = ares p m'"
proof -
  have "ares_but p m' g = ares_but p m g" using assms by (auto simp: ares_but_def split: prod.split)
  then show "exact (replace (rtup p m g) (rtup p m' g)) (ares p m)"
    "chgs (replace (rtup p m g) (rtup p m' g)) (ares p m) = ares p m'"
    using replace_exact[of "rtup p m g" "ares_but p m g" "rtup p m' g"] ares_split[of p m g] ares_split[of p m' g] by auto
qed

theorem follows_astep: "follows (astep p) (astate p) (\<lambda>T. ares p (snd (astate p T)))"
proof (rule followsI)
  fix T :: utable and x b
  assume T: "finite T" and b: "(x \<in> T) = (\<not> b)"
  obtain g0 \<omega> f k pos where p: "p = (g0, \<omega>, f, k, pos)" by (cases p)
  let ?T = "chg (x, b) T" and ?v = "umeval_trm f x"
  have fin: "finite ?T" using T by simp
  let ?m = "snd (astate p T)" and ?m' = "snd (astate p ?T)"
  have l: "Mapping.lookup (snd (astate p X)) h = (if agrp p X h = {} then None else Some (smry \<omega> (gvals f (agrp p X h))))"
    if "finite X" for X h
    using that by (simp add: astate_def Mapping.lookup.abs_eq) (simp add: p)
  show "\<exists>ds. astep p (x, b) (astate p T) = (astate p ?T, ds) \<and> exact ds (ares p ?m) \<and> chgs ds (ares p ?m) = ares p ?m'"
  proof (cases "gkey k pos x")
    case None
    then have "agrp p ?T h = agrp p T h" "abad p ?T = abad p T" for h by (auto simp: p)
    then have "astate p ?T = astate p T" using T fin by (simp add: astate_def)
    then show ?thesis using None by (cases "astate p T") (simp add: p)
  next
    case (Some g)
    show ?thesis
    proof (cases "agood \<omega> ?v")
      case False
      have "agrp p ?T h = agrp p T h" for h using False by (auto simp: p)
      then have m: "?m' = ?m" using T fin by (simp add: astate_def)
      have "abad p ?T = chg (x, b) (abad p T)" "finite (abad p T)" "(x \<in> abad p T) = (\<not> b)"
        using False Some T b by (auto simp: p)
      then have "fst (astate p ?T) = (if b then Suc (fst (astate p T)) else fst (astate p T) - 1)"
        using T fin by (simp add: astate_def)
      then have "astate p ?T = (if b then Suc (fst (astate p T)) else fst (astate p T) - 1, ?m)" using m by (simp add: prod_eq_iff)
      then show ?thesis using False Some m by (cases "astate p T") (simp add: p)
    next
      case True
      have G: "agrp p ?T h = (if h = g then chg (x, b) (agrp p T g) else agrp p T h)" for h
        using True Some b by (auto simp: p)
      have fG: "finite (agrp p T g)" "(x \<in> agrp p T g) = (\<not> b)" using T True Some b by (auto simp: p)
      have "abad p ?T = abad p T" using True by (auto simp: p)
      then have n: "fst (astate p ?T) = fst (astate p T)" using T fin by (simp add: astate_def)
      let ?s = "case Mapping.lookup ?m g of None \<Rightarrow> snil \<omega> | Some s \<Rightarrow> s"
      let ?s' = "if b then sins ?v ?s else sdel ?v ?s"
      have s: "?s = smry \<omega> (gvals f (agrp p T g))" by (simp add: l[OF T] gvals_def smry_empty)
      have s': "?s' = smry \<omega> (gvals f (agrp p ?T g))"
      proof (cases b)
        case True
        then show ?thesis using fG unfolding s G by (simp add: gvals_def smry_add)
      next
        case False
        then have "mset_set (agrp p T g) = add_mset x (mset_set (agrp p T g - {x}))"
          using fG by (metis mset_set.remove)
        then show ?thesis using False unfolding s G by (simp add: gvals_def smry_del)
      qed
      have z: "ssize ?s' = 0 \<longleftrightarrow> agrp p ?T g = {}"
        unfolding s' using fG(1) by (simp add: gvals_def card_eq_0_iff G del: chg.simps)
      have m': "?m' = (if ssize ?s' = 0 then Mapping.delete g ?m else Mapping.update g ?s' ?m)"
        unfolding z unfolding s' by (rule mapping_eqI) (auto simp: l[OF T] l[OF fin] G Mapping.lookup_update' Mapping_lookup_delete simp del: chg.simps)
      have o: "h \<noteq> g \<Longrightarrow> Mapping.lookup ?m' h = Mapping.lookup ?m h" for h by (simp add: l[OF T] l[OF fin] G del: chg.simps)
      have "astep p (x, b) (astate p T) = (astate p ?T, replace (rtup p ?m g) (rtup p ?m' g))"
        using True Some n m' by (cases "astate p T"; cases "astate p ?T") (simp add: p Let_def)
      then show ?thesis using replace_rtup[OF o, of g p] by blast
    qed
  qed
qed

declare ares.simps[simp del] astep.simps[simp del]

(*<*)
end
(*>*)
