(*<*)
theory Exec_Compiler_Total
  imports Exec_Preparation_Correctness
begin
(*>*)

section \<open>Totality of the compiler\<close>

text \<open>The compiler covers all safe formulas: their initial states in the kernel compile without
  @{const EFail}.  So the monitor starts on every prepared formula (@{text eminit_verimon_nofail}).\<close>

subsection \<open>Ascending column lists\<close>

lemma ecols_eqI: "sorted_wrt (<) xs \<Longrightarrow> set xs = set k \<Longrightarrow> ecols k = xs"
  unfolding ecols_def by (rule set_cols_eqI[symmetric]) simp_all

lemma sorted_ecols[simp]: "sorted_wrt (<) (ecols k)"
  by (simp add: ecols_def set_cols)

lemma ecols_single[simp]: "ecols [y] = [y]"
  by (rule ecols_eqI) simp_all

lemma ecols_nfv: "{0..<Formula.nfv \<phi>} \<subseteq> fv \<phi> \<Longrightarrow> ecols (Formula.fv_list \<phi>) = [0..<Formula.nfv \<phi>]"
  by (rule ecols_upt) (use fvi_less_nfv[of \<phi>] in auto)

lemma merge_ecols[simp]: "merge_cols (ecols a) (ecols b) = ecols (cols_union a b)"
  by (rule ecols_eqI[symmetric]) (simp_all add: sorted_merge_cols set_merge_cols)

lemma merge_ecols_single: "merge_cols (ecols a) [y] = ecols (y # a)"
  using merge_ecols[of a "[y]"] ecols_cong[of "cols_union a [y]" "y # a"] by simp

lemma eands_ecols[simp]: "eands_cols (ecols a) (map ecols ks) = ecols (a @ concat ks)"
proof (induction ks arbitrary: a)
  case (Cons k ks)
  have "eands_cols (ecols (cols_union a k)) (map ecols ks) = ecols (cols_union a k @ concat ks)"
    by (rule Cons.IH)
  then show ?case
    by (simp, intro ecols_cong) auto
qed simp

lemma eex_ecols[simp]: "eex_cols (ecols k) = ecols (ex_cols k)"
proof (rule ecols_eqI[symmetric])
  let ?c = "if ex_drop0 (ecols k) then tl (ecols k) else ecols k"
  have p: "\<forall>c \<in> set ?c. 0 < c"
    by (rule ex_drop0_pos) simp
  have s: "sorted_wrt (<) ?c"
    using sorted_ecols[of k] by (cases "ecols k") (simp_all del: sorted_ecols)
  have "sorted_wrt (\<lambda>x y. x - Suc 0 < y - Suc 0) ?c"
    by (rule sorted_wrt_mono_rel[OF _ s]) (use p in fastforce)
  then show "sorted_wrt (<) (eex_cols (ecols k))"
    by (simp add: eex_cols_def sorted_wrt_map)
  have "set ?c = set k - {0}"
    using p set_ecols[of k] by (cases "ecols k") (auto simp: ex_drop0_def split: if_splits simp del: set_ecols)
  then show "set (eex_cols (ecols k)) = set (ex_cols k)"
    by (simp only: eex_cols_def set_map) (simp add: set_ex_cols)
qed

lemma ecols_agg:
  assumes "{0..<m} \<subseteq> set k"
  shows "agg_cols m (ecols (shift_cols m k)) = ecols k"
proof (rule ecols_eqI[symmetric])
  show "sorted_wrt (<) (agg_cols m (ecols (shift_cols m k)))"
    using sorted_ecols[of "shift_cols m k"]
    by (auto simp: sorted_wrt_append sorted_wrt_map simp del: sorted_ecols)
  show "set (agg_cols m (ecols (shift_cols m k))) = set k"
    using assms by (auto simp: set_shift_cols image_iff)
qed

lemma ecols_smp_cols: "is_simple_pattern ts 0 \<Longrightarrow> ecols (smp_cols ts) = smp_cols ts"
proof (rule ecols_eqI)
  assume "is_simple_pattern ts 0"
  then obtain ys where "ts = map Formula.Var ys" "sorted_wrt (<) ys"
    using is_simple_pattern_Var by blast
  moreover have "smp_cols (map Formula.Var ys) = ys"
    by (induction ys) simp_all
  ultimately show "sorted_wrt (<) (smp_cols ts)"
    by simp
qed simp

subsection \<open>Columns of aggregations and assignments\<close>

lemma fv_list_agg:
  assumes "y + length tys \<notin> fv \<phi>" "fv_trm f \<subseteq> fv \<phi>"
  shows "Formula.fv_list (Formula.Agg y \<omega> tys f \<phi>) = y # shift_cols (length tys) (Formula.fv_list \<phi>)"
proof -
  have k: "Formula.fvi_list (length tys) \<phi> = shift_cols (length tys) (Formula.fv_list \<phi>)"
    using fvi_list_plus[of 0 "length tys" \<phi>] by simp
  then have s: "set (shift_cols (length tys) (Formula.fv_list \<phi>)) = Formula.fvi (length tys) \<phi>"
    by (metis Formula.set_fvi_list)
  have "Formula.fvi_trm (length tys) f \<subseteq> Formula.fvi (length tys) \<phi>"
    using assms(2) fvi_trm_iff_fv_trm[of _ "length tys" f] Formula.fvi_iff_fv[of _ "length tys" \<phi>] by blast
  then have "cols_union (shift_cols (length tys) (Formula.fv_list \<phi>)) (Formula.fvi_trm_list (length tys) f) =
      shift_cols (length tys) (Formula.fv_list \<phi>)"
    by (intro cols_union_subset) (simp add: s)
  moreover have "cols_union [y] xs = y # xs" if "y \<notin> set xs" for xs
    using that by (auto simp: cols_union_def filter_id_conv)
  moreover have "y \<notin> set (shift_cols (length tys) (Formula.fv_list \<phi>))"
    using assms(1) Formula.fvi_iff_fv[of y "length tys" \<phi>] unfolding s by blast
  ultimately show ?thesis
    by (simp add: k)
qed

lemma split_assignment_fv:
  assumes "safe_assignment (fv \<phi>) \<psi>"
  obtains y t where "split_assignment (fv \<phi>) \<psi> = (y, t)" and "y \<notin> fv \<phi>" and "fv_trm t \<subseteq> fv \<phi>"
    and "Formula.fv_list (Formula.And \<phi> \<psi>) = Formula.fv_list \<phi> @ [y]"
proof -
  obtain y t where yt: "split_assignment (fv \<phi>) \<psi> = (y, t)"
    by (cases "split_assignment (fv \<phi>) \<psi>")
  have "\<exists>x s. (y, t) = (x, s) \<and> x \<notin> fv \<phi> \<and> fv_trm s \<subseteq> fv \<phi> \<and> fv \<psi> = Set.insert x (fv_trm s)"
  proof -
    consider (left) x s where "\<psi> = Formula.Eq (Formula.Var x) s" "x \<notin> fv \<phi>" "fv_trm s \<subseteq> fv \<phi>"
      | (right) x s where "\<psi> = Formula.Eq s (Formula.Var x)" "x \<notin> fv \<phi>" "fv_trm s \<subseteq> fv \<phi>"
      using assms unfolding safe_assignment_iff by (metis Formula.fvi_trm.simps(1) diff_zero empty_subsetI insert_subset le0)
    then show ?thesis
    proof cases
      case left
      then have "split_assignment (fv \<phi>) \<psi> = (x, s)"
        by (cases s) auto
      with yt left show ?thesis
        by simp
    next
      case right
      then have "split_assignment (fv \<phi>) \<psi> = (x, s)"
        by (cases s) auto
      with yt right show ?thesis
        by simp
    qed
  qed
  then have y: "y \<notin> fv \<phi>" "fv_trm t \<subseteq> fv \<phi>" and "fv \<psi> - fv \<phi> = {y}"
    by auto
  then have "set (filter (\<lambda>x. x \<notin> fv \<phi>) (Formula.fv_list \<psi>)) = {y}"
    by auto
  moreover have "distinct (filter (\<lambda>x. x \<notin> fv \<phi>) (Formula.fv_list \<psi>))"
    by simp
  moreover have "xs = [y]" if "distinct xs" "set xs = {y}" for xs
    using that by (cases xs; cases "tl xs") auto
  ultimately have "Formula.fv_list (Formula.And \<phi> \<psi>) = Formula.fv_list \<phi> @ [y]"
    by (simp add: cols_union_def)
  with yt y show thesis
    by (rule that)
qed

subsection \<open>Nodes that compile\<close>

text \<open>The kernel's node compiles for the columns that it expects, in ascending order.\<close>

definition nofail :: "nat \<Rightarrow> cols \<Rightarrow> (mmasaux, muaux_dq, event_data mmtaux) mformula \<Rightarrow> bool" where
  "nofail n k \<phi> \<longleftrightarrow> efail_nodes (eof n k (ecols k) \<phi>) = 0"

lemma nofail_since: "set kL \<subseteq> set kR \<Longrightarrow> nofail n kL \<phi> \<Longrightarrow> nofail n kR \<psi> \<Longrightarrow>
  nofail n kR (MSince (init_args I n kL kR pos None) \<phi> \<psi> init_mbuf2S aux)"
  by (simp add: nofail_def init_args_def Let_def)

lemma nofail_until: "set kL \<subseteq> set kR \<Longrightarrow> nofail n kL \<phi> \<Longrightarrow> nofail n kR \<psi> \<Longrightarrow>
  nofail n kR (MUntil (init_args I n kL kR pos None) \<phi> \<psi> ([], []) [] 0 aux)"
  by (simp add: nofail_def init_args_def Let_def)

lemma nofail_trigger: "mem I 0 \<Longrightarrow> set kL \<subseteq> set kR \<Longrightarrow> nofail n kL \<phi> \<Longrightarrow> nofail n kR \<psi> \<Longrightarrow>
  nofail n kR (MTrigger (init_args I n kL kR pos None) \<phi> \<psi> ([], []) [] aux)"
  by (simp add: nofail_def init_args_def Let_def)

lemma nofail_release: "set kL \<subseteq> set kR \<Longrightarrow> nofail n kL \<phi> \<Longrightarrow> nofail n kR \<psi> \<Longrightarrow>
  nofail n kR (MRelease (init_args I n kL kR pos None) \<phi> \<psi> ([], []) [] 0 [])"
  by (simp add: nofail_def init_args_def Let_def)

context
  fixes k tys y f \<omega> n g0 ag
  assumes sub: "{0..<length tys} \<subseteq> set k" and y: "y + length tys \<notin> set k" and f: "fv_trm f \<subseteq> set k"
    and g0: "g0 \<Longrightarrow> set k \<subseteq> {0..<length tys}"
  defines "ag \<equiv> init_aggargs k n g0 y \<omega> tys f"
begin

lemma agg_shape:
  "aggargs_cols ag = k" "aggargs_tys ag = tys" "aggargs_y ag = y" "aggargs_f ag = f" "aggargs_g0 ag = g0"
  "eagg_gcols ag = ecols (shift_cols (length tys) k)"
  "y \<notin> set (shift_cols (length tys) k)" "g0 \<longrightarrow> shift_cols (length tys) k = []"
proof -
  show "eagg_gcols ag = ecols (shift_cols (length tys) k)"
    by (simp add: ag_def eagg_gcols_def init_aggargs_def ecols_agg[OF sub, symmetric] comp_def)
  show "g0 \<longrightarrow> shift_cols (length tys) k = []"
    using g0 by (fastforce simp: shift_cols_def filter_empty_conv)
qed (use y in \<open>auto simp: ag_def init_aggargs_def set_shift_cols\<close>)

lemma nofail_agg: "nofail (length tys + n) k \<phi> \<Longrightarrow> nofail n (y # shift_cols (length tys) k) (MAgg ag \<phi>)"
  using f by (simp add: nofail_def agg_shape Let_def ecols_agg[OF sub] merge_ecols_single)

lemma nofail_since_agg: "set kL \<subseteq> set k \<Longrightarrow> nofail m kL \<phi> \<Longrightarrow> nofail m k \<psi> \<Longrightarrow>
  nofail n (y # shift_cols (length tys) k) (MSince (init_args I m kL k pos (Some ag)) \<phi> \<psi> init_mbuf2S aux)"
  using f by (simp add: nofail_def init_args_def agg_shape Let_def ecols_agg[OF sub] merge_ecols_single)

lemma nofail_until_agg: "set kL \<subseteq> set k \<Longrightarrow> nofail m kL \<phi> \<Longrightarrow> nofail m k \<psi> \<Longrightarrow>
  nofail n (y # shift_cols (length tys) k) (MUntil (init_args I m kL k pos (Some ag)) \<phi> \<psi> ([], []) [] 0 aux)"
  using f by (simp add: nofail_def init_args_def agg_shape Let_def ecols_agg[OF sub] merge_ecols_single)

end

abbreviation (input) nofails :: "ty Formula.formula \<Rightarrow> bool" where
  "nofails \<phi> \<equiv> (\<forall>n. nofail n (Formula.fv_list \<phi>) (minit0 n \<phi>))"

lemma nofail_neg:
  assumes "fv \<phi> = {}" and "nofails \<phi>"
  shows "nofails (Formula.Neg \<phi>)"
proof -
  have "Formula.fv_list \<phi> = []"
    using assms(1) by (metis List.set_empty Formula.set_fvi_list)
  with assms show ?thesis
    by (auto simp: nofail_def)
qed

lemma nofail_zip:
  assumes "\<forall>\<phi> \<in> set \<phi>s. nofails \<phi>"
  shows "\<forall>x \<in> set (zip (map Formula.fv_list \<phi>s) (map (minit0 n) \<phi>s)).
    efail_nodes ((\<lambda>(k, \<phi>). eof n k (ecols k) \<phi>) x) = 0"
  using assms by (auto simp: zip_map_map zip_same_conv_map nofail_def)

subsection \<open>Safe formulas compile\<close>

theorem nofail_minit0: "safe_formula \<phi> \<Longrightarrow> nofails \<phi>"
proof (induction rule: safe_formula_induct)
  case (Pred e ts)
  have "ts = map Formula.Var [0..<length ts] \<and> smp_cols ts = [0..<length ts]"
    if "is_copy_pattern n ts" for n
  proof -
    have "smp_cols (map Formula.Var ys) = ys" for ys
      by (induction ys) simp_all
    then show ?thesis
      using that by (simp add: is_copy_pattern_def)
  qed
  then show ?case
    using is_copy_pattern_simple[of _ ts] pred_cols_simple[of ts] ecols_smp_cols[of ts]
    by (auto simp: nofail_def pred_mode_of_def pred_cols_def[symmetric])
next
  case (Let p \<phi> \<psi>)
  then show ?case by (simp add: nofail_def ecols_nfv)
next
  case (Frz p \<phi> \<psi>)
  then show ?case by (simp add: nofail_def ecols_nfv frz_sep_init_def)
next
  case (LetPast p \<phi> \<psi>)
  then show ?case by (simp add: nofail_def ecols_nfv)
next
  case (LetRec p \<phi> \<psi>)
  then show ?case by (simp add: nofail_def ecols_nfv Let_def)
next
  case (And_assign \<phi> \<psi>)
  obtain y t where yt: "split_assignment (fv \<phi>) \<psi> = (y, t)" "y \<notin> fv \<phi>" "fv_trm t \<subseteq> fv \<phi>"
    and k: "Formula.fv_list (Formula.And \<phi> \<psi>) = Formula.fv_list \<phi> @ [y]"
    using split_assignment_fv[OF And_assign(2)] .
  have "ecols (Formula.fv_list \<phi> @ [y]) = ecols (y # Formula.fv_list \<phi>)"
    by (rule ecols_cong) simp
  with And_assign yt show ?case
    unfolding k by (simp add: nofail_def Let_def merge_ecols_single)
next
  case (And_safe \<phi> \<psi>)
  then show ?case by (simp add: nofail_def Let_def)
next
  case (And_constraint \<phi> \<psi>)
  obtain t p c t' where c: "split_constraint \<psi> = (t, p, c, t')"
    by (cases "split_constraint \<psi>") auto
  then have "fv_trm t \<subseteq> fv \<phi>" "fv_trm t' \<subseteq> fv \<phi>"
    using And_constraint(4,5) by (auto simp: is_constraint_iff)
  with And_constraint c show ?case
    by (auto simp: nofail_def Let_def cols_union_subset efail_nodes_eset_q split: option.splits)
next
  case (And_Not \<phi> \<psi>)
  then show ?case by (simp add: nofail_def Let_def)
next
  case (And_Trigger \<phi> \<phi>' I \<psi>')
  note sd = \<open>safe_dual True safe_formula \<phi>' I \<psi>'\<close>
  show ?case
  proof (cases "mem I 0")
    case True
    then have s: "safe_formula (Formula.Trigger \<phi>' I \<psi>')" and sub: "fv \<phi>' \<subseteq> fv \<psi>'"
      using sd And_Trigger(2) by (auto simp: safe_dual_def split: if_splits)
    have "nofails (Formula.Trigger \<phi>' I \<psi>')"
      using And_Trigger True sub
      by (auto simp: mtaux_ops.init_trigger_def cols_union_subset intro!: nofail_trigger)
    with And_Trigger(5) s show ?thesis
      by (simp add: nofail_def Let_def no_safe_assign_trigger)
  next
    case False
    then have "\<not> safe_formula (Formula.Trigger \<phi>' I \<psi>')" and "fv \<phi>' = fv \<psi>'"
      using sd by (auto simp: safe_dual_def)
    moreover from this have "ecols (Formula.fv_list \<phi>') = ecols (Formula.fv_list \<psi>')"
      by (intro ecols_cong) simp
    ultimately show ?thesis
      using And_Trigger
      by (auto simp: nofail_def Let_def no_safe_assign_trigger mtaux_ops.init_and_trigger_def init_args_def
          tok_def cols_union_subset)
  qed
next
  case (And_Release \<phi> \<phi>' I \<psi>')
  then show ?case
    by (auto simp: nofail_def Let_def safe_assignment_def init_and_release_def init_args_def cols_union_subset)
next
  case (Ands l pos neg)
  have l: "pos = filter safe_formula l" "neg = filter (Not \<circ> safe_formula) l"
    using Ands(1) by simp_all
  then have len: "length l = length pos + length neg"
    using sum_length_filter_compl[of safe_formula l] by (simp add: comp_def)
  obtain p ps where p: "pos = p # ps"
    using Ands(2) by (cases pos) auto
  have "fv (Formula.Ands l) = (\<Union>\<phi> \<in> set pos. fv \<phi>)"
    using Ands(5) unfolding l by auto
  then have k: "ecols (Formula.fv_list (Formula.Ands l)) = ecols (Formula.fv_list p @ concat (map Formula.fv_list ps))"
    by (intro ecols_cong) (simp add: p del: Formula.fvi_list.simps)
  have sub: "\<forall>\<phi> \<in> set neg. fv \<phi> \<subseteq> fv p \<union> (\<Union>\<phi> \<in> set ps. fv \<phi>)"
    using Ands(5) by (auto simp: p)
  have z: "\<forall>x \<in> set (zip (map Formula.fv_list pos @ map Formula.fv_list neg)
      (map (minit0 n) pos @ map (minit0 n) (map remove_neg neg))). efail_nodes ((\<lambda>(k, \<phi>). eof n k (ecols k) \<phi>) x) = 0" for n
    using nofail_zip[of pos n] nofail_zip[of "map remove_neg neg" n] Ands(6,7) by (simp add: ball_Un list_all_iff comp_def)
  have m: "minit0 n (Formula.Ands l) = MAnds (Formula.fv_list (Formula.Ands l)) (map Formula.fv_list pos)
      (map Formula.fv_list neg) (map (minit0 n) pos @ map (minit0 n) (map remove_neg neg)) (replicate (length l) [])" for n
    using Ands(1) by (simp add: Let_def)
  show ?case
    using z sub unfolding m p
    by (simp add: nofail_def Let_def k len p del: Formula.fvi_list.simps)
next
  case (Neg \<phi>)
  show ?case by (rule nofail_neg[OF Neg(1,3)])
next
  case (Or \<phi> \<psi>)
  then have "ecols (Formula.fv_list \<psi>) = ecols (Formula.fv_list \<phi>)"
    by (intro ecols_cong) simp
  with Or show ?case by (simp add: nofail_def cols_union_subset)
next
  case (Exists t \<phi>)
  then show ?case by (simp add: nofail_def Let_def fvi_list_Suc)
next
  case (Agg y \<omega> tys f \<phi>)
  note k = fv_list_agg[OF Agg(1,3)]
  have IH: "nofail n (Formula.fv_list \<phi>') (minit0 n \<phi>')" if "size' \<phi>' \<le> size' \<phi>" "safe_formula \<phi>'" for \<phi>' n
    using Agg(5)[OF that] by blast
  have a: "{0..<length tys} \<subseteq> set (Formula.fv_list \<phi>)" "y + length tys \<notin> set (Formula.fv_list \<phi>)"
    "fv_trm f \<subseteq> set (Formula.fv_list \<phi>)"
    "fv \<phi> \<subseteq> {0..<length tys} \<Longrightarrow> set (Formula.fv_list \<phi>) \<subseteq> {0..<length tys}"
    using Agg(1-3) by simp_all
  have "nofail n (Formula.fv_list (Formula.Agg y \<omega> tys f \<phi>)) (minit0 n (Formula.Agg y \<omega> tys f \<phi>))" for n
  proof -
    let ?ag = "init_aggargs (Formula.fv_list \<phi>) n (fv \<phi> \<subseteq> {0..<length tys}) y \<omega> tys f"
    have D: ?thesis if "minit0 n (Formula.Agg y \<omega> tys f \<phi>) = MAgg ?ag (minit0 (length tys + n) \<phi>)"
      unfolding that k by (rule nofail_agg[OF a IH[OF order_refl Agg(4)]])
    have operands: "fv \<chi> \<subseteq> fv \<eta> \<and> nofail (length tys + n) (Formula.fv_list \<eta>) (minit0 (length tys + n) \<eta>) \<and>
        (if safe_formula \<chi> then nofail (length tys + n) (Formula.fv_list \<chi>) (minit0 (length tys + n) \<chi>)
         else \<exists>\<chi>'. \<chi> = Formula.Neg \<chi>' \<and> nofail (length tys + n) (Formula.fv_list \<chi>) (minit0 (length tys + n) \<chi>'))"
      if "\<phi> = Formula.Since \<chi> I \<eta> \<or> \<phi> = Formula.Until \<chi> I \<eta>" for \<chi> I \<eta>
    proof -
      from that Agg(4) have sf: "fv \<chi> \<subseteq> fv \<eta>" "safe_formula \<eta>"
          "safe_formula \<chi> \<or> (case \<chi> of Formula.Neg \<chi>' \<Rightarrow> safe_formula \<chi>' | _ \<Rightarrow> False)"
        by auto
      have size: "size' \<eta> \<le> size' \<phi>" "size' \<chi> \<le> size' \<phi>"
        using that by auto
      have "\<exists>\<chi>'. \<chi> = Formula.Neg \<chi>' \<and> safe_formula \<chi>'" if "\<not> safe_formula \<chi>"
        using sf(3) that by (auto split: Formula.formula.split_asm simp del: safe_formula.simps)
      with sf size IH[of \<eta>] IH[of \<chi>] IH show ?thesis
        by fastforce
    qed
    show ?thesis
    proof (cases \<phi>)
      case (Since \<chi> I \<eta>)
      with operands[of \<chi> I \<eta>] a show ?thesis
        unfolding k by (auto simp: default_msaux.init_since_def Let_def cols_union_subset subset_eq
          simp del: safe_formula.simps split: if_splits intro!: nofail_since_agg)
    next
      case (Until \<chi> I \<eta>)
      with operands[of \<chi> I \<eta>] a show ?thesis
        unfolding k by (auto simp: dq_muaux.init_until_def Let_def cols_union_subset subset_eq
          simp del: safe_formula.simps split: if_splits intro!: nofail_until_agg)
    qed (rule D; simp add: Let_def)+
  qed
  then show ?case
    by blast
next
  case (Since \<phi> I \<psi>)
  then show ?case by (auto simp: default_msaux.init_since_def cols_union_subset intro!: nofail_since)
next
  case (Not_Since \<phi> I \<psi>)
  then show ?case by (auto simp: default_msaux.init_since_def cols_union_subset intro!: nofail_since)
next
  case (Until \<phi> I \<psi>)
  then show ?case by (auto simp: dq_muaux.init_until_def cols_union_subset intro!: nofail_until)
next
  case (Not_Until \<phi> I \<psi>)
  then show ?case by (auto simp: dq_muaux.init_until_def cols_union_subset intro!: nofail_until)
next
  case (Trigger_0 \<phi> I \<psi>)
  then have "safe_formula \<phi> \<and> nofails \<phi> \<or> \<not> safe_formula \<phi> \<and> (\<exists>\<phi>'. \<phi> = Formula.Neg \<phi>' \<and> nofails \<phi>')"
    using nofail_neg by (cases \<phi>) auto
  with Trigger_0(1,3,5) show ?case
    by (auto simp: mtaux_ops.init_trigger_def cols_union_subset intro!: nofail_trigger) blast+
next
  case (Release_0 \<phi> I \<psi>)
  obtain \<phi>' pos where l: "release_left \<phi> \<psi> = (\<phi>', pos)"
    by (cases "release_left \<phi> \<psi>")
  have "nofails \<phi>'"
    using release_left_cases[OF l] Release_0 by auto
  with Release_0(1,4,6) fv_release_left[OF l Release_0(4)] show ?case
    by (auto simp: l cols_union_subset intro!: nofail_release)
next
  case (MatchP I r)
  obtain mr \<phi>s where m: "to_mregex r = (mr, \<phi>s)"
    by (cases "to_mregex r")
  then have "set \<phi>s = safe_atms r"
    using to_mregex_ok by blast
  moreover from this have "\<forall>\<phi> \<in> set \<phi>s. fv \<phi> \<subseteq> Formula.fv_regex r"
    using fv_regex_alt2[OF MatchP(1)] by auto
  ultimately show ?case
    using nofail_zip[of \<phi>s] MatchP(2) by (simp add: nofail_def m Let_def)
next
  case (MatchF I r)
  obtain mr \<phi>s where m: "to_mregex r = (mr, \<phi>s)"
    by (cases "to_mregex r")
  then have "set \<phi>s = safe_atms r"
    using to_mregex_ok by blast
  moreover from this have "\<forall>\<phi> \<in> set \<phi>s. fv \<phi> \<subseteq> Formula.fv_regex r"
    using fv_regex_alt2[OF MatchF(1)] by auto
  ultimately show ?case
    using nofail_zip[of \<phi>s] MatchF(2) by (simp add: nofail_def m Let_def)
next
  case (TP t)
  then show ?case by (cases t) (simp_all add: nofail_def mtrm_ecols_def)
next
  case (TS t)
  then show ?case by (cases t) (simp_all add: nofail_def mtrm_ecols_def)
qed (simp_all add: nofail_def)

subsection \<open>Safe formulas are well-formed\<close>

lemma wf_formula_remove_neg[simp]: "wf_formula (remove_neg \<phi>) = wf_formula \<phi>"
  by (cases \<phi> rule: remove_neg.cases) simp_all

lemma wf_formula_atms:
  assumes r: "Regex.safe_regex fv rgx_safe_pred m g r" and wf: "\<forall>\<phi> \<in> safe_atms r. wf_formula \<phi>"
  shows "regex.pred_regex wf_formula r"
  unfolding regex.pred_set
proof
  fix \<phi> assume a: "\<phi> \<in> Regex.atms r"
  show "wf_formula \<phi>"
  proof (cases "safe_formula \<phi>")
    case True
    then have "\<phi> \<in> safe_atms r"
      unfolding safe_atms_def using a by (intro UN_I[of \<phi>]) simp_all
    with wf show ?thesis ..
  next
    case False
    then obtain \<psi> where \<phi>: "\<phi> = Formula.Neg \<psi>"
      using safe_regex_safe_formula[OF r a] by blast
    with False have "\<psi> \<in> safe_atms r"
      unfolding safe_atms_def using a by (intro UN_I[of \<phi>]) simp_all
    with wf \<phi> show ?thesis
      by simp
  qed
qed

lemma safe_wf_formula: "safe_formula \<phi> \<Longrightarrow> wf_formula \<phi>"
proof (induction rule: safe_formula_induct)
  case (Ands l pos neg)
  then show ?case
    by (auto simp: list_all_iff)
next
  case (Trigger_0 \<phi> I \<psi>)
  then show ?case
    by (cases \<phi>) auto
next
  case (MatchP I r)
  then show ?case
    using wf_formula_atms by simp
next
  case (MatchF I r)
  then show ?case
    using wf_formula_atms by simp
qed (auto simp: safe_assignment_iff is_constraint_iff)

subsection \<open>Prepared formulas compile\<close>

theorem eminit_verimon_nofail:
  assumes "wf_formula \<phi>" and init: "eminit_verimon ix mw rw sig \<phi> = Inr ust"
  shows "efail_nodes (eabs (emstate_m ust)) = 0"
proof -
  interpret verimon_prepare rw sig \<phi>
    by unfold_locales (use assms in \<open>auto simp: eminit_verimon_def isl_def\<close>)
  let ?\<chi> = "eprep rw (\<psi>_mw mw)"
  have m: "mmonitorable ?\<chi>"
    by (rule mmonitorable_eprep[OF verimon_spec.monitorable[OF verimon_spec_\<psi>_mw]])
  then have "nofail (Formula.nfv ?\<chi>) (Formula.fv_list ?\<chi>) (minit0 (Formula.nfv ?\<chi>) ?\<chi>)"
    using nofail_minit0 by (auto simp: mmonitorable_def)
  moreover have "ust = eindex ix (eof_state (Formula.nfv ?\<chi>) (Formula.fv_list ?\<chi>) (ecols (Formula.fv_list ?\<chi>)) (minit_safe ?\<chi>))"
    using init by (simp add: eminit_verimon_\<psi>_mw eminit_push_eq)
  ultimately show ?thesis
    by (simp add: nofail_def eof_state_def minit_safe_state(2)[OF m])
qed

(*<*)
end
(*>*)
