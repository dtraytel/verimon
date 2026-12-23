(*<*)
theory Progress_Rewriting
  imports Progress "MFODL_Logic.Preparation"
begin
(*>*)


section \<open> Progress under rewriting \<close>

unbundle MFODL_notation


subsection \<open> Multi-way conversion \<close>

lemma safe_progress_get_and: "safe_formula \<phi> \<Longrightarrow>
  Min ((\<lambda>\<phi>. progress \<sigma> P \<phi> j) ` set (get_and_list \<phi>)) = progress \<sigma> P \<phi> j"
  by (induction \<phi> rule: get_and_list.induct) auto

lemma progress_convert_multiway: "safe_formula \<phi> 
  \<Longrightarrow> progress \<sigma> P (convert_multiway \<phi>) j = progress \<sigma> P \<phi> j"
proof (induction \<phi> arbitrary: P rule: safe_formula_induct)
  case (LetPast p \<phi> \<psi>)
  then show ?case
    by (auto simp add: letpast_progress_def Let_def nfv_convert_multiway simp del: fun_upd_apply)
next
  case (LetRec p \<phi> \<psi>)
  then show ?case
    by (auto simp add: letrec_progress_def Let_def nfv_convert_multiway simp del: fun_upd_apply)
next
  case (And_safe \<phi> \<psi>)
  let ?c = "convert_multiway (Formula.And \<phi> \<psi>)"
  let ?c\<phi> = "convert_multiway \<phi>"
  let ?c\<psi> = "convert_multiway \<psi>"
  have c_eq: "?c = Formula.Ands (get_and_list ?c\<phi> @ get_and_list ?c\<psi>)"
    using And_safe by simp
  from \<open>safe_formula \<phi>\<close> have "safe_formula ?c\<phi>" by (rule safe_convert_multiway)
  moreover from \<open>safe_formula \<psi>\<close> have "safe_formula ?c\<psi>" by (rule safe_convert_multiway)
  ultimately show ?case
    unfolding c_eq
    using And_safe.IH
    by (auto simp: Min.union safe_progress_get_and)
next
  case (And_Not \<phi> \<psi>)
  let ?c = "convert_multiway (Formula.And \<phi> (Formula.Neg \<psi>))"
  let ?c\<phi> = "convert_multiway \<phi>"
  let ?c\<psi> = "convert_multiway \<psi>"
  have c_eq: "?c = Formula.Ands (Formula.Neg ?c\<psi> # get_and_list ?c\<phi>)"
    using And_Not by simp
  from \<open>safe_formula \<phi>\<close> have "safe_formula ?c\<phi>" by (rule safe_convert_multiway)
  moreover from \<open>safe_formula \<psi>\<close> have "safe_formula ?c\<psi>" by (rule safe_convert_multiway)
  ultimately show ?case
    unfolding c_eq
    using And_Not.IH
    by (auto simp: Min.union safe_progress_get_and)
next
  case (And_Trigger \<phi> \<phi>' I \<psi>')
  define t where "t = Formula.Trigger \<phi>' I \<psi>'"
  define f where "f = Formula.And \<phi> t"
  have t_not_safe_assign: "\<not>safe_assignment (fv \<phi>) t"
    unfolding safe_assignment_def
    by (cases t) (auto simp add: t_def)

  have t_not_constraint: "\<not>is_constraint t"
    by (auto simp add: t_def)

  have t_prog: "progress \<sigma> P (convert_multiway t) j = progress \<sigma> P t j"
    using And_Trigger(6-7)[of P]
    unfolding t_def
    by auto

  show ?case
  proof (cases "safe_formula t")
  case True
    then obtain l where l_props:
      "convert_multiway f = Formula.Ands l"
      "set l = set (get_and_list (convert_multiway \<phi>)) \<union> {convert_multiway t}"
      using t_not_safe_assign t_not_constraint And_Trigger(3)
      unfolding f_def t_def
      by (auto simp add: safe_dual_def split: if_splits)
  
    moreover have "progress \<sigma> P f j = Min (set (map (\<lambda>\<phi>. progress \<sigma> P \<phi> j) l))"
      using l_props(2) And_Trigger(5)[of P] t_prog safe_convert_multiway[OF And_Trigger(1)]
      unfolding f_def
    by (cases "convert_multiway \<phi>") (auto split: if_splits)
  
    ultimately show ?thesis 
      unfolding f_def t_def
      by auto
  next
    case False
    then have convert_f: "convert_multiway f 
      = Formula.And (convert_multiway \<phi>) (Formula.Trigger (convert_multiway \<phi>') I (convert_multiway \<psi>'))"
      using t_not_safe_assign t_not_constraint
      unfolding f_def t_def convert_multiway.simps
      by auto
    then show ?thesis
      using And_Trigger
      unfolding f_def t_def
      by (auto simp add: fv_convert_multiway safe_dual_def split: if_splits)
  qed
next
  case (And_Release \<phi> \<phi>' I \<psi>')
  then have "convert_multiway (\<phi> \<and>\<^sub>F (\<phi>' \<^bold>R I \<psi>')) =
    convert_multiway \<phi> \<and>\<^sub>F ((convert_multiway \<phi>') \<^bold>R I (convert_multiway \<psi>'))"
    by (auto simp: safe_assignment_iff is_constraint_iff)
  with And_Release show ?case
    by simp
next
  case (Ands l)
  then show ?case
    unfolding progress.simps convert_multiway.simps
    by (force simp: list.pred_set convert_multiway_remove_neg intro!: Sup.SUP_cong)
next
  case (Trigger_0 \<phi> I \<psi>)
  show ?case
  proof (cases "safe_assignment (fv \<psi>) \<phi> \<or> is_constraint \<phi> 
  \<or> (case \<phi> of 
    Formula.formula.Neg \<phi>' \<Rightarrow> safe_formula \<phi>' 
        \<and> (\<forall>x. progress \<sigma> x (convert_multiway \<phi>') j = progress \<sigma> x \<phi>' j) 
    | _ \<Rightarrow> False)")
    case True
    moreover {
      assume "safe_assignment (fv \<psi>) \<phi>"
      then have ?thesis
        unfolding safe_assignment_def
        using Trigger_0
        by (cases \<phi>) (auto)
    }
    moreover {
      assume assm: "is_constraint \<phi>"
      then have ?thesis
        using Trigger_0
      proof (cases \<phi>)
        case (Neg \<phi>')
        then show ?thesis using Trigger_0 assm by (cases \<phi>') (auto)
      qed (auto)
    }
    moreover {
      assume "(case \<phi> of 
        Formula.formula.Neg \<phi>' \<Rightarrow> safe_formula \<phi>' 
          \<and> (\<forall>x. progress \<sigma> x (convert_multiway \<phi>') j = progress \<sigma> x \<phi>' j) 
        | _ \<Rightarrow> False)"
      then obtain \<phi>' where \<phi>'_props:
        "\<phi> = Formula.formula.Neg \<phi>'"
        "safe_formula \<phi>'"
        "\<forall>x. progress \<sigma> x (convert_multiway \<phi>') j = progress \<sigma> x \<phi>' j"
        by (auto split: Formula.formula.splits)
      then have ?thesis using Trigger_0 by auto
    }
    ultimately show ?thesis by blast
  next
    case False
    then show ?thesis using Trigger_0 by (cases \<phi>) (auto simp del: convert_multiway.simps(19) safe_formula.simps(19))
  qed
next
  case (Release_0 \<phi> I \<psi>)
  then show ?case
    by (simp del: convert_multiway.simps(10) add: min.commute min.left_commute)
next
  case (MatchP I r)
  from MatchP show ?case
    unfolding progress.simps regex.map convert_multiway.simps regex.set_map image_image
    by (intro if_cong arg_cong[of _ _ Min] image_cong)
      (auto 0 4 simp: safe_atms_def elim!: disjE_Not2 dest: safe_regex_safe_formula)
next
  case (MatchF I r)
  from MatchF show ?case
    unfolding progress.simps regex.map convert_multiway.simps regex.set_map image_image
    by (intro if_cong arg_cong[of _ _ Min] arg_cong[of _ _ Inf] arg_cong[of _ _ "(\<le>) _"]
      image_cong Collect_cong all_cong1 imp_cong conj_cong image_cong)
      (auto 0 4 simp: safe_atms_def elim!: disjE_Not2 dest: safe_regex_safe_formula)
qed (auto simp add: nfv_convert_multiway frz_progress_def)


subsection \<open> Normalization \<close>

declare progress_le_gen[simp]

lemma progress_map_formula[simp]: "progress \<sigma> P (Formula.formula.map_formula f \<phi>) j = progress \<sigma> P \<phi> j"
  by (induct \<phi> arbitrary: P j)
    (auto simp: letpast_progress_def letrec_progress_def frz_progress_def progress_regex_def regex.set_map image_image)
lemma progress_neg_dual[simp]: "progress \<sigma> P (neg_dual \<phi>) j = progress \<sigma> P \<phi> j"
  by (cases \<phi>) (auto simp: neg_dual_def)

lemma progress_dual_op[simp]:
  "progress \<sigma> P (dual_op Formula.Since Formula.Trigger \<phi> I \<psi>) j = progress \<sigma> P (Formula.Since \<phi> I \<psi>) j"
  "progress \<sigma> P (dual_op Formula.Until Formula.Release \<phi> I \<psi>) j = progress \<sigma> P (Formula.Until \<phi> I \<psi>) j"
  by (rule dual_op_cases; simp)+

lemma progress_dual_since: "progress \<sigma> P (dual_since \<phi>) j = progress \<sigma> P \<phi> j"
  by (induction \<phi> arbitrary: P j rule: dual_since.induct)
    (auto simp: dual_ok_def dual_since_nfv letpast_progress_def letrec_progress_def frz_progress_def progress_regex_def regex.set_map image_image)

lemma progress_simplify_terms[simp]: "progress \<sigma> P (simplify_terms \<phi>) j = progress \<sigma> P \<phi> j"
  using [[linarith_split_limit = 17]]
  by (induction \<phi> arbitrary: P j rule: simplify_terms.induct)
    (auto simp: simplify_terms_nfv letpast_progress_def letrec_progress_def frz_progress_def progress_regex_def regex.set_map image_image)

lemma progress_push_negation[simp]: "progress \<sigma> P (push_negation \<phi>) j = progress \<sigma> P \<phi> j"
  by (induction \<phi> arbitrary: P j rule: push_negation.induct)
    (auto simp: push_negation_nfv letpast_progress_def letrec_progress_def frz_progress_def progress_regex_def regex.set_map image_image)

lemma progress_elim_double_negation[simp]: "progress \<sigma> P (elim_double_negation \<phi>) j = progress \<sigma> P \<phi> j"
  by (induction \<phi> arbitrary: P j rule: elim_double_negation.induct)
    (auto simp: elim_double_negation_nfv letpast_progress_def letrec_progress_def frz_progress_def progress_regex_def regex.set_map image_image)

lemma progress_and_app[simp]:
  "progress \<sigma> P (and_app \<phi> \<psi>) j = min (progress \<sigma> P \<phi> j) (progress \<sigma> P \<psi> j)"
  using and_app_cong[where P = "\<lambda>\<phi>. progress \<sigma> P \<phi> j" and f = min] by (simp add: min.assoc)

lemma progress_assoc_and[simp]: "progress \<sigma> P (assoc_and \<phi>) j = progress \<sigma> P \<phi> j"
  by (induction \<phi> arbitrary: P j rule: assoc_and.induct)
    (auto simp: assoc_and_nfv letpast_progress_def letrec_progress_def frz_progress_def progress_regex_def regex.set_map image_image)

lemma progress_normalize: "progress \<sigma> P (normalize \<phi>) j = progress \<sigma> P \<phi> j"
  unfolding normalize_def by auto


subsection \<open> Rewriting \<close>

text \<open>Rewriting pushes a range restriction into a temporal operator by freezing its satisfactions
  in a fresh predicate, available whenever the outer conjunction makes progress.\<close>

lemma progress_shift[simp]: "progress \<sigma> P (project (shiftI_r i \<phi>)) j = progress \<sigma> P (project \<phi>) j"
proof (induction \<phi> arbitrary: i P j rule: Rewriting.formula.induct)
  case (Ands \<phi>s)
  then show ?case
    by (simp add: image_image cong: image_cong)
next
  case (Release \<phi> I \<psi>)
  then show ?case
    by (simp only: project.simps shiftI_r.simps progress.simps)
next
  case (MatchF I r)
  then show ?case
    by (simp add: progress_regex_def regex.set_map image_image cong: image_cong)
next
  case (MatchP I r)
  then show ?case
    by (simp add: progress_regex_def regex.set_map image_image cong: image_cong)
qed (simp_all add: eventually_def historically_def always_def frz_progress_def)

lemma progress_fresh[simp]: "p \<notin> preds \<phi> \<Longrightarrow> progress \<sigma> (P(p \<mapsto> x)) \<phi> j = progress \<sigma> P \<phi> j"
  by (rule not_contains_pred_progress) (auto dest: contains_pred_preds)

text \<open>A freeze whose body is a conjunction with an atom of the frozen predicate makes progress up
  to the frozen formula's progress and the progress of the other conjunct, with the frozen
  predicate known up to @{term j}: below the frozen formula's progress, the atom is known.\<close>

lemma progress_Frz_atom_And:
  assumes P: "pred_mapping (\<lambda>x. x \<le> j) P"
  shows "progress \<sigma> P (Formula.Frz q \<alpha> (Formula.And
      (Formula.Pred q (map Formula.Var [0..<Formula.nfv \<alpha>])) \<psi>)) j =
    min (progress \<sigma> P \<alpha> j) (progress \<sigma> (P((q, Formula.nfv \<alpha>) \<mapsto> j)) \<psi> j)"
proof -
  let ?pn = "(q, Formula.nfv \<alpha>)"
  let ?a = "progress \<sigma> P \<alpha> j" and ?m = "progress \<sigma> (P(?pn \<mapsto> j)) \<psi> j"
  have a_le: "?a \<le> j"
    by (rule progress_le_gen[OF P])
  have "(LEAST i. i \<le> j \<and> min (if i < ?a then j else 0)
      (progress \<sigma> (P(?pn \<mapsto> (if i < ?a then j else 0))) \<psi> j) \<le> i) = min ?a ?m"
    by (rule Least_equality) (use a_le in \<open>auto simp: min_def split: if_splits\<close>)
  then show ?thesis
    by (simp add: frz_progress_def)
qed

lemma progress_frz_and_rw:
  assumes P: "pred_mapping (\<lambda>x. x \<le> j) P"
  shows "progress \<sigma> P (project (Frz q (rewrite sh \<alpha> Same) (And (frz_atom q (nfv \<alpha>)) X))) j =
    min (progress \<sigma> P (project (rewrite sh \<alpha> Same)) j) (progress \<sigma> (P((q, nfv \<alpha>) \<mapsto> j)) (project X) j)"
  using progress_Frz_atom_And[OF P, where q=q and \<alpha>="project (rewrite sh \<alpha> Same)" and \<psi>="project X" and \<sigma>=\<sigma>]
  by (simp add: nfv_project frz_atom_def)

lemma progress_frz_atom_and:
  assumes P: "pred_mapping (\<lambda>x. x \<le> j) P" and fresh: "(q, n) \<notin> preds (project \<beta>)"
  shows "progress \<sigma> (P((q, n) \<mapsto> j)) (project (And (frz_atom q n) \<beta>)) j = progress \<sigma> P (project \<beta>) j"
  using fresh progress_le_gen[OF P, of \<sigma> "project \<beta>"] by (simp add: frz_atom_def)

lemma progress_frz_ih:
  assumes P: "pred_mapping (\<lambda>x. x \<le> j) P" and fresh: "(q, n) \<notin> preds (project \<beta>)"
    and IH: "pred_mapping (\<lambda>x. x \<le> j) (P((q, n) \<mapsto> j)) \<Longrightarrow>
      progress \<sigma> (P((q, n) \<mapsto> j)) (project (rewrite sh (And (frz_atom q n) \<beta>) Same)) j =
      progress \<sigma> (P((q, n) \<mapsto> j)) (project (And (frz_atom q n) \<beta>)) j"
  shows "progress \<sigma> (P((q, n) \<mapsto> j)) (project (rewrite sh (And (frz_atom q n) \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
  using IH P progress_frz_atom_and[OF P fresh] by simp

lemma progress_Until_cong:
  assumes "min (progress \<sigma> P \<phi> j) (progress \<sigma> P \<psi> j) = min (progress \<sigma> P' \<phi>' j) (progress \<sigma> P' \<psi>' j)"
  shows "progress \<sigma> P (Formula.Until \<phi> I \<psi>) j = progress \<sigma> P' (Formula.Until \<phi>' I \<psi>') j"
  using assms by (simp only: progress.simps)

text \<open>The progress of a formula with a bound predicate depends only on the progress of the
  definition and of the body under the maps that occur.\<close>

lemma progress_binder_cong:
  assumes \<phi>: "\<And>P. pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow> progress \<sigma> P \<phi>' j = progress \<sigma> P \<phi> j"
    and \<psi>: "\<And>P. pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow> progress \<sigma> P \<psi>' j = progress \<sigma> P \<psi> j"
    and n: "Formula.nfv \<phi>' = Formula.nfv \<phi>" and P: "pred_mapping (\<lambda>x. x \<le> j) P"
  shows "progress \<sigma> P (Formula.Let p \<phi>' \<psi>') j = progress \<sigma> P (Formula.Let p \<phi> \<psi>) j"
    and "progress \<sigma> P (Formula.Frz p \<phi>' \<psi>') j = progress \<sigma> P (Formula.Frz p \<phi> \<psi>) j"
    and "progress \<sigma> P (Formula.LetPast p \<phi>' \<psi>') j = progress \<sigma> P (Formula.LetPast p \<phi> \<psi>) j"
    and "progress \<sigma> P (Formula.LetRec p \<phi>' \<psi>') j = progress \<sigma> P (Formula.LetRec p \<phi> \<psi>) j"
proof -
  show "progress \<sigma> P (Formula.Let p \<phi>' \<psi>') j = progress \<sigma> P (Formula.Let p \<phi> \<psi>) j"
    using P progress_le_gen[OF P, of \<sigma> \<phi>] by (simp add: n \<phi> \<psi>)
  show "progress \<sigma> P (Formula.Frz p \<phi>' \<psi>') j = progress \<sigma> P (Formula.Frz p \<phi> \<psi>) j"
    using P by (simp add: frz_progress_def n \<phi> \<psi> cong: conj_cong)
  have "letpast_progress \<sigma> P pn \<phi>' j = letpast_progress \<sigma> P pn \<phi> j" for pn
    unfolding letpast_progress_def using P by (simp add: \<phi> cong: conj_cong)
  then show "progress \<sigma> P (Formula.LetPast p \<phi>' \<psi>') j = progress \<sigma> P (Formula.LetPast p \<phi> \<psi>) j"
    using P letpast_progress_le[OF P, of \<sigma> "(p, Formula.nfv \<phi>)" \<phi>] by (simp add: n \<psi>)
  have "letrec_progress \<sigma> P pn \<phi>' j = letrec_progress \<sigma> P pn \<phi> j" for pn
    unfolding letrec_progress_def using P by (simp add: \<phi> not_le Suc_le_eq cong: disj_cong)
  then show "progress \<sigma> P (Formula.LetRec p \<phi>' \<psi>') j = progress \<sigma> P (Formula.LetRec p \<phi> \<psi>) j"
    using P letrec_progress_le[of \<sigma> P "(p, Formula.nfv \<phi>)" \<phi> j] by (simp add: n \<psi>)
qed

lemma progress_conj_left[simp]: "progress \<sigma> P (project (conj_left \<gamma> \<beta>)) j =
    min (progress \<sigma> P (project \<gamma>) j) (progress \<sigma> P (project \<beta>) j)"
  by (induction \<gamma> \<beta> rule: conj_left.induct) (auto simp: min.assoc)

lemma progress_conj_ord[simp]: "progress \<sigma> P (project (conj_ord \<alpha> \<phi>)) j =
    min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<phi>) j)"
  by (simp add: conj_ord_def min.commute)

lemma progress_frz_atom: "progress \<sigma> P (project (frz_atom q n)) j = (case P (q, n) of None \<Rightarrow> j | Some k \<Rightarrow> k)"
  by (simp add: frz_atom_def)

text \<open>A shared right operand is bound to a fresh predicate, whose progress is the operand's.\<close>

lemma progress_share_atom: "progress \<sigma> (P((q, nfv \<gamma>) \<mapsto> progress \<sigma> P (project \<gamma>) j)) (project (frz_atom q (nfv \<gamma>))) j =
    progress \<sigma> P (project \<gamma>) j"
  by (simp add: frz_atom_def)

lemma progress_trig0[simp]: "progress \<sigma> P (project (trig0 sh \<beta> I \<gamma>)) j =
    min (progress \<sigma> P (project \<beta>) j) (progress \<sigma> P (project \<gamma>) j)"
proof (rule trig0_cases[where P="\<lambda>x. progress \<sigma> P (project x) j = _"])
  have "(frz_name [\<beta>, \<gamma>], nfv \<gamma>) \<notin> preds (project \<beta>)"
    by (simp add: frz_name_fresh)
  then show "progress \<sigma> P (project (Let (frz_name [\<beta>, \<gamma>]) \<gamma> (Trigger (conj_left (frz_atom (frz_name [\<beta>, \<gamma>]) (nfv \<gamma>)) \<beta>) I
      (frz_atom (frz_name [\<beta>, \<gamma>]) (nfv \<gamma>))))) j =
    min (progress \<sigma> P (project \<beta>) j) (progress \<sigma> P (project \<gamma>) j)"
    by (simp add: nfv_project progress_share_atom min_def)
qed (auto simp: min_def)

lemma progress_rel_ff[simp]: "progress \<sigma> P (project (rel_ff sh \<alpha> \<beta> I \<gamma>)) j =
    progress \<sigma> P (project (And \<alpha> (Release (And \<gamma> \<beta>) I \<gamma>))) j"
proof (rule rel_ff_cases[where P="\<lambda>x. progress \<sigma> P (project x) j = _"])
  let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
  have "(?q, nfv \<gamma>) \<notin> preds (project \<alpha>)" "(?q, nfv \<gamma>) \<notin> preds (project \<beta>)"
    by (simp_all add: frz_name_fresh)
  then show "progress \<sigma> P (project (Let ?q \<gamma> (And \<alpha> (Release (And (frz_atom ?q (nfv \<gamma>)) \<beta>) I
      (frz_atom ?q (nfv \<gamma>)))))) j = progress \<sigma> P (project (And \<alpha> (Release (And \<gamma> \<beta>) I \<gamma>))) j"
    by (simp add: nfv_project progress_share_atom)
qed simp

lemma progress_trig_ff[simp]: "progress \<sigma> P (project (trig_ff sh \<alpha> \<beta> I \<gamma>)) j =
    progress \<sigma> P (project (And \<alpha> (Trigger (And \<gamma> \<beta>) I \<gamma>))) j"
proof (rule trig_ff_cases[where P="\<lambda>x. progress \<sigma> P (project x) j = _"])
  let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
  have "(?q, nfv \<gamma>) \<notin> preds (project \<alpha>)" "(?q, nfv \<gamma>) \<notin> preds (project \<beta>)"
    by (simp_all add: frz_name_fresh)
  then show "progress \<sigma> P (project (Let ?q \<gamma> (And \<alpha> (Trigger (And (frz_atom ?q (nfv \<gamma>)) \<beta>) I
      (frz_atom ?q (nfv \<gamma>)))))) j = progress \<sigma> P (project (And \<alpha> (Trigger (And \<gamma> \<beta>) I \<gamma>))) j"
    by (simp add: nfv_project progress_share_atom)
qed simp

text \<open>An operand of a since or until that restricts the other one does not delay the operator.\<close>

lemma progress_Since_right:
  assumes "\<not> mem I 0" "progress \<sigma> P' (project \<phi>') j = a" "a \<le> a'" "a = progress \<sigma> P (project \<phi>) j"
    and "progress \<sigma> P' (project \<psi>') j = min (a' - 1) (progress \<sigma> P (project \<psi>) j)"
  shows "progress \<sigma> P' (project (Since \<phi>' I \<psi>')) j = progress \<sigma> P (project (Since \<phi> I \<psi>)) j"
  using assms by auto

lemma progress_Until_right:
  assumes "a \<le> j" "progress \<sigma> P' (project \<phi>') j = a" "a \<le> a'" "a = progress \<sigma> P (project \<phi>) j"
    and "progress \<sigma> P' (project \<psi>') j =
      min (if j = 0 then 0 else min (Suc a') j) (progress \<sigma> P (project \<psi>) j)"
  shows "progress \<sigma> P' (project (Until \<phi>' I \<psi>')) j = progress \<sigma> P (project (Until \<phi> I \<psi>)) j"
  unfolding project.simps by (rule progress_Until_cong) (use assms in auto)

text \<open>With 0 in the interval, the progress of the right operand, which is not delayed, bounds that of
  the operator.\<close>

lemma progress_strict_since:
  assumes "a \<le> j" "progress \<sigma> P (project \<phi>) j = a" "progress \<sigma> P (project \<psi>) j = min (a - 1) c"
  shows "progress \<sigma> P (project (strict_since \<phi> I \<psi>)) j = min a (Suc c)"
  using assms by (auto simp: strict_since_def Let_def min_def)

lemma progress_guard: "progress \<sigma> P (project \<phi>) j \<le> progress \<sigma> P (project (guard sh V \<phi>)) j"
  by (induction V \<phi> rule: guard.induct[where sh=sh]) (auto simp: min_le_iff_disj)

text \<open>The two operands that a split shares.\<close>

lemma progress_share2:
  fixes \<alpha> \<beta> \<gamma> :: "'t Rewriting.formula"
  defines "q \<equiv> frz_name [\<alpha>, \<beta>, \<gamma>]"
  defines "a \<equiv> frz_atom q (nfv \<alpha>)"
  defines "q' \<equiv> frz_name [a, \<beta>, \<gamma>]"
  defines "b \<equiv> frz_atom q' (nfv \<beta>) :: 't Rewriting.formula"
  assumes P: "pred_mapping (\<lambda>x. x \<le> j) P"
    and \<alpha>': "progress \<sigma> P (project \<alpha>') j = progress \<sigma> P (project \<alpha>) j"
    and \<beta>': "\<And>P. pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow> progress \<sigma> P (project \<beta>') j = progress \<sigma> P (project \<beta>) j"
    and n: "nfv \<alpha>' = nfv \<alpha>" "nfv \<beta>' = nfv \<beta>"
    and \<psi>: "\<And>Q. pred_mapping (\<lambda>x. x \<le> j) Q \<Longrightarrow> progress \<sigma> Q (project a) j = progress \<sigma> P (project \<alpha>) j \<Longrightarrow>
      progress \<sigma> Q (project b) j = progress \<sigma> P (project \<beta>) j \<Longrightarrow>
      progress \<sigma> Q (project \<gamma>) j = progress \<sigma> P (project \<gamma>) j \<Longrightarrow> progress \<sigma> Q (project \<psi>) j = c"
  shows "progress \<sigma> P (project (Let q \<alpha>' (Let q' \<beta>' \<psi>))) j = c"
proof -
  let ?P = "P((q, nfv \<alpha>) \<mapsto> progress \<sigma> P (project \<alpha>) j)"
  let ?Q = "?P((q', nfv \<beta>) \<mapsto> progress \<sigma> P (project \<beta>) j)"
  have q: "(q, n) \<notin> preds (project \<beta>)" "(q, n) \<notin> preds (project \<gamma>)" for n
    by (simp_all add: q_def frz_name_fresh)
  have q': "(q', n) \<notin> preds (project a)" "(q', n) \<notin> preds (project \<gamma>)" for n
    unfolding q'_def by (rule frz_name_fresh, simp)+
  have P': "pred_mapping (\<lambda>x. x \<le> j) ?P" "pred_mapping (\<lambda>x. x \<le> j) ?Q"
    using P by (simp_all add: progress_le_gen[OF P])
  have "progress \<sigma> ?Q (project \<psi>) j = c"
  proof (rule \<psi>[OF P'(2)])
    show "progress \<sigma> ?Q (project a) j = progress \<sigma> P (project \<alpha>) j"
      using q' by (simp del: fun_upd_apply) (simp add: a_def progress_frz_atom)
  qed (use q q' in \<open>simp_all add: b_def progress_share_atom progress_frz_atom del: fun_upd_apply\<close>, simp_all)
  then show ?thesis
    using q by (simp add: \<alpha>' \<beta>'[OF P'(1)] n nfv_project del: fun_upd_apply)
qed

lemma progress_rewrite:
  "pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow>
   progress \<sigma> P (project (rewrite sh \<phi> t)) j = progress \<sigma> P (project \<phi>) j"
proof (induction \<phi> t arbitrary: P rule: rewrite.induct[where sh=sh])
  case (1 \<alpha> \<beta> \<gamma> t)
  note P = "1.prems"
  let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
  let ?P = "P((?q, nfv \<alpha>) \<mapsto> progress \<sigma> P (project \<alpha>) j)"
  have P': "pred_mapping (\<lambda>x. x \<le> j) ?P"
    using P progress_le_gen[OF P] by simp
  consider (share) "prop_cond sh \<alpha> (Or \<beta> \<gamma>)" "shareable sh \<alpha>"
    | (other) "prop_cond sh \<alpha> (Or \<beta> \<gamma>) \<longrightarrow> \<not> shareable sh \<alpha>"
    by blast
  then show ?case
  proof cases
    case share
    have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) j =
      min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<beta>) j)"
      by (subst "1.IH"(2)[OF share refl refl P']) (simp add: progress_share_atom frz_name_fresh min.commute)
    have h2: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)) j =
      min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<gamma>) j)"
      by (subst "1.IH"(3)[OF share refl refl P']) (simp add: progress_share_atom frz_name_fresh min.commute)
    show ?thesis
      using share "1.IH"(1)[OF share refl refl P]
      by (simp add: Let_def nfv_project h1 h2 min.commute min.left_commute)
  next
    case other
    with "1.IH"(4-) P show ?thesis
      by (auto simp: Let_def)
  qed
next
  case (2 \<alpha> \<beta> I \<gamma> t)
  note P = "2.prems"
  show ?case
  proof (cases "(prop_cond sh \<alpha> \<beta> \<or> prop_cond sh \<alpha> \<gamma>) \<and> frz_ok sh \<alpha> (Release \<beta> I \<gamma>)")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
    let ?P = "P((?q, nfv \<alpha>) \<mapsto> j)"
    have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
      by (rule progress_frz_ih[OF P _ "2.IH"(2)[OF True refl refl refl]]) (simp add: frz_name_fresh)
    have h2: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)) j = progress \<sigma> P (project \<gamma>) j"
      by (rule progress_frz_ih[OF P _ "2.IH"(3)[OF True refl refl refl]]) (simp add: frz_name_fresh)
    have eq: "rewrite sh (And \<alpha> (Release \<beta> I \<gamma>)) t = Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>))
      (Release (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)))"
      using True by (simp add: Let_def)
    have "progress \<sigma> P (project (rewrite sh (And \<alpha> (Release \<beta> I \<gamma>)) t)) j =
      min (progress \<sigma> P (project (rewrite sh \<alpha> Same)) j) (progress \<sigma> ?P (Formula.Release
        (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) I (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same))) j)"
      unfolding eq by (subst progress_frz_and_rw[OF P]) (simp_all add: frz_name_fresh)
    also have "\<dots> = progress \<sigma> P (project (And \<alpha> (Release \<beta> I \<gamma>))) j"
      using progress_Release_cong[OF h1 h2, of I] "2.IH"(1)[OF True P] by simp
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Release \<beta> I \<gamma>)) t = (if \<not> mem I 0 \<and> is_FF \<beta>
      then rel_ff sh (rewrite sh \<alpha> Same) (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same)
      else conj_ord (rewrite sh \<alpha> Same) (Release (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same)))"
      by (auto simp: Let_def)
    show ?thesis
      unfolding eq using "2.IH"(4)[OF False P] "2.IH"(5)[OF False refl P] "2.IH"(6)[OF False refl refl P]
      by (simp add: min.commute min.left_commute)
  qed
next
  case (3 \<alpha> \<beta> I \<gamma> t)
  note P = "3.prems"
  show ?case
  proof (cases "(prop_cond sh \<alpha> \<beta> \<or> prop_cond sh \<alpha> \<gamma>) \<and> frz_ok sh \<alpha> (trig0 sh \<beta> I \<gamma>)")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
    let ?P = "P((?q, nfv \<alpha>) \<mapsto> j)"
    have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
      by (rule progress_frz_ih[OF P _ "3.IH"(2)[OF True refl refl refl]]) (simp add: frz_name_fresh)
    have h2: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)) j = progress \<sigma> P (project \<gamma>) j"
      by (rule progress_frz_ih[OF P _ "3.IH"(3)[OF True refl refl refl]]) (simp add: frz_name_fresh)
    have eq: "rewrite sh (And \<alpha> (Trigger \<beta> I \<gamma>)) t = Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>))
      (trig0 sh (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)))"
      using True by (simp add: Let_def)
    have "progress \<sigma> P (project (rewrite sh (And \<alpha> (Trigger \<beta> I \<gamma>)) t)) j =
      min (progress \<sigma> P (project (rewrite sh \<alpha> Same)) j) (progress \<sigma> ?P (Formula.Trigger
        (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) I (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same))) j)"
      unfolding eq by (subst progress_frz_and_rw[OF P]) (simp_all add: frz_name_fresh)
    also have "\<dots> = progress \<sigma> P (project (And \<alpha> (Trigger \<beta> I \<gamma>))) j"
      using h1 h2 "3.IH"(1)[OF True P] by simp
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Trigger \<beta> I \<gamma>)) t = (if \<not> mem I 0 \<and> is_FF \<beta>
      then trig_ff sh (rewrite sh \<alpha> Same) (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same)
      else conj_ord (rewrite sh \<alpha> Same) (trig0 sh (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same)))"
      by (auto simp: Let_def)
    show ?thesis
      unfolding eq using "3.IH"(4)[OF False P] "3.IH"(5)[OF False refl P] "3.IH"(6)[OF False refl refl P]
      by (simp add: min.commute min.left_commute)
  qed
next
  case (4 \<alpha> k \<beta> t)
  then show ?case
    by (cases "prop_cond sh \<alpha> \<beta>") (auto simp: project_shift[symmetric])
next
  case (5 \<alpha> \<beta> t)
  note P = "5.prems"
  let ?q = "frz_name [\<alpha>, \<beta>]"
  let ?P = "P((?q, nfv \<alpha>) \<mapsto> progress \<sigma> P (project \<alpha>) j)"
  have P': "pred_mapping (\<lambda>x. x \<le> j) ?P"
    using P progress_le_gen[OF P] by simp
  consider (share) "prop_cond sh \<alpha> \<beta>" "shareable sh \<alpha>"
    | (other) "prop_cond sh \<alpha> \<beta> \<longrightarrow> \<not> shareable sh \<alpha>"
    by blast
  then show ?case
  proof cases
    case share
    have h: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) j =
      min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<beta>) j)"
      by (subst "5.IH"(2)[OF share refl refl P']) (simp add: progress_share_atom frz_name_fresh min.commute)
    show ?thesis
      using share "5.IH"(1)[OF share refl refl P]
      by (simp add: Let_def nfv_project progress_share_atom h)
  next
    case other
    with "5.IH"(3-) P show ?thesis
      by (auto simp: Let_def)
  qed
next
  case (6 \<alpha> \<beta> I \<gamma> t)
  note P = "6.prems"
  show ?case
  proof (cases "prop_cond sh \<alpha> (Since \<beta> I \<gamma>) \<and> frz_ok sh \<alpha> (Since \<beta> I \<gamma>)")
    case c: True
    show ?thesis
    proof (cases "split_0 sh False \<beta> I \<gamma>")
      case split: True
      then have mem: "mem I 0"
        by (simp add: split_0_def)
      note IH = "6.IH"(2,3,4)[OF c refl refl refl split refl refl]
      show ?thesis
        unfolding rewrite.simps(6) Let_def if_P[OF c] if_P[OF split]
      proof (rule progress_share2[OF P "6.IH"(1)[OF c P]], goal_cases)
        case (4 Q)
        note Q = 4
        let ?a = "frz_atom (frz_name [\<alpha>, \<beta>, \<gamma>]) (nfv \<alpha>)"
        let ?b = "frz_atom (frz_name [?a, \<beta>, \<gamma>]) (nfv \<beta>)"
        have "progress \<sigma> Q (project (strict_since ?b I (rewrite sh (And (Next all ?b) \<gamma>) Same))) j =
          min (progress \<sigma> P (project \<beta>) j) (Suc (progress \<sigma> P (project \<gamma>) j))"
          by (rule progress_strict_since[OF progress_le_gen[OF P] Q(3)]) (simp add: IH(3)[OF Q(1)] Q(3,4))
        with mem show ?case
          by (auto simp: IH(2)[OF Q(1)] Q)
      qed (simp_all add: IH(1))
    next
      case freeze: False
      let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
      let ?P = "P((?q, nfv \<alpha>) \<mapsto> j)"
      let ?\<beta>' = "if needs sh \<alpha> \<beta> then rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same else rewrite sh \<beta> Same"
      have fresh: "(?q, nfv \<alpha>) \<notin> preds (project \<beta>)"
        by (simp add: frz_name_fresh)
      have h1: "progress \<sigma> ?P (project ?\<beta>') j = progress \<sigma> P (project \<beta>) j"
      proof (cases "needs sh \<alpha> \<beta>")
        case True
        show ?thesis
          by (simp only: True if_True) (rule progress_frz_ih[OF P fresh "6.IH"(5)[OF c refl refl refl freeze True]])
      next
        case False
        have "pred_mapping (\<lambda>x. x \<le> j) ?P"
          using P by simp
        from "6.IH"(6)[OF c refl refl refl freeze False this] show ?thesis
          using False fresh by (simp del: fun_upd_apply)
      qed
      have h2: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)) j = progress \<sigma> P (project \<gamma>) j"
        by (rule progress_frz_ih[OF P _ "6.IH"(7)[OF c refl refl refl freeze]]) (simp add: frz_name_fresh)
      have eq: "rewrite sh (And \<alpha> (Since \<beta> I \<gamma>)) t = Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>))
        (Since ?\<beta>' I (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)))"
        using c freeze by (simp add: Let_def)
      have "progress \<sigma> P (project (rewrite sh (And \<alpha> (Since \<beta> I \<gamma>)) t)) j =
        min (progress \<sigma> P (project (rewrite sh \<alpha> Same)) j) (progress \<sigma> ?P (Formula.Since
          (project ?\<beta>') I (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same))) j)"
        unfolding eq by (subst progress_frz_and_rw[OF P]) (simp_all add: frz_name_fresh)
      also have "\<dots> = progress \<sigma> P (project (And \<alpha> (Since \<beta> I \<gamma>))) j"
        using h1 h2 "6.IH"(1)[OF c P] by simp
      finally show ?thesis .
    qed
  next
    case False
    then show ?thesis
      using "6.IH"(8)[OF False P] "6.IH"(9)[OF False P] by auto
  qed
next
  case (7 \<alpha> \<beta> I \<gamma> t)
  note P = "7.prems"
  show ?case
  proof (cases "prop_cond sh \<alpha> (Until \<beta> I \<gamma>) \<and> frz_ok sh \<alpha> (Until \<beta> I \<gamma>)")
    case c: True
    show ?thesis
    proof (cases "split_0 sh True \<beta> I \<gamma>")
      case split: True
      then have mem: "mem I 0"
        by (simp add: split_0_def)
      note IH = "7.IH"(2,3,4)[OF c refl refl refl split refl refl]
      show ?thesis
        unfolding rewrite.simps(7) Let_def if_P[OF c] if_P[OF split]
      proof (rule progress_share2[OF P "7.IH"(1)[OF c P]], goal_cases)
        case (4 Q)
        note Q = 4
        let ?a = "frz_atom (frz_name [\<alpha>, \<beta>, \<gamma>]) (nfv \<alpha>)"
        let ?b = "frz_atom (frz_name [?a, \<beta>, \<gamma>]) (nfv \<beta>)"
        have "progress \<sigma> Q (project (Until ?b I (rewrite sh (And (Prev all ?b) \<gamma>) Same))) j =
          progress \<sigma> P (project (Until \<beta> I \<gamma>)) j"
          by (rule progress_Until_right[OF progress_le_gen[OF P] Q(3) order_refl refl])
            (simp add: IH(3)[OF Q(1)] Q(3,4))
        with mem show ?case
          using progress_Until_le[of \<sigma> P "project \<beta>" I "project \<gamma>" j]
          by (auto simp: IH(2)[OF Q(1)] Q simp del: progress.simps(17))
      qed (simp_all add: IH(1))
    next
      case freeze: False
      let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
      let ?P = "P((?q, nfv \<alpha>) \<mapsto> j)"
      let ?\<beta>' = "if needs sh \<alpha> \<beta> then rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same else rewrite sh \<beta> Same"
      have fresh: "(?q, nfv \<alpha>) \<notin> preds (project \<beta>)"
        by (simp add: frz_name_fresh)
      have h1: "progress \<sigma> ?P (project ?\<beta>') j = progress \<sigma> P (project \<beta>) j"
      proof (cases "needs sh \<alpha> \<beta>")
        case True
        show ?thesis
          by (simp only: True if_True) (rule progress_frz_ih[OF P fresh "7.IH"(5)[OF c refl refl refl freeze True]])
      next
        case False
        have "pred_mapping (\<lambda>x. x \<le> j) ?P"
          using P by simp
        from "7.IH"(6)[OF c refl refl refl freeze False this] show ?thesis
          using False fresh by (simp del: fun_upd_apply)
      qed
      have h2: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)) j = progress \<sigma> P (project \<gamma>) j"
        by (rule progress_frz_ih[OF P _ "7.IH"(7)[OF c refl refl refl freeze]]) (simp add: frz_name_fresh)
      have eq: "rewrite sh (And \<alpha> (Until \<beta> I \<gamma>)) t = Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>))
        (Until ?\<beta>' I (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)))"
        using c freeze by (simp add: Let_def)
      have "progress \<sigma> P (project (rewrite sh (And \<alpha> (Until \<beta> I \<gamma>)) t)) j =
        min (progress \<sigma> P (project (rewrite sh \<alpha> Same)) j) (progress \<sigma> ?P (Formula.Until
          (project ?\<beta>') I (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same))) j)"
        unfolding eq by (subst progress_frz_and_rw[OF P]) (simp_all add: frz_name_fresh)
      also have "\<dots> = progress \<sigma> P (project (And \<alpha> (Until \<beta> I \<gamma>))) j"
        using h1 h2 "7.IH"(1)[OF c P] by simp
      finally show ?thesis .
    qed
  next
    case False
    then show ?thesis
      using "7.IH"(8)[OF False P] "7.IH"(9)[OF False P] by auto
  qed
next
  case (8 \<alpha> I \<beta> t)
  note P = "8.prems"
  show ?case
  proof (cases "prop_cond sh \<alpha> \<beta> \<and> frz_ok sh \<alpha> (Once I \<beta>)")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>]"
    let ?P = "P((?q, nfv \<alpha>) \<mapsto> j)"
    have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
      by (rule progress_frz_ih[OF P _ "8.IH"(2)[OF True refl refl refl]]) (simp add: frz_name_fresh)
    have eq: "rewrite sh (And \<alpha> (Once I \<beta>)) t = Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>))
      (Once I (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)))"
      using True by (simp add: Let_def)
    have "progress \<sigma> P (project (rewrite sh (And \<alpha> (Once I \<beta>)) t)) j =
      min (progress \<sigma> P (project (rewrite sh \<alpha> Same)) j) (progress \<sigma> ?P (once I
        (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same))) j)"
      unfolding eq by (subst progress_frz_and_rw[OF P]) (simp_all add: frz_name_fresh)
    also have "\<dots> = progress \<sigma> P (project (And \<alpha> (Once I \<beta>))) j"
      using h1 "8.IH"(1)[OF True P] by (simp add: once_def)
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Once I \<beta>)) t = conj_ord (rewrite sh \<alpha> Same) (Once I (rewrite sh \<beta> Same))"
      by (auto simp: Let_def)
    show ?thesis
      unfolding eq using "8.IH"(3)[OF False P] "8.IH"(4)[OF False refl P]
      by (simp add: once_def)
  qed
next
  case (9 \<alpha> I \<beta> t)
  note P = "9.prems"
  show ?case
  proof (cases "prop_cond sh \<alpha> \<beta> \<and> frz_ok sh \<alpha> (Eventually I \<beta>)")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>]"
    let ?P = "P((?q, nfv \<alpha>) \<mapsto> j)"
    have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
      by (rule progress_frz_ih[OF P _ "9.IH"(2)[OF True refl refl refl]]) (simp add: frz_name_fresh)
    have eq: "rewrite sh (And \<alpha> (Eventually I \<beta>)) t = Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>))
      (Eventually I (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)))"
      using True by (simp add: Let_def)
    have "progress \<sigma> P (project (rewrite sh (And \<alpha> (Eventually I \<beta>)) t)) j =
      min (progress \<sigma> P (project (rewrite sh \<alpha> Same)) j) (progress \<sigma> ?P (Formula.eventually I
        (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same))) j)"
      unfolding eq by (subst progress_frz_and_rw[OF P]) (simp_all add: frz_name_fresh)
    also have "\<dots> = progress \<sigma> P (project (And \<alpha> (Eventually I \<beta>))) j"
      using h1 "9.IH"(1)[OF True P] by (simp add: eventually_def)
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Eventually I \<beta>)) t = conj_ord (rewrite sh \<alpha> Same) (Eventually I (rewrite sh \<beta> Same))"
      by (auto simp: Let_def)
    show ?thesis
      unfolding eq using "9.IH"(3)[OF False P] "9.IH"(4)[OF False refl P]
      by (simp add: eventually_def)
  qed
next
  case (10 \<alpha> I \<beta> t)
  note P = "10.prems"
  show ?case
  proof (cases "prop_cond sh \<alpha> \<beta> \<and> frz_ok sh \<alpha> (Historically I \<beta>)")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>]"
    let ?P = "P((?q, nfv \<alpha>) \<mapsto> j)"
    have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
      by (rule progress_frz_ih[OF P _ "10.IH"(2)[OF True refl refl refl]]) (simp add: frz_name_fresh)
    have eq: "rewrite sh (And \<alpha> (Historically I \<beta>)) t = Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>))
      (Historically I (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)))"
      using True by (simp add: Let_def)
    have "progress \<sigma> P (project (rewrite sh (And \<alpha> (Historically I \<beta>)) t)) j =
      min (progress \<sigma> P (project (rewrite sh \<alpha> Same)) j) (progress \<sigma> ?P (historically I
        (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same))) j)"
      unfolding eq by (subst progress_frz_and_rw[OF P]) (simp_all add: frz_name_fresh)
    also have "\<dots> = progress \<sigma> P (project (And \<alpha> (Historically I \<beta>))) j"
      using h1 "10.IH"(1)[OF True P] by (simp add: historically_def once_def)
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Historically I \<beta>)) t = conj_ord (rewrite sh \<alpha> Same) (Historically I (rewrite sh \<beta> Same))"
      by (auto simp: Let_def)
    show ?thesis
      unfolding eq using "10.IH"(3)[OF False P] "10.IH"(4)[OF False refl P]
      by (simp add: historically_def once_def)
  qed
next
  case (11 \<alpha> I \<beta> t)
  note P = "11.prems"
  show ?case
  proof (cases "prop_cond sh \<alpha> \<beta> \<and> frz_ok sh \<alpha> (Always I \<beta>)")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>]"
    let ?P = "P((?q, nfv \<alpha>) \<mapsto> j)"
    have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
      by (rule progress_frz_ih[OF P _ "11.IH"(2)[OF True refl refl refl]]) (simp add: frz_name_fresh)
    have eq: "rewrite sh (And \<alpha> (Always I \<beta>)) t = Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>))
      (Always I (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)))"
      using True by (simp add: Let_def)
    have "progress \<sigma> P (project (rewrite sh (And \<alpha> (Always I \<beta>)) t)) j =
      min (progress \<sigma> P (project (rewrite sh \<alpha> Same)) j) (progress \<sigma> ?P (always I
        (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same))) j)"
      unfolding eq by (subst progress_frz_and_rw[OF P]) (simp_all add: frz_name_fresh)
    also have "\<dots> = progress \<sigma> P (project (And \<alpha> (Always I \<beta>))) j"
      using h1 "11.IH"(1)[OF True P] by (simp add: always_def eventually_def)
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Always I \<beta>)) t = conj_ord (rewrite sh \<alpha> Same) (Always I (rewrite sh \<beta> Same))"
      by (auto simp: Let_def)
    show ?thesis
      unfolding eq using "11.IH"(3)[OF False P] "11.IH"(4)[OF False refl P]
      by (simp add: always_def eventually_def)
  qed
next
  case (12 \<alpha> I \<beta> t)
  from "12.IH"(1-4)[OF _ "12.prems"] "12.IH"(5)[OF _ refl "12.prems"] show ?case
    by (cases "prop_cond sh \<alpha> \<beta>") auto
next
  case (13 \<alpha> I \<beta> t)
  from "13.IH"(1-4)[OF _ "13.prems"] "13.IH"(5)[OF _ refl "13.prems"] show ?case
    using progress_le_gen[OF "13.prems", of \<sigma> "project \<alpha>"] progress_le_gen[OF "13.prems", of \<sigma> "project \<beta>"]
    by (cases "prop_cond sh \<alpha> \<beta>") (auto simp: min_def not_le less_Suc_eq)
next
  case (14 \<phi> I \<psi> t)
  note P = "14.prems"
  let ?q = "frz_name [\<phi>, \<psi>]"
  let ?\<chi> = "Since \<phi> I \<psi>"
  let ?a = "progress \<sigma> P (project \<phi>) j" and ?b = "progress \<sigma> P (project \<psi>) j"
  have le: "?a \<le> j" "?b \<le> j"
    by (rule progress_le_gen[OF P])+
  consider (r_share) "right_push sh ?\<chi> I \<phi> \<psi>" "shareable sh \<phi>"
    | (r_copy) "right_push sh ?\<chi> I \<phi> \<psi>" "\<not> shareable sh \<phi>"
    | (l_share) "\<not> right_push sh ?\<chi> I \<phi> \<psi>" "left_push sh \<phi> I \<psi>" "shareable sh \<psi>"
    | (l_copy) "\<not> right_push sh ?\<chi> I \<phi> \<psi>" "left_push sh \<phi> I \<psi>" "\<not> shareable sh \<psi>"
    | (none) "\<not> right_push sh ?\<chi> I \<phi> \<psi>" "\<not> left_push sh \<phi> I \<psi>"
    by blast
  then show ?case
  proof cases
    case r_share
    let ?P = "P((?q, nfv \<phi>) \<mapsto> ?a)" and ?g = "frz_atom ?q (nfv \<phi>)"
    have "progress \<sigma> P (project (rewrite sh ?\<chi> t)) j =
      progress \<sigma> ?P (project (Since ?g I (rewrite sh (And (Next all ?g) \<psi>) Same))) j"
      using r_share "14.IH"(1)[OF r_share refl refl P] by (simp add: rewrite.simps(14) Let_def nfv_project)
    also have "\<dots> = progress \<sigma> P (project ?\<chi>) j"
      by (rule progress_Since_right) (use "14.IH"(2)[OF r_share refl refl, of ?P] r_share P le in
        \<open>simp_all add: right_push_def progress_share_atom frz_name_fresh del: fun_upd_apply\<close>)
    finally show ?thesis .
  next
    case r_copy
    have "progress \<sigma> P (project (Since (rewrite sh \<phi> Same) I
        (rewrite sh (And (Next all (guard sh (rr sh True \<phi> - rr sh True \<psi>) \<phi>)) \<psi>) Same))) j = progress \<sigma> P (project ?\<chi>) j"
      by (rule progress_Since_right) (use "14.IH"(3)[OF r_copy P] "14.IH"(4)[OF r_copy P] r_copy(1) le progress_guard in
        \<open>simp_all add: right_push_def\<close>)
    then show ?thesis
      using r_copy by (simp add: rewrite.simps(14))
  next
    case l_share
    let ?P = "P((?q, nfv \<psi>) \<mapsto> ?b)"
    have "progress \<sigma> ?P (project (rewrite sh (And (Once (init_ivl I) (frz_atom ?q (nfv \<psi>))) \<phi>) Same)) j = min ?b ?a"
      by (subst "14.IH"(6)[OF l_share refl refl])
        (use P le in \<open>simp_all add: once_def progress_share_atom frz_name_fresh del: fun_upd_apply\<close>)
    then show ?thesis
      using l_share "14.IH"(5)[OF l_share refl refl P]
      by (simp add: rewrite.simps(14) Let_def nfv_project left_push_def progress_share_atom)
  next
    case l_copy
    have "?b \<le> progress \<sigma> P (project (guard sh (rr sh True \<psi> - rr sh True \<phi>) \<psi>)) j"
      by (rule progress_guard)
    then show ?thesis
      using l_copy "14.IH"(7)[OF l_copy P] "14.IH"(8)[OF l_copy P] le
      by (auto simp: rewrite.simps(14) left_push_def once_def min_def)
  next
    case none
    then show ?thesis
      using "14.IH"(9)[OF none P] "14.IH"(10)[OF none P] by (simp add: rewrite.simps(14))
  qed
next
  case (15 \<phi> I \<psi> t)
  note P = "15.prems"
  let ?q = "frz_name [\<phi>, \<psi>]"
  let ?\<chi> = "Until \<phi> I \<psi>"
  let ?a = "progress \<sigma> P (project \<phi>) j" and ?b = "progress \<sigma> P (project \<psi>) j"
  have le: "?a \<le> j" "?b \<le> j"
    by (rule progress_le_gen[OF P])+
  consider (r_share) "right_push sh ?\<chi> I \<phi> \<psi>" "shareable sh \<phi>"
    | (r_copy) "right_push sh ?\<chi> I \<phi> \<psi>" "\<not> shareable sh \<phi>"
    | (none) "\<not> right_push sh ?\<chi> I \<phi> \<psi>"
    by blast
  then show ?case
  proof cases
    case r_share
    let ?P = "P((?q, nfv \<phi>) \<mapsto> ?a)" and ?g = "frz_atom ?q (nfv \<phi>)"
    have "progress \<sigma> P (project (rewrite sh ?\<chi> t)) j =
      progress \<sigma> ?P (project (Until ?g I (rewrite sh (And (Prev all ?g) \<psi>) Same))) j"
      using r_share "15.IH"(1)[OF r_share refl refl P] by (simp add: rewrite.simps(15) Let_def nfv_project)
    also have "\<dots> = progress \<sigma> P (project ?\<chi>) j"
      by (rule progress_Until_right) (use "15.IH"(2)[OF r_share refl refl, of ?P] r_share P le in
        \<open>simp_all add: right_push_def progress_share_atom frz_name_fresh del: fun_upd_apply\<close>)
    finally show ?thesis .
  next
    case r_copy
    have "progress \<sigma> P (project (Until (rewrite sh \<phi> Same) I
        (rewrite sh (And (Prev all (guard sh (rr sh True \<phi> - rr sh True \<psi>) \<phi>)) \<psi>) Same))) j = progress \<sigma> P (project ?\<chi>) j"
      by (rule progress_Until_right) (use "15.IH"(3)[OF r_copy P] "15.IH"(4)[OF r_copy P] r_copy(1) le progress_guard in
        \<open>simp_all add: right_push_def\<close>)
    then show ?thesis
      using r_copy by (simp add: rewrite.simps(15))
  next
    case none
    then show ?thesis
      using "15.IH"(5)[OF none P] "15.IH"(6)[OF none P] by (simp add: rewrite.simps(15))
  qed
next
  case (24 \<phi> I \<psi> t)
  then show ?case
    using "24.IH"(1)[OF "24.prems"] "24.IH"(2)[OF "24.prems"]
    by simp
next
  case (34 p \<phi> \<psi> t)
  show ?case
    unfolding rewrite.simps project.simps
    by (rule progress_binder_cong(1)[OF _ _ _ "34.prems"])
      (use "34.IH" in \<open>auto simp: nfv_project\<close>)
next
  case (35 p \<phi> \<psi> t)
  show ?case
    unfolding rewrite.simps project.simps
    by (rule progress_binder_cong(2)[OF _ _ _ "35.prems"])
      (use "35.IH" in \<open>auto simp: nfv_project\<close>)
next
  case (36 p \<phi> \<psi> t)
  show ?case
    unfolding rewrite.simps project.simps
    by (rule progress_binder_cong(3)[OF _ _ _ "36.prems"])
      (use "36.IH" in \<open>auto simp: nfv_project\<close>)
next
  case (37 p \<phi> \<psi> t)
  show ?case
    unfolding rewrite.simps project.simps
    by (rule progress_binder_cong(4)[OF _ _ _ "37.prems"])
      (use "37.IH" in \<open>auto simp: nfv_project\<close>)
qed (auto simp: once_def always_def eventually_def historically_def
    progress_regex_def regex.set_map image_image min.commute)

lemma progress_rrewrite: "pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow> progress \<sigma> P (rrewrite sh \<phi>) j = progress \<sigma> P \<phi> j"
  by (simp add: rrewrite_def progress_rewrite project_embed)


subsection \<open> Order of conjuncts \<close>

lemma Min_insert_min: "finite A \<Longrightarrow> Min (insert (min x y) A) = Min (insert x (insert y A))"
  by (cases "A = {}") (simp_all add: min.assoc)

lemma foldl_And_progress: "progress \<sigma> P (foldl Formula.And \<phi> \<phi>s) j =
    Min (insert (progress \<sigma> P \<phi> j) ((\<lambda>\<psi>. progress \<sigma> P \<psi> j) ` set \<phi>s))"
  by (induction \<phi>s arbitrary: \<phi>) (simp_all add: Min_insert_min)

lemma conj_list_progress:
  "\<phi>s \<noteq> [] \<Longrightarrow> progress \<sigma> P (conj_list \<phi>s) j = Min ((\<lambda>\<phi>. progress \<sigma> P \<phi> j) ` set \<phi>s)"
  by (cases \<phi>s) (simp_all add: conj_list_def foldl_And_progress)

lemma conjuncts_nonempty[simp]: "conjuncts \<phi> \<noteq> []"
  by (induction \<phi> rule: conjuncts.induct) simp_all

lemma conjuncts_progress:
  "Min ((\<lambda>\<chi>. progress \<sigma> P \<chi> j) ` set (conjuncts \<phi>)) = progress \<sigma> P \<phi> j"
  by (induction \<phi> rule: conjuncts.induct) (simp_all add: image_Un Min.union)

lemma progress_order_conjuncts[simp]: "progress \<sigma> P (order_conjuncts \<phi>) j = progress \<sigma> P \<phi> j"
proof (induction \<phi> arbitrary: P j rule: order_conjuncts.induct)
  case (1 \<phi> \<psi>)
  have "set (sched_conjuncts (map order_conjuncts (conjuncts (Formula.And \<phi> \<psi>)))) \<noteq> {}"
    by (simp del: conjuncts.simps)
  then have ne: "sched_conjuncts (map order_conjuncts (conjuncts (Formula.And \<phi> \<psi>))) \<noteq> []"
    by (simp only: set_empty not_False_eq_True)
  have "(\<lambda>\<chi>. progress \<sigma> P \<chi> j) ` order_conjuncts ` set (conjuncts (Formula.And \<phi> \<psi>)) =
      (\<lambda>\<chi>. progress \<sigma> P \<chi> j) ` set (conjuncts (Formula.And \<phi> \<psi>))"
    unfolding image_image by (rule image_cong[OF refl]) (rule "1.IH")
  then have "progress \<sigma> P (order_conjuncts (Formula.And \<phi> \<psi>)) j =
      Min ((\<lambda>\<chi>. progress \<sigma> P \<chi> j) ` set (conjuncts (Formula.And \<phi> \<psi>)))"
    by (simp del: conjuncts.simps add: conj_list_progress[OF ne])
  then show ?case
    unfolding conjuncts_progress .
next
  case (16 \<phi> I \<psi>)
  then show ?case
    by simp
qed (auto simp: order_conjuncts_nfv letpast_progress_def letrec_progress_def frz_progress_def
    progress_regex_def regex.set_map image_image)

unbundle MFODL_no_notation

(*<*)
end
(*>*)
