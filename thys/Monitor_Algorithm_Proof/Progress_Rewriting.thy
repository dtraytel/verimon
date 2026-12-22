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

lemma progress_dual_since: "progress \<sigma> P (dual_since \<phi>) j = progress \<sigma> P \<phi> j"
  by (induction \<phi> arbitrary: P j rule: dual_since.induct)
    (auto simp: dual_since_nfv letpast_progress_def letrec_progress_def frz_progress_def progress_regex_def regex.set_map image_image)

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
      progress \<sigma> (P((q, n) \<mapsto> j)) (project (fix_r (And (frz_atom q n) \<beta>) Same)) j"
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

text \<open>An operand bound outside a freeze (@{const bind_out}) has the progress of the operand under every
progress of the frozen predicate, and the rest of the body does not mention the bound predicate.\<close>

lemma progress_bind_out:
  assumes P: "pred_mapping (\<lambda>x. x \<le> j) P"
    and F: "\<And>P' y. pred_mapping (\<lambda>x. x \<le> j) P' \<Longrightarrow>
      (\<And>z. progress \<sigma> (P'((q, m) \<mapsto> z)) (project y) j = progress \<sigma> (P((q, m) \<mapsto> z)) (project \<chi>) j) \<Longrightarrow>
      (\<And>\<phi>. (\<And>n. (frz_name \<phi>s, n) \<notin> preds (project \<phi>)) \<Longrightarrow>
        progress \<sigma> P' (project \<phi>) j = progress \<sigma> P (project \<phi>) j) \<Longrightarrow>
      progress \<sigma> P' (project (F y)) j = S"
    and \<chi>: "(q, m) \<notin> preds (project \<chi>)" and neq: "frz_name \<phi>s \<noteq> q"
  shows "progress \<sigma> P (project (bind_out \<phi>s \<chi> F)) j = S"
proof (rule bind_out_cases)
  let ?p = "(frz_name \<phi>s, nfv (op_def \<chi>))"
  let ?a = "op_use \<chi> (frz_atom (frz_name \<phi>s) (nfv (op_def \<chi>)))"
  let ?P = "P(?p \<mapsto> progress \<sigma> P (project (op_def \<chi>)) j)"
  have a: "progress \<sigma> ?P (project ?a) j = progress \<sigma> P (project \<chi>) j"
    by (cases \<chi> rule: op_cases) (simp_all add: frz_atom_def)
  have q: "(q, m) \<notin> preds (project ?a)"
    using neq by (cases \<chi> rule: op_cases) simp_all
  have "progress \<sigma> ?P (project (F ?a)) j = S"
    by (rule F) (use P progress_le_gen[OF P] in \<open>simp_all add: a \<chi> q\<close>)
  then show "progress \<sigma> P (project (Let (frz_name \<phi>s) (op_def \<chi>) (F ?a))) j = S"
    by (simp add: nfv_project)
qed (rule F; simp add: P)

lemma progress_rewrite:
  fixes \<phi> :: "'b formula"
  shows "pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow>
   progress \<sigma> P (project (rewrite sh \<phi> t)) j = progress \<sigma> P (project (fix_r \<phi> t)) j"
proof (induction \<phi> t arbitrary: P rule: rewrite.induct[where sh=sh])
  case (2 \<alpha> \<beta> I \<gamma> t)
  note P = "2.prems"
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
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
    also have "\<dots> = progress \<sigma> P (project (fix_r (And \<alpha> (Release \<beta> I \<gamma>)) t)) j"
      using progress_Release_cong[OF h1 h2, of I] "2.IH"(1)[OF True P] by simp
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Release \<beta> I \<gamma>)) t = (if \<not> mem I 0 \<and> is_FF \<beta>
      then rel_ff sh (rewrite sh \<alpha> Same) (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same)
      else And (rewrite sh \<alpha> Same) (Release (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same)))"
      by (auto simp: Let_def)
    show ?thesis
      unfolding eq using "2.IH"(4)[OF False P] "2.IH"(5)[OF False refl P] "2.IH"(6)[OF False refl refl P]
      by (simp add: min.commute min.left_commute)
  qed
next
  case (3 \<alpha> \<beta> I \<gamma> t)
  note P = "3.prems"
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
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
    also have "\<dots> = progress \<sigma> P (project (fix_r (And \<alpha> (Trigger \<beta> I \<gamma>)) t)) j"
      using h1 h2 "3.IH"(1)[OF True P] by simp
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Trigger \<beta> I \<gamma>)) t = (if \<not> mem I 0 \<and> is_FF \<beta>
      then trig_ff sh (rewrite sh \<alpha> Same) (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same)
      else if mem I 0 \<and> \<not> safe_formula (project (rewrite sh \<alpha> Same))
      then And (trig0 sh (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same)) (rewrite sh \<alpha> Same)
      else And (rewrite sh \<alpha> Same) (trig0 sh (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same)))"
      by (auto simp: Let_def)
    show ?thesis
      unfolding eq using "3.IH"(4)[OF False P] "3.IH"(5)[OF False refl P] "3.IH"(6)[OF False refl refl P]
      by (simp add: min.commute min.left_commute)
  qed
next
  case (4 \<alpha> k \<beta> t)
  then show ?case
    by (cases "prop_cond \<alpha> \<beta>") (auto simp: project_shift[symmetric])
next
  case (6 \<alpha> \<beta> I \<gamma> t)
  note P = "6.prems"
  let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
  consider (a) "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>"
    | (b) "\<not> (prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)" "prop_cond \<alpha> \<gamma> \<and> frz_ok \<alpha>"
    | (c) "\<not> (prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)" "\<not> (prop_cond \<alpha> \<gamma> \<and> frz_ok \<alpha>)"
    by blast
  then show ?case
  proof cases
    case a
    show ?thesis
      unfolding rewrite_And_Since_frz[OF a]
    proof (rule progress_bind_out[OF P, where q="?q" and m="nfv \<alpha>"])
      fix P' and y :: "'b formula"
      assume P': "pred_mapping (\<lambda>x. x \<le> j) P'"
        and y: "\<And>z. progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> z)) (project y) j =
          progress \<sigma> (P((?q, nfv \<alpha>) \<mapsto> z)) (project (rewrite sh \<gamma> Same)) j"
        and fr: "\<And>\<phi> :: 'b formula. (\<And>n. (frz_name [frz_atom ?q (nfv \<alpha>), \<alpha>, \<beta>, \<gamma>], n) \<notin> preds (project \<phi>)) \<Longrightarrow>
          progress \<sigma> P' (project \<phi>) j = progress \<sigma> P (project \<phi>) j"
      let ?P = "P'((?q, nfv \<alpha>) \<mapsto> j)"
      have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
      proof -
        have "?thesis \<longleftrightarrow> progress \<sigma> P' (project \<beta>) j = progress \<sigma> P (project \<beta>) j"
          by (subst progress_frz_ih[OF P' _ "6.IH"(2)[OF a refl refl refl]]) (simp_all add: frz_name_fresh)
        moreover have "progress \<sigma> P' (project \<beta>) j = progress \<sigma> P (project \<beta>) j"
          by (rule fr) (simp add: frz_name_fresh)
        ultimately show ?thesis
          by (simp add: frz_name_fresh)
      qed
      have h2: "progress \<sigma> ?P (project y) j = progress \<sigma> P (project \<gamma>) j"
        unfolding y using "6.IH"(3)[OF a refl refl refl refl P] by (simp add: frz_name_fresh)
      have h3: "progress \<sigma> P' (project (rewrite sh \<alpha> Same)) j = progress \<sigma> P (project \<alpha>) j"
        by (subst fr) (use "6.IH"(1)[OF a P] in \<open>simp_all add: frz_name_fresh\<close>)
      show "progress \<sigma> P' (project (Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>)) (Since (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I y)))) j =
          progress \<sigma> P (project (fix_r (And \<alpha> (Since \<beta> I \<gamma>)) t)) j"
        by (subst progress_frz_and_rw[OF P']) (simp add: h1 h2 h3)
    qed (simp_all add: frz_name_fresh frz_name_atom_neq)
  next
    case b
    show ?thesis
      unfolding rewrite_And_Since_frz2[OF b]
    proof (rule progress_bind_out[OF P, where q="?q" and m="nfv \<alpha>"])
      fix P' and y :: "'b formula"
      assume P': "pred_mapping (\<lambda>x. x \<le> j) P'"
        and y: "\<And>z. progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> z)) (project y) j =
          progress \<sigma> (P((?q, nfv \<alpha>) \<mapsto> z)) (project (rewrite sh \<beta> Same)) j"
        and fr: "\<And>\<phi> :: 'b formula. (\<And>n. (frz_name [frz_atom ?q (nfv \<alpha>), \<alpha>, \<beta>, \<gamma>], n) \<notin> preds (project \<phi>)) \<Longrightarrow>
          progress \<sigma> P' (project \<phi>) j = progress \<sigma> P (project \<phi>) j"
      let ?P = "P'((?q, nfv \<alpha>) \<mapsto> j)"
      have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)) j = progress \<sigma> P (project \<gamma>) j"
      proof -
        have "?thesis \<longleftrightarrow> progress \<sigma> P' (project \<gamma>) j = progress \<sigma> P (project \<gamma>) j"
          by (subst progress_frz_ih[OF P' _ "6.IH"(6)[OF b refl refl refl refl]]) (simp_all add: frz_name_fresh)
        moreover have "progress \<sigma> P' (project \<gamma>) j = progress \<sigma> P (project \<gamma>) j"
          by (rule fr) (simp add: frz_name_fresh)
        ultimately show ?thesis
          by (simp add: frz_name_fresh)
      qed
      have h2: "progress \<sigma> ?P (project y) j = progress \<sigma> P (project \<beta>) j"
        unfolding y using "6.IH"(5)[OF b refl refl refl P] by (simp add: frz_name_fresh)
      have h3: "progress \<sigma> P' (project (rewrite sh \<alpha> Same)) j = progress \<sigma> P (project \<alpha>) j"
        by (subst fr) (use "6.IH"(4)[OF b P] in \<open>simp_all add: frz_name_fresh\<close>)
      show "progress \<sigma> P' (project (Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>)) (Since y I (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same))))) j =
          progress \<sigma> P (project (fix_r (And \<alpha> (Since \<beta> I \<gamma>)) t)) j"
        by (subst progress_frz_and_rw[OF P']) (simp add: h1 h2 h3)
    qed (simp_all add: frz_name_fresh frz_name_atom_neq)
  next
    case c
    have eq: "rewrite sh (And \<alpha> (Since \<beta> I \<gamma>)) t =
      And (rewrite sh \<alpha> Same) (Since (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same))"
      unfolding rewrite.simps if_not_P[OF c(1)] if_not_P[OF c(2)] Let_def ..
    show ?thesis
      unfolding eq using "6.IH"(7)[OF c P] "6.IH"(8)[OF c refl P] "6.IH"(9)[OF c refl refl P]
      by simp
  qed
next
  case (7 \<alpha> \<beta> I \<gamma> t)
  note P = "7.prems"
  let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
  consider (a) "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>"
    | (b) "\<not> (prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)" "prop_cond \<alpha> \<gamma> \<and> frz_ok \<alpha>"
    | (c) "\<not> (prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)" "\<not> (prop_cond \<alpha> \<gamma> \<and> frz_ok \<alpha>)"
    by blast
  then show ?case
  proof cases
    case a
    show ?thesis
      unfolding rewrite_And_Until_frz[OF a]
    proof (rule progress_bind_out[OF P, where q="?q" and m="nfv \<alpha>"])
      fix P' and y :: "'b formula"
      assume P': "pred_mapping (\<lambda>x. x \<le> j) P'"
        and y: "\<And>z. progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> z)) (project y) j =
          progress \<sigma> (P((?q, nfv \<alpha>) \<mapsto> z)) (project (rewrite sh \<gamma> Same)) j"
        and fr: "\<And>\<phi> :: 'b formula. (\<And>n. (frz_name [frz_atom ?q (nfv \<alpha>), \<alpha>, \<beta>, \<gamma>], n) \<notin> preds (project \<phi>)) \<Longrightarrow>
          progress \<sigma> P' (project \<phi>) j = progress \<sigma> P (project \<phi>) j"
      let ?P = "P'((?q, nfv \<alpha>) \<mapsto> j)"
      have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
      proof -
        have "?thesis \<longleftrightarrow> progress \<sigma> P' (project \<beta>) j = progress \<sigma> P (project \<beta>) j"
          by (subst progress_frz_ih[OF P' _ "7.IH"(2)[OF a refl refl refl]]) (simp_all add: frz_name_fresh)
        moreover have "progress \<sigma> P' (project \<beta>) j = progress \<sigma> P (project \<beta>) j"
          by (rule fr) (simp add: frz_name_fresh)
        ultimately show ?thesis
          by (simp add: frz_name_fresh)
      qed
      have h2: "progress \<sigma> ?P (project y) j = progress \<sigma> P (project \<gamma>) j"
        unfolding y using "7.IH"(3)[OF a refl refl refl refl P] by (simp add: frz_name_fresh)
      have h3: "progress \<sigma> P' (project (rewrite sh \<alpha> Same)) j = progress \<sigma> P (project \<alpha>) j"
        by (subst fr) (use "7.IH"(1)[OF a P] in \<open>simp_all add: frz_name_fresh\<close>)
      show "progress \<sigma> P' (project (Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>)) (Until (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I y)))) j =
          progress \<sigma> P (project (fix_r (And \<alpha> (Until \<beta> I \<gamma>)) t)) j"
        by (subst progress_frz_and_rw[OF P']) (simp add: h1 h2 h3)
    qed (simp_all add: frz_name_fresh frz_name_atom_neq)
  next
    case b
    show ?thesis
      unfolding rewrite_And_Until_frz2[OF b]
    proof (rule progress_bind_out[OF P, where q="?q" and m="nfv \<alpha>"])
      fix P' and y :: "'b formula"
      assume P': "pred_mapping (\<lambda>x. x \<le> j) P'"
        and y: "\<And>z. progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> z)) (project y) j =
          progress \<sigma> (P((?q, nfv \<alpha>) \<mapsto> z)) (project (rewrite sh \<beta> Same)) j"
        and fr: "\<And>\<phi> :: 'b formula. (\<And>n. (frz_name [frz_atom ?q (nfv \<alpha>), \<alpha>, \<beta>, \<gamma>], n) \<notin> preds (project \<phi>)) \<Longrightarrow>
          progress \<sigma> P' (project \<phi>) j = progress \<sigma> P (project \<phi>) j"
      let ?P = "P'((?q, nfv \<alpha>) \<mapsto> j)"
      have h1: "progress \<sigma> ?P (project (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)) j = progress \<sigma> P (project \<gamma>) j"
      proof -
        have "?thesis \<longleftrightarrow> progress \<sigma> P' (project \<gamma>) j = progress \<sigma> P (project \<gamma>) j"
          by (subst progress_frz_ih[OF P' _ "7.IH"(6)[OF b refl refl refl refl]]) (simp_all add: frz_name_fresh)
        moreover have "progress \<sigma> P' (project \<gamma>) j = progress \<sigma> P (project \<gamma>) j"
          by (rule fr) (simp add: frz_name_fresh)
        ultimately show ?thesis
          by (simp add: frz_name_fresh)
      qed
      have h2: "progress \<sigma> ?P (project y) j = progress \<sigma> P (project \<beta>) j"
        unfolding y using "7.IH"(5)[OF b refl refl refl P] by (simp add: frz_name_fresh)
      have h3: "progress \<sigma> P' (project (rewrite sh \<alpha> Same)) j = progress \<sigma> P (project \<alpha>) j"
        by (subst fr) (use "7.IH"(4)[OF b P] in \<open>simp_all add: frz_name_fresh\<close>)
      show "progress \<sigma> P' (project (Frz ?q (rewrite sh \<alpha> Same) (And (frz_atom ?q (nfv \<alpha>)) (Until y I (rewrite sh (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same))))) j =
          progress \<sigma> P (project (fix_r (And \<alpha> (Until \<beta> I \<gamma>)) t)) j"
        by (subst progress_frz_and_rw[OF P']) (simp add: h1 h2 h3)
    qed (simp_all add: frz_name_fresh frz_name_atom_neq)
  next
    case c
    have eq: "rewrite sh (And \<alpha> (Until \<beta> I \<gamma>)) t =
      And (rewrite sh \<alpha> Same) (Until (rewrite sh \<beta> Same) I (rewrite sh \<gamma> Same))"
      unfolding rewrite.simps if_not_P[OF c(1)] if_not_P[OF c(2)] Let_def ..
    show ?thesis
      unfolding eq using "7.IH"(7)[OF c P] "7.IH"(8)[OF c refl P] "7.IH"(9)[OF c refl refl P]
      by simp
  qed
next
  case (8 \<alpha> I \<beta> t)
  note P = "8.prems"
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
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
    also have "\<dots> = progress \<sigma> P (project (fix_r (And \<alpha> (Once I \<beta>)) t)) j"
      using h1 "8.IH"(1)[OF True P] by (simp add: once_def)
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Once I \<beta>)) t = And (rewrite sh \<alpha> Same) (Once I (rewrite sh \<beta> Same))"
      by (simp add: Let_def)
    show ?thesis
      unfolding eq using "8.IH"(3)[OF False P] "8.IH"(4)[OF False refl P]
      by (simp add: once_def)
  qed
next
  case (9 \<alpha> I \<beta> t)
  note P = "9.prems"
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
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
    also have "\<dots> = progress \<sigma> P (project (fix_r (And \<alpha> (Eventually I \<beta>)) t)) j"
      using h1 "9.IH"(1)[OF True P] by (simp add: eventually_def)
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Eventually I \<beta>)) t = And (rewrite sh \<alpha> Same) (Eventually I (rewrite sh \<beta> Same))"
      by (simp add: Let_def)
    show ?thesis
      unfolding eq using "9.IH"(3)[OF False P] "9.IH"(4)[OF False refl P]
      by (simp add: eventually_def)
  qed
next
  case (10 \<alpha> I \<beta> t)
  note P = "10.prems"
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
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
    also have "\<dots> = progress \<sigma> P (project (fix_r (And \<alpha> (Historically I \<beta>)) t)) j"
      using h1 "10.IH"(1)[OF True P] by (simp add: historically_def once_def)
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Historically I \<beta>)) t = And (rewrite sh \<alpha> Same) (Historically I (rewrite sh \<beta> Same))"
      by (simp add: Let_def)
    show ?thesis
      unfolding eq using "10.IH"(3)[OF False P] "10.IH"(4)[OF False refl P]
      by (simp add: historically_def once_def)
  qed
next
  case (11 \<alpha> I \<beta> t)
  note P = "11.prems"
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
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
    also have "\<dots> = progress \<sigma> P (project (fix_r (And \<alpha> (Always I \<beta>)) t)) j"
      using h1 "11.IH"(1)[OF True P] by (simp add: always_def eventually_def)
    finally show ?thesis .
  next
    case False
    then have eq: "rewrite sh (And \<alpha> (Always I \<beta>)) t = And (rewrite sh \<alpha> Same) (Always I (rewrite sh \<beta> Same))"
      by (simp add: Let_def)
    show ?thesis
      unfolding eq using "11.IH"(3)[OF False P] "11.IH"(4)[OF False refl P]
      by (simp add: always_def eventually_def)
  qed
next
  case (12 \<alpha> I \<beta> t)
  from "12.IH"(1-4)[OF _ "12.prems"] "12.IH"(5)[OF _ refl "12.prems"] show ?case
    by (cases "prop_cond \<alpha> \<beta>") auto
next
  case (13 \<alpha> I \<beta> t)
  from "13.IH"(1-4)[OF _ "13.prems"] "13.IH"(5)[OF _ refl "13.prems"] show ?case
    using progress_le_gen[OF "13.prems", of \<sigma> "project \<alpha>"] progress_le_gen[OF "13.prems", of \<sigma> "project \<beta>"]
    by (cases "prop_cond \<alpha> \<beta>") (auto simp: min_def not_le less_Suc_eq)
next
  case (14 \<alpha> \<gamma> I \<beta> t)
  note P = "14.prems"
  let ?q = "frz_name [\<alpha>, \<gamma>, \<beta>]"
  consider (a) "t = Same \<and> \<not> mem I 0 \<and> prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>"
    | (b) "\<not> (t = Same \<and> \<not> mem I 0 \<and> prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)"
      "t = Same \<and> \<not> mem I 0 \<and> prop_cond \<gamma> \<beta> \<and> frz_ok \<gamma>"
    | (c) "\<not> (t = Same \<and> \<not> mem I 0 \<and> prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)"
      "\<not> (t = Same \<and> \<not> mem I 0 \<and> prop_cond \<gamma> \<beta> \<and> frz_ok \<gamma>)"
    by blast
  then show ?case
  proof cases
    case a
    let ?qa = "frz_atom ?q (nfv \<alpha>)"
    have h\<alpha>: "progress \<sigma> P (project (rewrite sh \<alpha> Same)) j = progress \<sigma> P (project \<alpha>) j"
      using "14.IH"(1)[OF a P] by simp
    have le: "progress \<sigma> P (project \<alpha>) j \<le> j" "progress \<sigma> P (project \<beta>) j \<le> j"
      by (rule progress_le_gen[OF P])+
    show ?thesis
    proof (cases "sh \<and> shareable (rewrite sh \<alpha> Same)")
      case True
      let ?p = "frz_name [?qa, \<alpha>, \<gamma>, \<beta>]"
      let ?pa = "frz_atom ?p (nfv \<alpha>)"
      let ?s = "[?qa, ?pa, \<alpha>, \<gamma>, \<beta>]"
      let ?P1 = "P((?p, nfv \<alpha>) \<mapsto> progress \<sigma> P (project \<alpha>) j)"
      have pq: "?p \<noteq> ?q" "frz_name ?s \<noteq> ?q" "frz_name ?s \<noteq> ?p"
        using frz_name_atom_neq frz_name_fresh[of ?pa ?s "nfv \<alpha>"] by simp_all
      have P1: "pred_mapping (\<lambda>x. x \<le> j) ?P1"
        using P le by simp
      have l: "progress \<sigma> ?P1 (project (rewrite sh (And ?pa \<gamma>) Same)) j =
        min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<gamma>) j)"
      proof -
        have "progress \<sigma> ?P1 (project (rewrite sh (And ?pa \<gamma>) Same)) j = progress \<sigma> ?P1 (project (fix_r (And ?pa \<gamma>) Same)) j"
          by (rule "14.IH"(3)[OF a refl refl refl refl True refl refl]) (use P1 in \<open>simp only: fun_upd_def\<close>)
        then show ?thesis
          by (simp add: frz_name_fresh frz_atom_def)
      qed
      have "progress \<sigma> ?P1 (project (bind_out ?s (rewrite sh (And ?pa \<gamma>) Same)
          (\<lambda>l. Frz ?q ?pa (Since l I (rewrite sh (And ?qa \<beta>) Same))))) j =
        progress \<sigma> P (project (fix_r (Since (And \<alpha> \<gamma>) I \<beta>) t)) j"
      proof (rule progress_bind_out[OF P1, where q="?q" and m="nfv \<alpha>"])
        fix P' and y :: "'b formula"
        assume P': "pred_mapping (\<lambda>x. x \<le> j) P'"
          and y: "\<And>z. progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> z)) (project y) j =
            progress \<sigma> (?P1((?q, nfv \<alpha>) \<mapsto> z)) (project (rewrite sh (And ?pa \<gamma>) Same)) j"
          and fr: "\<And>\<phi> :: 'b formula. (\<And>n. (frz_name ?s, n) \<notin> preds (project \<phi>)) \<Longrightarrow>
            progress \<sigma> P' (project \<phi>) j = progress \<sigma> ?P1 (project \<phi>) j"
        have y': "progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> z)) (project y) j =
          min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<gamma>) j)" for z
          unfolding y using pq pq(1)[symmetric] by (simp add: l frz_name_fresh)
        have p: "progress \<sigma> P' (project (?pa :: 'b formula)) j = progress \<sigma> P (project \<alpha>) j"
          by (subst fr) (use pq in \<open>simp_all add: frz_atom_def\<close>)
        have r: "progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> j)) (project (rewrite sh (And ?qa \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
        proof -
          have "?thesis \<longleftrightarrow> progress \<sigma> P' (project \<beta>) j = progress \<sigma> P (project \<beta>) j"
            by (subst progress_frz_ih[OF P' _ "14.IH"(2)[OF a refl refl refl]]) (simp_all add: frz_name_fresh)
          moreover have "progress \<sigma> P' (project \<beta>) j = progress \<sigma> ?P1 (project \<beta>) j"
            by (rule fr) (simp add: frz_name_fresh)
          ultimately show ?thesis
            by (simp add: frz_name_fresh)
        qed
        have "progress \<sigma> P' (project (Frz ?q ?pa (Since y I (rewrite sh (And ?qa \<beta>) Same)))) j =
          progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> j)) (project (Since y I (rewrite sh (And ?qa \<beta>) Same))) j"
          unfolding project.simps
          by (rule progress_Frz_eq_le[OF P', where \<alpha>="project ?pa", unfolded nfv_project nfv_frz_atom])
            (simp_all add: y' p)
        also have "\<dots> = progress \<sigma> P (project (fix_r (Since (And \<alpha> \<gamma>) I \<beta>) t)) j"
          using a by (simp add: y' r)
        finally show "progress \<sigma> P' (project (Frz ?q ?pa (Since y I (rewrite sh (And ?qa \<beta>) Same)))) j =
          progress \<sigma> P (project (fix_r (Since (And \<alpha> \<gamma>) I \<beta>) t)) j" .
      qed (use pq in \<open>simp_all add: frz_name_fresh\<close>)
      then show ?thesis
        unfolding rewrite_Since_frz_sh[OF a True] by (simp add: h\<alpha> nfv_project)
    next
      case False
      have l: "progress \<sigma> P (project (rewrite sh (And \<alpha> \<gamma>) Same)) j =
        min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<gamma>) j)"
        using "14.IH"(4)[OF a refl refl refl refl False P] by simp
      show ?thesis
        unfolding rewrite_Since_frz[OF a False]
      proof (rule progress_bind_out[OF P, where q="?q" and m="nfv \<alpha>"])
        fix P' and y :: "'b formula"
        assume P': "pred_mapping (\<lambda>x. x \<le> j) P'"
          and y: "\<And>z. progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> z)) (project y) j =
            progress \<sigma> (P((?q, nfv \<alpha>) \<mapsto> z)) (project (rewrite sh (And \<alpha> \<gamma>) Same)) j"
          and fr: "\<And>\<phi> :: 'b formula. (\<And>n. (frz_name [?qa, \<alpha>, \<gamma>, \<beta>], n) \<notin> preds (project \<phi>)) \<Longrightarrow>
            progress \<sigma> P' (project \<phi>) j = progress \<sigma> P (project \<phi>) j"
        have y': "progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> z)) (project y) j =
          min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<gamma>) j)" for z
          unfolding y by (simp add: l frz_name_fresh)
        have p: "progress \<sigma> P' (project (rewrite sh \<alpha> Same)) j = progress \<sigma> P (project \<alpha>) j"
          by (subst fr) (simp_all add: frz_name_fresh h\<alpha>)
        have r: "progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> j)) (project (rewrite sh (And ?qa \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
        proof -
          have "?thesis \<longleftrightarrow> progress \<sigma> P' (project \<beta>) j = progress \<sigma> P (project \<beta>) j"
            by (subst progress_frz_ih[OF P' _ "14.IH"(2)[OF a refl refl refl]]) (simp_all add: frz_name_fresh)
          moreover have "progress \<sigma> P' (project \<beta>) j = progress \<sigma> P (project \<beta>) j"
            by (rule fr) (simp add: frz_name_fresh)
          ultimately show ?thesis
            by (simp add: frz_name_fresh)
        qed
        have "progress \<sigma> P' (project (Frz ?q (rewrite sh \<alpha> Same) (Since y I (rewrite sh (And ?qa \<beta>) Same)))) j =
          progress \<sigma> (P'((?q, nfv \<alpha>) \<mapsto> j)) (project (Since y I (rewrite sh (And ?qa \<beta>) Same))) j"
          unfolding project.simps
          by (rule progress_Frz_eq_le[OF P', where \<alpha>="project (rewrite sh \<alpha> Same)", unfolded nfv_project nfv_rewrite])
            (simp_all add: y' p)
        also have "\<dots> = progress \<sigma> P (project (fix_r (Since (And \<alpha> \<gamma>) I \<beta>) t)) j"
          using a by (simp add: y' r)
        finally show "progress \<sigma> P' (project (Frz ?q (rewrite sh \<alpha> Same) (Since y I (rewrite sh (And ?qa \<beta>) Same)))) j =
          progress \<sigma> P (project (fix_r (Since (And \<alpha> \<gamma>) I \<beta>) t)) j" .
      qed (simp_all add: frz_name_fresh frz_name_atom_neq)
    qed
  next
    case b
    let ?qg = "frz_atom ?q (nfv \<gamma>)"
    have h\<gamma>: "progress \<sigma> P (project (rewrite sh \<gamma> Same)) j = progress \<sigma> P (project \<gamma>) j"
      using "14.IH"(5)[OF b P] by simp
    have le: "progress \<sigma> P (project \<gamma>) j \<le> j" "progress \<sigma> P (project \<beta>) j \<le> j"
      by (rule progress_le_gen[OF P])+
    show ?thesis
    proof (cases "sh \<and> shareable (rewrite sh \<gamma> Same)")
      case True
      let ?p = "frz_name [?qg, \<alpha>, \<gamma>, \<beta>]"
      let ?pg = "frz_atom ?p (nfv \<gamma>)"
      let ?s = "[?qg, ?pg, \<alpha>, \<gamma>, \<beta>]"
      let ?P1 = "P((?p, nfv \<gamma>) \<mapsto> progress \<sigma> P (project \<gamma>) j)"
      have pq: "?p \<noteq> ?q" "frz_name ?s \<noteq> ?q" "frz_name ?s \<noteq> ?p"
        using frz_name_atom_neq frz_name_fresh[of ?pg ?s "nfv \<gamma>"] by simp_all
      have P1: "pred_mapping (\<lambda>x. x \<le> j) ?P1"
        using P le by simp
      have l: "progress \<sigma> ?P1 (project (rewrite sh (And \<alpha> ?pg) Same)) j =
        min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<gamma>) j)"
      proof -
        have "progress \<sigma> ?P1 (project (rewrite sh (And \<alpha> ?pg) Same)) j = progress \<sigma> ?P1 (project (fix_r (And \<alpha> ?pg) Same)) j"
          by (rule "14.IH"(7)[OF b refl refl refl refl True refl refl]) (use P1 in \<open>simp only: fun_upd_def\<close>)
        then show ?thesis
          by (simp add: frz_name_fresh frz_atom_def)
      qed
      have "progress \<sigma> ?P1 (project (bind_out ?s (rewrite sh (And \<alpha> ?pg) Same)
          (\<lambda>l. Frz ?q ?pg (Since l I (rewrite sh (And ?qg \<beta>) Same))))) j =
        progress \<sigma> P (project (fix_r (Since (And \<alpha> \<gamma>) I \<beta>) t)) j"
      proof (rule progress_bind_out[OF P1, where q="?q" and m="nfv \<gamma>"])
        fix P' and y :: "'b formula"
        assume P': "pred_mapping (\<lambda>x. x \<le> j) P'"
          and y: "\<And>z. progress \<sigma> (P'((?q, nfv \<gamma>) \<mapsto> z)) (project y) j =
            progress \<sigma> (?P1((?q, nfv \<gamma>) \<mapsto> z)) (project (rewrite sh (And \<alpha> ?pg) Same)) j"
          and fr: "\<And>\<phi> :: 'b formula. (\<And>n. (frz_name ?s, n) \<notin> preds (project \<phi>)) \<Longrightarrow>
            progress \<sigma> P' (project \<phi>) j = progress \<sigma> ?P1 (project \<phi>) j"
        have y': "progress \<sigma> (P'((?q, nfv \<gamma>) \<mapsto> z)) (project y) j =
          min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<gamma>) j)" for z
          unfolding y using pq pq(1)[symmetric] by (simp add: l frz_name_fresh)
        have p: "progress \<sigma> P' (project (?pg :: 'b formula)) j = progress \<sigma> P (project \<gamma>) j"
          by (subst fr) (use pq in \<open>simp_all add: frz_atom_def\<close>)
        have r: "progress \<sigma> (P'((?q, nfv \<gamma>) \<mapsto> j)) (project (rewrite sh (And ?qg \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
        proof -
          have "?thesis \<longleftrightarrow> progress \<sigma> P' (project \<beta>) j = progress \<sigma> P (project \<beta>) j"
            by (subst progress_frz_ih[OF P' _ "14.IH"(6)[OF b refl refl refl]]) (simp_all add: frz_name_fresh)
          moreover have "progress \<sigma> P' (project \<beta>) j = progress \<sigma> ?P1 (project \<beta>) j"
            by (rule fr) (simp add: frz_name_fresh)
          ultimately show ?thesis
            by (simp add: frz_name_fresh)
        qed
        have "progress \<sigma> P' (project (Frz ?q ?pg (Since y I (rewrite sh (And ?qg \<beta>) Same)))) j =
          progress \<sigma> (P'((?q, nfv \<gamma>) \<mapsto> j)) (project (Since y I (rewrite sh (And ?qg \<beta>) Same))) j"
          unfolding project.simps
          by (rule progress_Frz_eq_le[OF P', where \<alpha>="project ?pg", unfolded nfv_project nfv_frz_atom])
            (simp_all add: y' p)
        also have "\<dots> = progress \<sigma> P (project (fix_r (Since (And \<alpha> \<gamma>) I \<beta>) t)) j"
          using b by (simp add: y' r)
        finally show "progress \<sigma> P' (project (Frz ?q ?pg (Since y I (rewrite sh (And ?qg \<beta>) Same)))) j =
          progress \<sigma> P (project (fix_r (Since (And \<alpha> \<gamma>) I \<beta>) t)) j" .
      qed (use pq in \<open>simp_all add: frz_name_fresh\<close>)
      then show ?thesis
        unfolding rewrite_Since_frz2_sh[OF b True] by (simp add: h\<gamma> nfv_project)
    next
      case False
      have l: "progress \<sigma> P (project (rewrite sh (And \<alpha> \<gamma>) Same)) j =
        min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<gamma>) j)"
        using "14.IH"(8)[OF b refl refl refl refl False P] by simp
      show ?thesis
        unfolding rewrite_Since_frz2[OF b False]
      proof (rule progress_bind_out[OF P, where q="?q" and m="nfv \<gamma>"])
        fix P' and y :: "'b formula"
        assume P': "pred_mapping (\<lambda>x. x \<le> j) P'"
          and y: "\<And>z. progress \<sigma> (P'((?q, nfv \<gamma>) \<mapsto> z)) (project y) j =
            progress \<sigma> (P((?q, nfv \<gamma>) \<mapsto> z)) (project (rewrite sh (And \<alpha> \<gamma>) Same)) j"
          and fr: "\<And>\<phi> :: 'b formula. (\<And>n. (frz_name [?qg, \<alpha>, \<gamma>, \<beta>], n) \<notin> preds (project \<phi>)) \<Longrightarrow>
            progress \<sigma> P' (project \<phi>) j = progress \<sigma> P (project \<phi>) j"
        have y': "progress \<sigma> (P'((?q, nfv \<gamma>) \<mapsto> z)) (project y) j =
          min (progress \<sigma> P (project \<alpha>) j) (progress \<sigma> P (project \<gamma>) j)" for z
          unfolding y by (simp add: l frz_name_fresh)
        have p: "progress \<sigma> P' (project (rewrite sh \<gamma> Same)) j = progress \<sigma> P (project \<gamma>) j"
          by (subst fr) (simp_all add: frz_name_fresh h\<gamma>)
        have r: "progress \<sigma> (P'((?q, nfv \<gamma>) \<mapsto> j)) (project (rewrite sh (And ?qg \<beta>) Same)) j = progress \<sigma> P (project \<beta>) j"
        proof -
          have "?thesis \<longleftrightarrow> progress \<sigma> P' (project \<beta>) j = progress \<sigma> P (project \<beta>) j"
            by (subst progress_frz_ih[OF P' _ "14.IH"(6)[OF b refl refl refl]]) (simp_all add: frz_name_fresh)
          moreover have "progress \<sigma> P' (project \<beta>) j = progress \<sigma> P (project \<beta>) j"
            by (rule fr) (simp add: frz_name_fresh)
          ultimately show ?thesis
            by (simp add: frz_name_fresh)
        qed
        have "progress \<sigma> P' (project (Frz ?q (rewrite sh \<gamma> Same) (Since y I (rewrite sh (And ?qg \<beta>) Same)))) j =
          progress \<sigma> (P'((?q, nfv \<gamma>) \<mapsto> j)) (project (Since y I (rewrite sh (And ?qg \<beta>) Same))) j"
          unfolding project.simps
          by (rule progress_Frz_eq_le[OF P', where \<alpha>="project (rewrite sh \<gamma> Same)", unfolded nfv_project nfv_rewrite])
            (simp_all add: y' p)
        also have "\<dots> = progress \<sigma> P (project (fix_r (Since (And \<alpha> \<gamma>) I \<beta>) t)) j"
          using b by (simp add: y' r)
        finally show "progress \<sigma> P' (project (Frz ?q (rewrite sh \<gamma> Same) (Since y I (rewrite sh (And ?qg \<beta>) Same)))) j =
          progress \<sigma> P (project (fix_r (Since (And \<alpha> \<gamma>) I \<beta>) t)) j" .
      qed (simp_all add: frz_name_fresh frz_name_atom_neq)
    qed
  next
    case c
    have le: "progress \<sigma> P (project \<alpha>) j \<le> j" "progress \<sigma> P (project \<gamma>) j \<le> j"
      by (rule progress_le_gen[OF P])+
    show ?thesis
      unfolding rewrite_Since_nofrz[OF c]
      using c "14.IH"(9)[OF c P] "14.IH"(10)[OF c refl _ P] "14.IH"(11)[OF c refl _ _ P] "14.IH"(12)[OF c refl _ _ P] le
      by (cases t) (auto simp: once_def min_def split: if_splits)
  qed
next
  case (15 \<alpha> \<gamma> I \<beta> t)
  note P = "15.prems"
  have le: "progress \<sigma> P (project \<alpha>) j \<le> j" "progress \<sigma> P (project \<gamma>) j \<le> j"
    by (rule progress_le_gen[OF P])+
  let ?a = "progress \<sigma> P (project \<alpha>) j" and ?b = "progress \<sigma> P (project \<beta>) j"
    and ?c = "progress \<sigma> P (project \<gamma>) j"
  define r where "r = (if t = Same \<and> \<not> mem I 0 \<and> prop_cond \<alpha> \<beta> then rewrite sh (And (Once I \<alpha>) \<beta>) Same
    else if t = Same \<and> \<not> mem I 0 \<and> prop_cond \<gamma> \<beta> then rewrite sh (And (Once I \<gamma>) \<beta>) Same
    else rewrite sh \<beta> Same)"
  have eq: "rewrite sh (Until (And \<alpha> \<gamma>) I \<beta>) t = fix_r (Until (rewrite sh (And \<alpha> \<gamma>) Same) I r) t"
    by (simp add: r_def Let_def)
  have L: "progress \<sigma> P (project (rewrite sh (And \<alpha> \<gamma>) Same)) j = min ?a ?c"
    using "15.IH"(1)[OF P] by simp
  have R: "min (min ?a ?c) (progress \<sigma> P (project r) j) = min (min ?a ?c) ?b"
  proof (cases "t = Same \<and> \<not> mem I 0 \<and> prop_cond \<alpha> \<beta>")
    case True
    then show ?thesis
      using "15.IH"(2)[OF refl True P] le by (simp add: r_def once_def min_def)
  next
    case False
    show ?thesis
    proof (cases "t = Same \<and> \<not> mem I 0 \<and> prop_cond \<gamma> \<beta>")
      case True
      then show ?thesis
        using "15.IH"(3)[OF refl False True P] False le by (simp add: r_def once_def min_def)
    next
      case False': False
      have "r = rewrite sh \<beta> Same"
        by (simp only: r_def if_not_P[OF False] if_not_P[OF False'])
      then show ?thesis
        using "15.IH"(4)[OF refl False False' P] by simp
    qed
  qed
  show ?case
  proof (cases t)
    case Same
    show ?thesis
      unfolding eq unfolding Same fix_r.simps project.simps
      by (rule progress_Until_cong) (simp add: L R)
  next
    case Swapped
    show ?thesis
      unfolding eq unfolding Swapped fix_r.simps project.simps
      by (rule progress_Until_cong) (use R in \<open>simp add: L min.commute min.left_commute min.assoc\<close>)
  qed
next
  case (28 \<phi> I \<psi> t)
  then show ?case
    using "28.IH"(1)[OF "28.prems"] "28.IH"(2)[OF "28.prems"]
    by simp
next
  case (38 p \<phi> \<psi> t)
  show ?case
    unfolding rewrite.simps fix_r.simps project.simps
    by (rule progress_binder_cong(1)[OF _ _ _ "38.prems"])
      (use "38.IH" in \<open>auto simp: nfv_project\<close>)
next
  case (39 p \<phi> \<psi> t)
  show ?case
    unfolding rewrite.simps fix_r.simps project.simps
    by (rule progress_binder_cong(2)[OF _ _ _ "39.prems"])
      (use "39.IH" in \<open>auto simp: nfv_project\<close>)
next
  case (40 p \<phi> \<psi> t)
  show ?case
    unfolding rewrite.simps fix_r.simps project.simps
    by (rule progress_binder_cong(3)[OF _ _ _ "40.prems"])
      (use "40.IH" in \<open>auto simp: nfv_project\<close>)
next
  case (41 p \<phi> \<psi> t)
  show ?case
    unfolding rewrite.simps fix_r.simps project.simps
    by (rule progress_binder_cong(4)[OF _ _ _ "41.prems"])
      (use "41.IH" in \<open>auto simp: nfv_project\<close>)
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
