(*<*)
theory Let_Inlining_Correctness
  imports "Monitor_Exec.Let_Inlining" Freeze_Floating_Correctness
begin
(*>*)

section \<open>Correctness of inlining\<close>

subsection \<open>One definition\<close>

lemma fvi_map_vars_args:
  assumes "Formula.fv \<phi> = {0..<length ts}" "list_all Formula.is_Var ts"
  shows "Formula.fvi b (map_vars (\<lambda>i. var_of (ts ! i)) \<phi>) = Formula.fvi b (Formula.Pred e ts)"
proof -
  have "Formula.fv_trm t = {var_of t}" if "t \<in> set ts" for t
    using assms(2) that by (auto simp: list_all_iff var_of_def Formula.is_Var_def)
  then have "(\<lambda>i. var_of (ts ! i)) ` {0..<length ts} = (\<Union>t\<in>set ts. Formula.fv_trm t)"
    by (force simp: in_set_conv_nth image_iff)
  then have "Formula.fv (map_vars (\<lambda>i. var_of (ts ! i)) \<phi>) = Formula.fv (Formula.Pred e ts)"
    by (simp add: assms(1))
  then show ?thesis
    unfolding fvi_eq_fv(1)[of b] by simp
qed

lemma fvi_inline: "Formula.fv \<phi> = {0..<snd pn} \<Longrightarrow> Formula.fvi b (inline pn \<phi> \<psi>) = Formula.fvi b \<psi>"
proof (induct \<psi> arbitrary: b)
  case (Pred e ts)
  then show ?case
    using fvi_map_vars_args[of \<phi> ts b e] by auto
qed auto

lemma fv_nfv: "{0..<Formula.nfv \<phi>} \<subseteq> Formula.fv \<phi> \<Longrightarrow> Formula.fv \<phi> = {0..<Formula.nfv \<phi>}"
  using fvi_less_nfv by fastforce

lemma fvi_inline_let[simp]: "Formula.fvi b (inline_let p \<phi> \<psi>) = Formula.fvi b \<psi>"
  using fvi_inline[of \<phi> "(p, Formula.nfv \<phi>)" b \<psi>] by (simp add: inline_let_def Let_def fv_nfv)

context compositional
begin

lemma ev_inline:
  assumes \<phi>: "ev U \<phi> y" "Formula.fv \<phi> = {0..<snd pn}" "Formula.nfv \<phi> = snd pn"
  shows "ev V \<psi> x \<Longrightarrow> V pn = Some (tab (snd pn) y) \<Longrightarrow> \<forall>qn\<in>preds \<phi>. V qn = U qn \<Longrightarrow> ev V (inline pn \<phi> \<psi>) x"
proof (induct \<psi> arbitrary: V x)
  case (Pred e ts)
  have "ev V (map_vars (\<lambda>i. var_of (ts ! i)) \<phi>) x" if "(e, length ts) = pn" "list_all Formula.is_Var ts"
  proof -
    have "ts = map (\<lambda>i. Formula.Var (var_of (ts ! i))) [0..<length ts]"
      using that(2) by (intro nth_equalityI) (auto simp: list_all_length var_of_def Formula.is_Var_def)
    then show ?thesis
      using ev_inst[of \<phi> "length ts" V y e "\<lambda>i. var_of (ts ! i)" x] ev_preds[OF _ \<phi>(1), of V] Pred that(1) \<phi>(2) by auto
  qed
  then show ?case
    using Pred(1) by simp
next
  case (Let p \<alpha> \<beta>)
  have \<alpha>: "Formula.nfv (inline pn \<phi> \<alpha>) = Formula.nfv \<alpha>"
    by (rule nfv_eqI) (simp add: fvi_inline[OF \<phi>(2)])
  obtain z where z: "ev V \<alpha> z" "ev (V((p, Formula.nfv \<alpha>) \<mapsto> tab (Formula.nfv \<alpha>) z)) \<beta> x"
    using Let(3) by (auto simp: ev_Let)
  have "ev (V((p, Formula.nfv \<alpha>) \<mapsto> tab (Formula.nfv \<alpha>) z)) (inline pn \<phi> \<beta>) x"
    if "p \<noteq> fst pn" "p \<notin> set (pred_names \<phi>)"
    using that Let(4,5) preds_pred_names[of _ _ \<phi>] by (intro Let(2)[OF z(2)]) auto
  with z Let(1)[OF z(1) Let(4,5)] show ?case
    by (auto simp: ev_Let \<alpha>)
next
  case (Ands l)
  from ev_Ands[OF Ands(2)] obtain ys where ys: "list_all2 (ev V) l ys"
    "\<And>V' l'. list_all2 (ev V') l' ys \<Longrightarrow> ev V' (Formula.Ands l') x"
    by blast
  have "list_all2 (ev V) (map (inline pn \<phi>) l) ys"
    unfolding list.rel_map by (rule list.rel_mono_strong[OF ys(1)]) (use Ands in blast)
  then show ?case
    using ys(2) by simp
next
  case (Exists t \<alpha>)
  then show ?case
    using fvi_inline[OF \<phi>(2), of 0 \<alpha>] by (fastforce elim: unaryE(2))
next
  case (Neg \<alpha>)
  then show ?case
    using fvi_inline[OF \<phi>(2), of 0 \<alpha>] by (fastforce elim: unaryE(1))
next
  case (Prev I \<alpha>)
  then show ?case
    using fvi_inline[OF \<phi>(2), of 0 \<alpha>] by (fastforce elim: unaryE(4))
next
  case (Next I \<alpha>)
  then show ?case
    using fvi_inline[OF \<phi>(2), of 0 \<alpha>] by (fastforce elim: unaryE(5))
qed (simp | fastforce elim: binaryE)+

lemma ev_inline_let:
  assumes "ev V (Formula.Let p \<phi> \<psi>) x"
  shows "ev V (inline_let p \<phi> \<psi>) x"
proof -
  let ?n = "Formula.nfv \<phi>"
  obtain y where y: "ev V \<phi> y" and x: "ev (V((p, ?n) \<mapsto> tab ?n y)) \<psi> x"
    using assms by (auto simp: ev_Let)
  have "ev V (inline (p, ?n) \<phi> \<psi>) x"
    if "{0..<?n} \<subseteq> Formula.fv \<phi>" "p \<notin> set (pred_names \<phi>)" "p \<notin> set (pred_names (inline (p, ?n) \<phi> \<psi>))"
  proof -
    have "ev (V((p, ?n) \<mapsto> tab ?n y)) (inline (p, ?n) \<phi> \<psi>) x"
      using that(2) by (intro ev_inline[OF y _ _ x]) (auto simp: fv_nfv[OF that(1)] dest: preds_pred_names)
    then show ?thesis
      by (rule ev_preds[rotated]) (use that(3) in \<open>auto dest: preds_pred_names\<close>)
  qed
  then show ?thesis
    using assms by (simp add: inline_let_def Let_def)
qed

end

subsection \<open>The whole formula\<close>

lemma fvi_inline_rw[simp]: "Formula.fvi b (inline_rw \<phi>) = Formula.fvi b \<phi>"
  by (induct \<phi> arbitrary: b) (auto simp: fv_regex_alt regex.set_map)

lemma nfv_inline_rw[simp]: "Formula.nfv (inline_rw \<phi>) = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)

lemma (in compositional) ev_inline_rw: "ev V \<phi> x \<Longrightarrow> ev V (inline_rw \<phi>) x"
proof (induct \<phi> arbitrary: V x)
  case (Let p \<phi> \<psi>)
  show ?case
    unfolding inline_rw.simps
    by (rule ev_inline_let, rule bindingI(4)[OF nfv_inline_rw _ _ Let(3)]) (auto simp: scope_def intro: Let(1,2))
next
  case (Frz p \<phi> \<psi>)
  show ?case
    unfolding inline_rw.simps by (rule bindingI(1)[OF nfv_inline_rw _ _ Frz(3)]) (auto simp: scope_def intro: Frz(1,2))
next
  case (LetPast p \<phi> \<psi>)
  show ?case
    unfolding inline_rw.simps
    by (rule bindingI(2)[OF nfv_inline_rw _ _ LetPast(3)]) (auto simp: scope_def intro: LetPast(1,2))
next
  case (LetRec p \<phi> \<psi>)
  show ?case
    unfolding inline_rw.simps
    by (rule bindingI(3)[OF nfv_inline_rw _ _ LetRec(3)]) (auto simp: scope_def intro: LetRec(1,2))
next
  case (Ands l)
  from ev_Ands[OF Ands(2)] obtain ys where ys: "list_all2 (ev V) l ys"
    "\<And>V' l'. list_all2 (ev V') l' ys \<Longrightarrow> ev V' (Formula.Ands l') x"
    by blast
  have "list_all2 (ev V) (map inline_rw l) ys"
    unfolding list.rel_map by (rule list.rel_mono_strong[OF ys(1)]) (rule Ands(1))
  then show ?case
    using ys(2) by simp
next
  case (MatchF I r)
  from ev_MatchF[OF MatchF(2)] obtain s where s: "Regex.rel_regex (ev V) r s"
    "\<And>V' r'. Regex.rel_regex (ev V') r' s \<Longrightarrow> ev V' (Formula.MatchF I r') x"
    by blast
  have "Regex.rel_regex (ev V) (Regex.map_regex inline_rw r) s"
    unfolding regex.rel_map by (rule regex.rel_mono_strong[OF s(1)]) (rule MatchF(1))
  then show ?case
    using s(2) by simp
next
  case (MatchP I r)
  from ev_MatchP[OF MatchP(2)] obtain s where s: "Regex.rel_regex (ev V) r s"
    "\<And>V' r'. Regex.rel_regex (ev V') r' s \<Longrightarrow> ev V' (Formula.MatchP I r') x"
    by blast
  have "Regex.rel_regex (ev V) (Regex.map_regex inline_rw r) s"
    unfolding regex.rel_map by (rule regex.rel_mono_strong[OF s(1)]) (rule MatchP(1))
  then show ?case
    using s(2) by simp
qed (simp | fastforce elim: unaryE binaryE)+

lemma (in functional) val_inline_rw: "val V (inline_rw \<phi>) = val V \<phi>"
  by (rule ev_inline_rw) (rule refl)

lemma fvi_inline_opt[simp]: "Formula.fvi b (inline_opt \<phi>) = Formula.fvi b \<phi>"
  by (simp add: inline_opt_def Let_def)

lemma nfv_inline_opt[simp]: "Formula.nfv (inline_opt \<phi>) = Formula.nfv \<phi>"
  by (simp add: inline_opt_def Let_def)

lemma sat_inline_opt[simp]: "Formula.sat \<sigma> V v i (inline_opt \<phi>) = Formula.sat \<sigma> V v i \<phi>"
  using sat.val_inline_rw[of \<sigma> V \<phi>] by (simp add: inline_opt_def Let_def fun_eq_iff)

lemma progress_inline_opt[simp]: "progress \<sigma> P (inline_opt \<phi>) j = progress \<sigma> P \<phi> j"
  by (simp add: inline_opt_def Let_def progress.val_inline_rw)

lemma wty_inline_opt: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> inline_opt \<phi>"
  by (simp add: inline_opt_def Let_def wty.ev_inline_rw)

lemma mmonitorable_inline_opt: "mmonitorable \<phi> \<Longrightarrow> mmonitorable (inline_opt \<phi>)"
  by (simp add: inline_opt_def Let_def)

(*<*)
end
(*>*)
