(*<*)
theory Release_Sharing_Correctness
  imports "Monitor_Exec.Release_Sharing" Freeze_Floating_Correctness
begin
(*>*)

section \<open>Correctness of release sharing\<close>

subsection \<open>One release\<close>

lemma fvi_share_rel[simp]: "Formula.fvi b (share_rel \<phi> I \<psi>) = Formula.fvi b (Formula.Release \<phi> I \<psi>)"
  by (auto simp: share_rel_def Let_def Formula.fvi_iff_fv[of _ b \<psi>])

lemma fresh_name_preds: "(fresh_name (pred_names \<phi>), n) \<notin> preds \<phi>"
  using fresh_name[of "pred_names \<phi>"] by (blast dest: preds_pred_names)

lemma (in compositional) ev_share_rel:
  assumes "ev V (Formula.Release \<phi> I \<psi>) x"
  shows "ev V (share_rel \<phi> I \<psi>) x"
proof (cases "mem I 0 \<and> \<not> Formula.is_Pred \<psi>")
  case True
  define q vs where "q = fresh_name (pred_names \<phi>)" and "vs = sort (Formula.fv_list \<psi>)"
  let ?\<chi> = "map_vars (var_pos vs) \<psi>"
  obtain y z where y: "ev V \<phi> y" and z: "ev V \<psi> z"
    and x: "\<And>V' \<psi>'. ev V' \<phi> y \<Longrightarrow> ev V' \<psi>' z \<Longrightarrow> ev V' (Formula.Release \<phi> I \<psi>') x"
    using binary(6) assms unfolding binary_def by blast
  obtain z' where z': "ev V ?\<chi> z'"
    "\<And>V' p. V' (p, length vs) = Some (tab (length vs) z') \<Longrightarrow> ev V' (Formula.Pred p (map Formula.Var vs)) z"
    using ev_vars[OF _ z, of vs] by (auto simp: vs_def)
  let ?V = "V((q, length vs) \<mapsto> tab (length vs) z')"
  have "ev ?V \<phi> y"
    using fresh_name_preds[of \<phi>] by (intro ev_preds[OF _ y]) (auto simp: q_def)
  then have "ev ?V (Formula.Release \<phi> I (Formula.Pred q (map Formula.Var vs))) x"
    by (rule x) (simp add: z'(2))
  with z'(1) have "ev V (Formula.Let q ?\<chi> (Formula.Release \<phi> I (Formula.Pred q (map Formula.Var vs)))) x"
    unfolding ev_Let nfv_renumber[OF vs_def] by blast
  then show ?thesis
    using True by (simp add: share_rel_def q_def vs_def Let_def)
qed (use assms in \<open>auto simp: share_rel_def\<close>)

subsection \<open>The whole formula\<close>

lemma fvi_share_rw[simp]: "Formula.fvi b (share_rw \<phi>) = Formula.fvi b \<phi>"
  by (induct \<phi> arbitrary: b) (auto simp: fv_regex_alt regex.set_map)

lemma nfv_share_rw[simp]: "Formula.nfv (share_rw \<phi>) = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)

lemma (in compositional) ev_share_rw: "ev V \<phi> x \<Longrightarrow> ev V (share_rw \<phi>) x"
proof (induct \<phi> arbitrary: V x)
  case (Let p \<phi> \<psi>)
  show ?case
    unfolding share_rw.simps by (rule bindingI(4)[OF nfv_share_rw _ _ Let(3)]) (auto simp: scope_def intro: Let(1,2))
next
  case (Frz p \<phi> \<psi>)
  show ?case
    unfolding share_rw.simps by (rule bindingI(1)[OF nfv_share_rw _ _ Frz(3)]) (auto simp: scope_def intro: Frz(1,2))
next
  case (LetPast p \<phi> \<psi>)
  show ?case
    unfolding share_rw.simps
    by (rule bindingI(2)[OF nfv_share_rw _ _ LetPast(3)]) (auto simp: scope_def intro: LetPast(1,2))
next
  case (LetRec p \<phi> \<psi>)
  show ?case
    unfolding share_rw.simps
    by (rule bindingI(3)[OF nfv_share_rw _ _ LetRec(3)]) (auto simp: scope_def intro: LetRec(1,2))
next
  case (Ands l)
  from ev_Ands[OF Ands(2)] obtain ys where ys: "list_all2 (ev V) l ys"
    "\<And>V' l'. list_all2 (ev V') l' ys \<Longrightarrow> ev V' (Formula.Ands l') x"
    by blast
  have "list_all2 (ev V) (map share_rw l) ys"
    unfolding list.rel_map by (rule list.rel_mono_strong[OF ys(1)]) (rule Ands(1))
  then show ?case
    using ys(2) by simp
next
  case (MatchF I r)
  from ev_MatchF[OF MatchF(2)] obtain s where s: "Regex.rel_regex (ev V) r s"
    "\<And>V' r'. Regex.rel_regex (ev V') r' s \<Longrightarrow> ev V' (Formula.MatchF I r') x"
    by blast
  have "Regex.rel_regex (ev V) (Regex.map_regex share_rw r) s"
    unfolding regex.rel_map by (rule regex.rel_mono_strong[OF s(1)]) (rule MatchF(1))
  then show ?case
    using s(2) by simp
next
  case (MatchP I r)
  from ev_MatchP[OF MatchP(2)] obtain s where s: "Regex.rel_regex (ev V) r s"
    "\<And>V' r'. Regex.rel_regex (ev V') r' s \<Longrightarrow> ev V' (Formula.MatchP I r') x"
    by blast
  have "Regex.rel_regex (ev V) (Regex.map_regex share_rw r) s"
    unfolding regex.rel_map by (rule regex.rel_mono_strong[OF s(1)]) (rule MatchP(1))
  then show ?case
    using s(2) by simp
next
  case (Release \<phi> I \<psi>)
  then show ?case
    by (auto intro: ev_share_rel elim!: binaryE(6))
qed (simp | fastforce elim: unaryE binaryE)+

lemma (in functional) val_share_rw: "val V (share_rw \<phi>) = val V \<phi>"
  by (rule ev_share_rw) (rule refl)

lemma fvi_share_opt[simp]: "Formula.fvi b (share_opt \<phi>) = Formula.fvi b \<phi>"
  by (simp add: share_opt_def Let_def)

lemma nfv_share_opt[simp]: "Formula.nfv (share_opt \<phi>) = Formula.nfv \<phi>"
  by (simp add: share_opt_def Let_def)

lemma sat_share_opt[simp]: "Formula.sat \<sigma> V v i (share_opt \<phi>) = Formula.sat \<sigma> V v i \<phi>"
  using sat.val_share_rw[of \<sigma> V \<phi>] by (simp add: share_opt_def Let_def fun_eq_iff)

lemma progress_share_opt[simp]: "progress \<sigma> P (share_opt \<phi>) j = progress \<sigma> P \<phi> j"
  by (simp add: share_opt_def Let_def progress.val_share_rw)

lemma wty_share_opt: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> share_opt \<phi>"
  by (simp add: share_opt_def Let_def wty.ev_share_rw)

lemma mmonitorable_share_opt: "mmonitorable \<phi> \<Longrightarrow> mmonitorable (share_opt \<phi>)"
  by (simp add: share_opt_def Let_def)

(*<*)
end
(*>*)
