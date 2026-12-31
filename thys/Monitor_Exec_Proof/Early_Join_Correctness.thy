(*<*)
theory Early_Join_Correctness
  imports "Monitor_Exec.Early_Join" Freeze_Floating_Correctness
begin
(*>*)

section \<open>Correctness of joining early\<close>

subsection \<open>One conjunction\<close>

lemma fvi_nest[simp]: "(\<Union>\<phi>\<in>set (nest P l). Formula.fvi b \<phi>) = (\<Union>\<phi>\<in>set l. Formula.fvi b \<phi>)"
  by (auto simp: nest_def)

lemma fvi_fold_nest[simp]:
  "(\<Union>\<phi>\<in>set (fold (\<lambda>g. nest (P g)) gs l). Formula.fvi b \<phi>) = (\<Union>\<phi>\<in>set l. Formula.fvi b \<phi>)"
  by (induct gs arbitrary: l) simp_all

lemma fvi_nest_all[simp]: "(\<Union>\<phi>\<in>set (nest_all E l). Formula.fvi b \<phi>) = (\<Union>\<phi>\<in>set l. Formula.fvi b \<phi>)"
  by (simp add: nest_all_def)

locale nestable = compositional ev tab
  for ev :: "(Formula.name \<times> nat \<rightharpoonup> 'd) \<Rightarrow> 't Formula.formula \<Rightarrow> 'x \<Rightarrow> bool" and tab :: "nat \<Rightarrow> 'x \<Rightarrow> 'd" +
  assumes ev_nested: "filter P l \<noteq> [] \<Longrightarrow> ev V (Formula.Ands l) x \<Longrightarrow>
    ev V (Formula.Ands (Formula.Ands (filter P l) # filter (Not \<circ> P) l)) x"
begin

lemma ev_nest: "ev V (Formula.Ands l) x \<Longrightarrow> ev V (Formula.Ands (nest P l)) x"
  by (cases "filter P l") (auto simp: nest_def dest: ev_nested[of P, rotated])

lemma ev_fold_nest: "ev V (Formula.Ands l) x \<Longrightarrow> ev V (Formula.Ands (fold (\<lambda>g. nest (P g)) gs l)) x"
  by (induct gs arbitrary: l) (simp_all add: ev_nest)

lemma ev_nest_all: "ev V (Formula.Ands l) x \<Longrightarrow> ev V (Formula.Ands (nest_all E l)) x"
  by (simp add: nest_all_def ev_fold_nest)

end

interpretation sat_nest: nestable "\<lambda>V \<phi> x. (\<lambda>v i. Formula.sat \<sigma> V v i \<phi>) = x" "\<lambda>_ x. x" for \<sigma>
  by unfold_locales (auto simp: fun_eq_iff)

interpretation progress_nest: nestable "\<lambda>P \<phi> x. progress \<sigma> P \<phi> j = x" "\<lambda>_ x. x" for \<sigma> j
proof (unfold_locales, goal_cases)
  case (1 P l V x)
  let ?p = "\<lambda>\<phi>. progress \<sigma> V \<phi> j"
  let ?A = "?p ` set (filter P l)" and ?B = "?p ` set (filter (Not \<circ> P) l)"
  have "Min (insert (Min ?A) ?B) = Min (?A \<union> ?B)"
    using 1(1) by (cases "?B = {}") (simp_all add: Min_Un Min_insert del: set_filter)
  moreover have "?A \<union> ?B = ?p ` set l"
    by auto
  ultimately show ?case
    using 1 by (auto simp del: set_filter)
qed

interpretation wty_nest: nestable "\<lambda>S \<phi> E. S, E \<turnstile> \<phi>" "\<lambda>k E. tabulate E 0 k"
  by unfold_locales (auto simp: wty_iffs)

subsection \<open>Rewrite\<close>

lemma fvi_early_rw[simp]: "Formula.fvi b (early_rw E \<phi>) = Formula.fvi b \<phi>"
  by (induct \<phi> arbitrary: b E) (auto simp: fv_regex_alt regex.set_map)

lemma nfv_early_rw[simp]: "Formula.nfv (early_rw E \<phi>) = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)

lemma (in nestable) ev_early_rw: "ev V \<phi> x \<Longrightarrow> ev V (early_rw E \<phi>) x"
proof (induct \<phi> arbitrary: E V x)
  case (Let p \<phi> \<psi>)
  show ?case
    unfolding early_rw.simps
    by (rule bindingI(4)[OF nfv_early_rw _ _ Let(3)]) (auto simp: scope_def intro: Let(1,2))
next
  case (Frz p \<phi> \<psi>)
  show ?case
    unfolding early_rw.simps by (rule bindingI(1)[OF nfv_early_rw _ _ Frz(3)]) (auto simp: scope_def intro: Frz(1,2))
next
  case (LetPast p \<phi> \<psi>)
  show ?case
    unfolding early_rw.simps
    by (rule bindingI(2)[OF nfv_early_rw _ _ LetPast(3)]) (auto simp: scope_def intro: LetPast(1,2))
next
  case (LetRec p \<phi> \<psi>)
  show ?case
    unfolding early_rw.simps
    by (rule bindingI(3)[OF nfv_early_rw _ _ LetRec(3)]) (auto simp: scope_def intro: LetRec(1,2))
next
  case (Ands l)
  from ev_Ands[OF Ands(2)] obtain ys where ys: "list_all2 (ev V) l ys"
    "\<And>V' l'. list_all2 (ev V') l' ys \<Longrightarrow> ev V' (Formula.Ands l') x"
    by blast
  have "list_all2 (ev V) (map (early_rw E) l) ys"
    unfolding list.rel_map by (rule list.rel_mono_strong[OF ys(1)]) (rule Ands(1))
  then show ?case
    using ys(2) by (simp add: ev_nest_all)
next
  case (MatchF I r)
  from ev_MatchF[OF MatchF(2)] obtain s where s: "Regex.rel_regex (ev V) r s"
    "\<And>V' r'. Regex.rel_regex (ev V') r' s \<Longrightarrow> ev V' (Formula.MatchF I r') x"
    by blast
  have "Regex.rel_regex (ev V) (Regex.map_regex (early_rw E) r) s"
    unfolding regex.rel_map by (rule regex.rel_mono_strong[OF s(1)]) (rule MatchF(1))
  then show ?case
    using s(2) by simp
next
  case (MatchP I r)
  from ev_MatchP[OF MatchP(2)] obtain s where s: "Regex.rel_regex (ev V) r s"
    "\<And>V' r'. Regex.rel_regex (ev V') r' s \<Longrightarrow> ev V' (Formula.MatchP I r') x"
    by blast
  have "Regex.rel_regex (ev V) (Regex.map_regex (early_rw E) r) s"
    unfolding regex.rel_map by (rule regex.rel_mono_strong[OF s(1)]) (rule MatchP(1))
  then show ?case
    using s(2) by simp
qed (simp | fastforce elim: unaryE binaryE)+

lemma fvi_early_opt[simp]: "Formula.fvi b (early_opt \<phi>) = Formula.fvi b \<phi>"
  by (simp add: early_opt_def Let_def)

lemma nfv_early_opt[simp]: "Formula.nfv (early_opt \<phi>) = Formula.nfv \<phi>"
  by (simp add: early_opt_def Let_def)

lemma sat_early_opt[simp]: "Formula.sat \<sigma> V v i (early_opt \<phi>) = Formula.sat \<sigma> V v i \<phi>"
  using sat_nest.ev_early_rw[OF refl, of \<sigma> V "[]" \<phi>] by (simp add: early_opt_def Let_def fun_eq_iff)

lemma progress_early_opt[simp]: "progress \<sigma> P (early_opt \<phi>) j = progress \<sigma> P \<phi> j"
  by (simp add: early_opt_def Let_def progress_nest.ev_early_rw)

lemma wty_early_opt: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> early_opt \<phi>"
  by (simp add: early_opt_def Let_def wty_nest.ev_early_rw)

lemma mmonitorable_early_opt: "mmonitorable \<phi> \<Longrightarrow> mmonitorable (early_opt \<phi>)"
  by (simp add: early_opt_def Let_def)

(*<*)
end
(*>*)
