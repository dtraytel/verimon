(*<*)
theory Exec_Preparation_Correctness
  imports "Monitor_Exec.Exec_Preparation" Exec_Compiler_Correctness Freeze_Hoisting_Correctness Freeze_Floating_Correctness Let_Inlining_Correctness Early_Join_Correctness Release_Sharing_Correctness Closure_Linearization_Correctness "Monitor_Algorithm_Proof.Correct_Preparation" "Monitor_Impl_Proof.Monitor_Instance_Valid"
begin
(*>*)

section \<open>Correctness of the preparation\<close>

subsection \<open>Moving comparisons inward\<close>

lemma is_cmp_cases:
  assumes "is_cmp c"
  obtains t1 t2 where "c = Formula.Less t1 t2" | t1 t2 where "c = Formula.LessEq t1 t2"
  | t1 t2 where "c = Formula.Eq t1 t2" "\<not> (Formula.is_Const t1 \<and> Formula.is_Const t2)"
  using assms by (cases c) (simp_all add: is_cmp_def)

lemma eqc_Some: "eqc c = Some (x, d) \<Longrightarrow>
  c = Formula.Eq (Formula.Var x) (Formula.Const d) \<or> c = Formula.Eq (Formula.Const d) (Formula.Var x)"
  by (auto simp: eqc_def split: Formula.formula.splits Formula.trm.splits)

lemma eqc_safe: "eqc c \<noteq> None \<Longrightarrow> safe_formula c"
  by (auto dest!: eqc_Some)

lemma sat_eqc: "eqc c = Some (x, d) \<Longrightarrow> Formula.sat \<sigma> V v i c \<longleftrightarrow> v ! x = d"
  by (auto dest!: eqc_Some)

lemma fvi_eqc: "eqc c = Some (x, d) \<Longrightarrow> Formula.fvi b c = Formula.fvi_trm b (Formula.Var x)"
  by (auto dest!: eqc_Some)

lemma eval_inst_trm: "v ! x = d \<Longrightarrow> Formula.eval_trm v (inst_trm x d t) = Formula.eval_trm v t"
  by (cases t) (auto simp: inst_trm_def)

lemma fvi_trm_inst_trm:
  "Formula.fvi_trm b (inst_trm x d t) \<subseteq> Formula.fvi_trm b t"
  "Formula.fvi_trm b t \<subseteq> Formula.fvi_trm b (inst_trm x d t) \<union> Formula.fvi_trm b (Formula.Var x)"
  by (cases t; auto simp: inst_trm_def)+

lemma is_Var_Const_inst_trm:
  "Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow> Formula.is_Var (inst_trm x d t) \<or> Formula.is_Const (inst_trm x d t)"
  by (cases t) (auto simp: inst_trm_def)

lemma fvi_and_sel[simp]: "Formula.fvi b (and_sel \<beta> c) = Formula.fvi b (Formula.And \<beta> c)"
proof (induction \<beta> c arbitrary: b rule: and_sel.induct)
  case (1 r ts c)
  show ?case
  proof (cases "eqc c")
    case (Some xd)
    obtain x d where xd: "eqc c = Some (x, d)"
      using Some by (cases xd) auto
    have "(\<Union>t\<in>set ts. Formula.fvi_trm b (inst_trm x d t)) \<union> Formula.fvi b c =
      (\<Union>t\<in>set ts. Formula.fvi_trm b t) \<union> Formula.fvi b c"
      using fvi_trm_inst_trm[where b=b and x=x and d=d] unfolding fvi_eqc[OF xd] by blast
    then show ?thesis
      using xd by simp
  qed simp
qed auto

lemma sat_and_sel[simp]: "Formula.sat \<sigma> V v i (and_sel \<beta> c) = Formula.sat \<sigma> V v i (Formula.And \<beta> c)"
proof (induction \<beta> c rule: and_sel.induct)
  case (1 r ts c)
  show ?case
  proof (cases "eqc c")
    case (Some xd)
    obtain x d where xd: "eqc c = Some (x, d)"
      using Some by (cases xd) auto
    show ?thesis
    proof (cases "Formula.sat \<sigma> V v i c")
      case True
      then have m: "map (Formula.eval_trm v \<circ> inst_trm x d) ts = map (Formula.eval_trm v) ts"
        using sat_eqc[OF xd] by (simp add: eval_inst_trm)
      show ?thesis
        using True xd by (simp add: m split: option.splits)
    next
      case False
      with xd show ?thesis
        by simp
    qed
  qed simp
qed auto

lemma future_bounded_and_sel[simp]:
  "Safety.future_bounded (and_sel \<beta> c) = Safety.future_bounded (Formula.And \<beta> c)"
  by (induction \<beta> c rule: and_sel.induct) (auto split: option.splits)

lemma and_sel_And: "\<exists>a b. and_sel \<beta> c = Formula.And a b"
  by (induction \<beta> c rule: and_sel.induct) (auto split: option.splits)

lemma progress_and_sel:
  "progress \<sigma> P (and_sel \<beta> c) j = progress \<sigma> P (Formula.And \<beta> c) j"
  by (induction \<beta> c rule: and_sel.induct) (auto split: option.splits simp: min.assoc min.commute min.left_commute)

lemma safe_And_cmp': "is_cmp c \<Longrightarrow> Formula.fv c \<subseteq> Formula.fv X \<Longrightarrow> safe_formula (Formula.And X c) = safe_formula X"
  by (erule is_cmp_cases) (auto simp: safe_assignment_def)

lemma cmp_is_constraint: "is_cmp c \<Longrightarrow> is_constraint c"
  by (erule is_cmp_cases) simp_all

lemma safe_and_sel:
  "safe_formula \<beta> \<Longrightarrow> is_cmp c \<Longrightarrow> Formula.fv c \<subseteq> Formula.fv \<beta> \<Longrightarrow> safe_formula (and_sel \<beta> c)"
proof (induction \<beta> c rule: and_sel.induct)
  case (1 r ts c)
  show ?case
  proof (cases "eqc c")
    case None
    then show ?thesis
      using 1(1) by (simp add: safe_And_cmp'[OF 1(2,3)] del: safe_formula.simps)
  next
    case (Some xd)
    obtain x d where xd: "eqc c = Some (x, d)"
      using Some by (cases xd) auto
    have "safe_formula (Formula.Pred r (map (inst_trm x d) ts))"
      using 1(1) is_Var_Const_inst_trm[of _ x d] by fastforce
    then show ?thesis
      using xd eqc_safe[of c] by simp
  qed
next
  case (2 \<beta> c0 c)
  show ?case
  proof (cases "eqc c0 \<noteq> None \<and> eqc c \<noteq> None \<and> Formula.fv c \<subseteq> Formula.fv \<beta>")
    case True
    then have "safe_formula (and_sel \<beta> c)"
      using 2 by simp
    then show ?thesis
      using True eqc_safe[of c0] by simp
  next
    case False
    then have "and_sel (Formula.And \<beta> c0) c = Formula.And (Formula.And \<beta> c0) c"
      by auto
    then show ?thesis
      using 2(2) by (simp add: safe_And_cmp'[OF 2(3,4)] del: safe_formula.simps)
  qed
qed (simp_all add: safe_And_cmp' del: safe_formula.simps)

lemma cstr_into_cases:
  assumes "cstr_into c e = Some e'"
  obtains "e' = Formula.And e c" "safe_formula e" "Formula.fv c \<subseteq> Formula.fv e" "\<not> safe_formula c"
  | \<alpha> I \<beta> where "e = Formula.Since \<alpha> I \<beta>" "e' = Formula.Since \<alpha> I (and_sel \<beta> c)"
      "safe_formula e" "Formula.fv c \<subseteq> Formula.fv \<beta>"
  | \<alpha> I \<beta> where "e = Formula.Until \<alpha> I \<beta>" "e' = Formula.Until \<alpha> I (and_sel \<beta> c)"
      "safe_formula e" "Formula.fv c \<subseteq> Formula.fv \<beta>"
  | "e' = and_sel e c" "safe_formula e" "Formula.fv c \<subseteq> Formula.fv e" "eqc c \<noteq> None"
proof (cases "is_wagg e \<and> \<not> safe_formula c \<and> safe_formula e \<and> Formula.fv c \<subseteq> Formula.fv e")
  case True
  then show ?thesis
    using assms that(1) by (simp add: cstr_into_def)
next
  case False
  show ?thesis
  proof (cases e)
    case (Since \<alpha> I \<beta>)
    then show ?thesis
      using assms False that(2) by (simp add: cstr_into_def is_wagg_def split: if_splits)
  next
    case (Until \<alpha> I \<beta>)
    then show ?thesis
      using assms False that(3) by (simp add: cstr_into_def is_wagg_def split: if_splits)
  qed (use assms False that(4) in \<open>simp_all add: cstr_into_def is_wagg_def split: if_splits\<close>)
qed

lemma sat_cmp_time: "is_cmp c \<Longrightarrow> Formula.sat \<sigma> V v i c = Formula.sat \<sigma> V v k c"
  by (erule is_cmp_cases) simp_all

lemma progress_And_cmp:
  assumes "is_cmp c" "pred_mapping (\<lambda>x. x \<le> j) P"
  shows "progress \<sigma> P (Formula.And \<beta> c) j = progress \<sigma> P \<beta> j"
  using assms(1) progress_le_gen[OF assms(2), of \<sigma> \<beta>]
  by (cases rule: is_cmp_cases) (simp_all add: min_absorb1)

lemma cstr_into_Some:
  assumes s: "cstr_into c e = Some e'" and c: "is_cmp c"
  shows "safe_formula e" "Formula.fv c \<subseteq> Formula.fv e"
    "Formula.fvi b e' = Formula.fvi b (Formula.And e c)"
    "safe_formula e'"
    "Safety.future_bounded e' = Safety.future_bounded (Formula.And e c)"
    "pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow> progress \<sigma> P e' j = progress \<sigma> P (Formula.And e c) j"
    "(\<exists>a b. e' = Formula.And a b) \<or> (\<exists>a I b. e' = Formula.Since a I b) \<or> (\<exists>a I b. e' = Formula.Until a I b)"
proof -
  have pc: "progress \<sigma> P c j = j" for P
    using c by (cases rule: is_cmp_cases) simp_all
  from s show "safe_formula e" "Formula.fv c \<subseteq> Formula.fv e"
    by (cases rule: cstr_into_cases; auto)+
  from s show "Formula.fvi b e' = Formula.fvi b (Formula.And e c)"
    by (cases rule: cstr_into_cases) auto
  from s show "safe_formula e'"
  proof (cases rule: cstr_into_cases)
    case 1
    then show ?thesis using c by (auto simp: cmp_is_constraint)
  next
    case (2 \<alpha> I \<beta>)
    have "safe_formula (and_sel \<beta> c)"
      using 2 c by (intro safe_and_sel) auto
    with 2 show ?thesis
      by auto
  next
    case (3 \<alpha> I \<beta>)
    have "safe_formula (and_sel \<beta> c)"
      using 3 c by (intro safe_and_sel) auto
    with 3 show ?thesis
      by auto
  next
    case 4
    then show ?thesis using c by (simp add: safe_and_sel)
  qed
  from s show "Safety.future_bounded e' = Safety.future_bounded (Formula.And e c)"
    by (cases rule: cstr_into_cases) (use c in \<open>auto elim: is_cmp_cases\<close>)
  show "progress \<sigma> P e' j = progress \<sigma> P (Formula.And e c) j" if pm: "pred_mapping (\<lambda>x. x \<le> j) P"
  proof -
    have pe: "progress \<sigma> P (Formula.And e c) j = progress \<sigma> P e j"
      by (rule progress_And_cmp[OF c pm])
    have pb: "progress \<sigma> P (and_sel \<beta> c) j = progress \<sigma> P \<beta> j" for \<beta>
      unfolding progress_and_sel by (rule progress_And_cmp[OF c pm])
    from s show ?thesis
      unfolding pe by (cases rule: cstr_into_cases)
        (auto simp: pc pb progress_le_gen[OF pm] min_absorb1 intro!: arg_cong[where f=Inf])
  qed
  from s show "(\<exists>a b. e' = Formula.And a b) \<or> (\<exists>a I b. e' = Formula.Since a I b) \<or> (\<exists>a I b. e' = Formula.Until a I b)"
    by (cases rule: cstr_into_cases) (auto simp: and_sel_And)
qed

lemma cstr_into_sat:
  assumes s: "cstr_into c e = Some e'" and c: "is_cmp c"
  shows "Formula.sat \<sigma> V v i e' = Formula.sat \<sigma> V v i (Formula.And e c)"
proof -
  note t = sat_cmp_time[OF c]
  show "Formula.sat \<sigma> V v i e' = Formula.sat \<sigma> V v i (Formula.And e c)"
  proof (cases "Formula.sat \<sigma> V v i c")
    case True
    then have ck: "Formula.sat \<sigma> V v k c" for k
      using t by blast
    from s show ?thesis
      by (cases rule: cstr_into_cases) (auto simp: ck)
  next
    case False
    then have ck: "\<not> Formula.sat \<sigma> V v k c" for k
      using t by blast
    from s show ?thesis
      by (cases rule: cstr_into_cases) (auto simp: ck)
  qed
qed

lemma wty_inst_trm: "E \<turnstile> t :: ty \<Longrightarrow> ty_of d = E x \<Longrightarrow> E \<turnstile> inst_trm x d t :: ty"
  by (cases t) (auto simp: inst_trm_def intro: wty_trm.intros elim: wty_trm.cases)

lemma wty_eqc: "eqc c = Some (x, d) \<Longrightarrow> S, E \<turnstile> c \<Longrightarrow> ty_of d = E x"
  by (auto dest!: eqc_Some elim!: wty_formula.cases wty_trm.cases)

lemma wty_and_sel: "S, E \<turnstile> Formula.And \<beta> c \<Longrightarrow> S, E \<turnstile> and_sel \<beta> c"
proof (induction \<beta> c rule: and_sel.induct)
  case (1 r ts c)
  have wp: "S, E \<turnstile> Formula.Pred r ts" and wc: "S, E \<turnstile> c"
    using wty_formula_AndD[OF 1] by simp_all
  show ?case
  proof (cases "eqc c")
    case (Some xd)
    obtain x d where xd: "eqc c = Some (x, d)"
      using Some by (cases xd) auto
    have td: "ty_of d = E x"
      by (rule wty_eqc[OF xd wc])
    from wp obtain tys where "S (r, length ts) = Some tys" "list_all2 (\<lambda>tm ty. E \<turnstile> tm :: ty) ts tys"
      by (cases rule: wty_formula.cases) auto
    then have "S, E \<turnstile> Formula.Pred r (map (inst_trm x d) ts)"
      by (intro wty_formula.Pred) (auto simp: list.rel_map elim!: list_all2_mono intro: wty_inst_trm[of E _ _ d x, OF _ td])
    then have "S, E \<turnstile> Formula.And (Formula.Pred r (map (inst_trm x d) ts)) c"
      using wc by (rule wty_formula.And)
    then show ?thesis
      using xd by simp
  qed (use 1 in simp)
next
  case (2 \<beta> c0 c)
  have a: "S, E \<turnstile> Formula.And \<beta> c0" "S, E \<turnstile> c"
    using wty_formula_AndD[OF 2(2)] by simp_all
  then have w: "S, E \<turnstile> \<beta>" "S, E \<turnstile> c0"
    using wty_formula_AndD[OF a(1)] by simp_all
  show ?case
    using 2(1) a w by (auto intro!: wty_formula.And)
qed simp_all

lemma cstr_into_wty:
  assumes s: "cstr_into c e = Some e'" and w: "S, E \<turnstile> Formula.And e c"
  shows "S, E \<turnstile> e'"
proof -
  have we: "S, E \<turnstile> e" and wc: "S, E \<turnstile> c"
    using wty_formula_AndD[OF w] by simp_all
  from s show ?thesis
    by (cases rule: cstr_into_cases)
      (use w we wc in \<open>auto intro!: wty_formula.intros wty_and_sel elim: wty_formula.cases\<close>)
qed

lemma ands_cstr_Some:
  "ands_cstr c l = Some l' \<Longrightarrow> \<exists>xs e ys e'. l = xs @ e # ys \<and> l' = xs @ e' # ys \<and> cstr_into c e = Some e'"
proof (induct l arbitrary: l')
  case (Cons e es)
  show ?case
  proof (cases "cstr_into c e")
    case (Some e')
    with Cons.prems show ?thesis by (intro exI[of _ "[]"]) auto
  next
    case None
    with Cons.prems obtain l'' where l'': "ands_cstr c es = Some l''" "l' = e # l''" by auto
    from Cons.hyps[OF l''(1)] obtain xs e' ys e'' where
      "es = xs @ e' # ys" "l'' = xs @ e'' # ys" "cstr_into c e' = Some e''"
      by blast
    with l''(2) show ?thesis by (intro exI[of _ "e # xs"]) auto
  qed
qed simp

lemma and_cstr_cases:
  obtains (Same) "and_cstr X c = Formula.And X c"
  | (Ands) xs e ys e' where "X = Formula.Ands (xs @ e # ys)" "is_cmp c" "cstr_into c e = Some e'"
    "and_cstr X c = Formula.Ands (xs @ e' # ys)"
  | (Into) X' where "is_cmp c" "cstr_into c X = Some X'" "and_cstr X c = X'"
proof (cases "is_cmp c")
  case True
  show thesis
  proof (cases "\<exists>l. X = Formula.Ands l")
    case True
    then obtain l where l: "X = Formula.Ands l" by blast
    show thesis
    proof (cases "ands_cstr c l")
      case None
      then show thesis using that(1) \<open>is_cmp c\<close> by (simp add: and_cstr_def l)
    next
      case (Some l')
      from ands_cstr_Some[OF Some] obtain xs e ys e' where
        t: "l = xs @ e # ys" "l' = xs @ e' # ys" "cstr_into c e = Some e'" by blast
      show thesis by (rule that(2)[of xs e ys e']) (use Some \<open>is_cmp c\<close> t in \<open>simp_all add: and_cstr_def l\<close>)
    qed
  next
    case False
    then have a: "and_cstr X c = (case cstr_into c X of Some X' \<Rightarrow> X' | None \<Rightarrow> Formula.And X c)"
      using \<open>is_cmp c\<close> by (auto simp: and_cstr_def split: Formula.formula.splits)
    show thesis
      using a that(1) that(3)[OF \<open>is_cmp c\<close>] by (cases "cstr_into c X") simp_all
  qed
next
  case False
  then show thesis using that(1) by (simp add: and_cstr_def)
qed

lemma and_cstr_shape: "(\<exists>a b. and_cstr X c = Formula.And a b) \<or> (\<exists>l. and_cstr X c = Formula.Ands l) \<or>
  (\<exists>a I b. and_cstr X c = Formula.Since a I b) \<or> (\<exists>a I b. and_cstr X c = Formula.Until a I b)"
proof (cases rule: and_cstr_cases[of X c])
  case (Into X')
  then show ?thesis
    using cstr_into_Some(7)[OF Into(2,1)] by auto
qed auto

lemma and_cstr_shapes[simp]:
  "\<not> is_constraint (and_cstr X c)"
  "\<not> safe_assignment Y (and_cstr X c)"
  "and_cstr X c \<noteq> Formula.Neg \<psi>"
  "remove_neg (and_cstr X c) = and_cstr X c"
  "\<not> Formula.is_Trigger (and_cstr X c)"
  "\<not> Formula.is_Release (and_cstr X c)"
  "and_cstr X c \<noteq> Formula.Eq t1 t2"
  "and_cstr X c \<noteq> Formula.Less t1 t2"
  "and_cstr X c \<noteq> Formula.LessEq t1 t2"
  using and_cstr_shape[of X c] by (elim disjE exE; simp add: safe_assignment_def)+

lemma fvi_and_cstr[simp]: "Formula.fvi b (and_cstr X c) = Formula.fvi b (Formula.And X c)"
proof (cases rule: and_cstr_cases[of X c])
  case (Ands xs e ys e')
  then show ?thesis
    using cstr_into_Some(3)[OF Ands(3,2)] by auto
next
  case (Into X')
  then show ?thesis
    using cstr_into_Some(3)[OF Into(2,1)] by auto
qed simp

lemma sat_and_cstr[simp]:
  "Formula.sat \<sigma> V v i (and_cstr X c) = Formula.sat \<sigma> V v i (Formula.And X c)"
proof (cases rule: and_cstr_cases[of X c])
  case (Ands xs e ys e')
  then show ?thesis
    using cstr_into_sat[OF Ands(3,2)] by auto
next
  case (Into X')
  then show ?thesis
    using cstr_into_sat[OF Into(2,1)] by auto
qed simp

lemma future_bounded_and_cstr[simp]:
  "Safety.future_bounded (and_cstr X c) = Safety.future_bounded (Formula.And X c)"
proof (cases rule: and_cstr_cases[of X c])
  case (Ands xs e ys e')
  then show ?thesis
    using cstr_into_Some(5)[OF Ands(3,2)] by auto
next
  case (Into X')
  then show ?thesis
    using cstr_into_Some(5)[OF Into(2,1)] by auto
qed simp

lemma progress_and_cstr:
  assumes pm: "pred_mapping (\<lambda>x. x \<le> j) P"
  shows "progress \<sigma> P (and_cstr X c) j = progress \<sigma> P (Formula.And X c) j"
proof (cases rule: and_cstr_cases[of X c])
  case (Ands xs e ys e')
  from Ands(2) have pc: "progress \<sigma> P c j = j" by (cases rule: is_cmp_cases) simp_all
  have pe: "progress \<sigma> P e' j = min (progress \<sigma> P e j) j"
    by (subst cstr_into_Some(6)[OF Ands(3,2) pm]) (simp add: pc)
  show ?thesis
    using Ands pc pe
    by (cases "set (map (\<lambda>\<phi>. progress \<sigma> P \<phi> j) xs) \<union> set (map (\<lambda>\<phi>. progress \<sigma> P \<phi> j) ys) = {}")
      (auto simp: min.assoc min.commute min.left_commute)
next
  case (Into X')
  then show ?thesis using cstr_into_Some(6)[OF Into(2,1) pm] by simp
qed simp

lemma safe_Ands_replace:
  assumes "safe_formula e" "safe_formula e'" "Formula.fv e' = Formula.fv e"
  shows "safe_formula (Formula.Ands (xs @ e' # ys)) = safe_formula (Formula.Ands (xs @ e # ys))"
  using assms by simp

lemma safe_and_cstr[simp]: "safe_formula (and_cstr X c) = safe_formula (Formula.And X c)"
proof (cases rule: and_cstr_cases[of X c])
  case (Ands xs e ys e')
  note e = cstr_into_Some[OF Ands(3,2)]
  have fe: "Formula.fv e' = Formula.fv e"
    using e(2) e(3)[of 0] by auto
  have l: "safe_formula (Formula.Ands (xs @ e' # ys)) = safe_formula (Formula.Ands (xs @ e # ys))"
    by (rule safe_Ands_replace[OF e(1) e(4) fe])
  have "Formula.fv c \<subseteq> Formula.fv (Formula.Ands (xs @ e # ys))"
    using e(2) by auto
  then have r: "safe_formula (Formula.And X c) = safe_formula (Formula.Ands (xs @ e # ys))"
    unfolding Ands(1) by (rule safe_And_cmp'[OF Ands(2)])
  show ?thesis
    by (simp only: Ands(4) l r)
next
  case (Into X')
  note e = cstr_into_Some[OF Into(2,1)]
  show ?thesis
    using e(1,2,4) by (simp add: Into(3) cmp_is_constraint[OF Into(1)])
qed simp

lemma wty_and_cstr:
  assumes "S, E \<turnstile> Formula.And X c"
  shows "S, E \<turnstile> and_cstr X c"
proof (cases rule: and_cstr_cases[of X c])
  case (Ands xs e ys e')
  from assms have a: "S, E \<turnstile> Formula.Ands (xs @ e # ys)" "S, E \<turnstile> c"
    unfolding Ands(1) by (auto dest: wty_formula_AndD)
  have "S, E \<turnstile> e'"
    using wty_formula_AndsD[OF a(1)] a(2) by (auto intro!: cstr_into_wty[OF Ands(3)] wty_formula.And)
  then have "\<forall>\<phi> \<in> set (xs @ e' # ys). S, E \<turnstile> \<phi>"
    using wty_formula_AndsD[OF a(1)] by auto
  then show ?thesis
    unfolding Ands(4) by (rule wty_formula.Ands)
next
  case (Into X')
  then show ?thesis using cstr_into_wty[OF Into(2) assms] by simp
qed (use assms in simp)

subsection \<open>Constraints moved into the conjuncts of a multiway conjunction\<close>

lemma cstr_map_cmp: "is_cmp c' \<Longrightarrow> cstr_map c c' = c'"
  by (erule is_cmp_cases) (simp_all add: cstr_map_def cstr_into_def is_wagg_def is_psel_def)

lemma cstr_map_facts:
  assumes c: "is_cmp c"
  shows "Formula.fvi b (cstr_map c e) = Formula.fvi b e"
    "safe_formula (cstr_map c e) = safe_formula e"
    "Formula.fv (cstr_map c e) = Formula.fv e"
    "\<not> safe_formula e \<Longrightarrow> cstr_map c e = e"
    "Safety.future_bounded (cstr_map c e) = Safety.future_bounded e"
proof -
  have fb: "Safety.future_bounded c"
    using c by (cases rule: is_cmp_cases) simp_all
  show "Formula.fvi b (cstr_map c e) = Formula.fvi b e" for b
  proof (cases "cstr_into c e")
    case (Some e')
    note E = cstr_into_Some[OF Some c]
    have "Formula.fvi b c \<subseteq> Formula.fvi b e"
      using E(2) Formula.fvi_iff_fv[of _ b c] Formula.fvi_iff_fv[of _ b e] by blast
    then show ?thesis
      using E(3)[of b] Some by (auto simp: cstr_map_def)
  qed (simp add: cstr_map_def)
  then show "Formula.fv (cstr_map c e) = Formula.fv e"
    by blast
  show "safe_formula (cstr_map c e) = safe_formula e"
    using cstr_into_Some(1,4)[OF _ c] by (cases "cstr_into c e") (auto simp: cstr_map_def)
  show "\<not> safe_formula e \<Longrightarrow> cstr_map c e = e"
    using cstr_into_Some(1)[OF _ c] by (cases "cstr_into c e") (auto simp: cstr_map_def)
  show "Safety.future_bounded (cstr_map c e) = Safety.future_bounded e"
    using cstr_into_Some(5)[OF _ c] fb by (cases "cstr_into c e") (auto simp: cstr_map_def)
qed

lemma cstr_map_sat:
  "is_cmp c \<Longrightarrow> Formula.sat \<sigma> V v i c \<Longrightarrow> Formula.sat \<sigma> V v i (cstr_map c e) = Formula.sat \<sigma> V v i e"
  using cstr_into_sat by (cases "cstr_into c e") (auto simp: cstr_map_def)

lemma cstr_map_progress:
  assumes c: "is_cmp c" and pm: "pred_mapping (\<lambda>x. x \<le> j) P"
  shows "progress \<sigma> P (cstr_map c e) j = progress \<sigma> P e j"
proof (cases "cstr_into c e")
  case (Some e')
  then show ?thesis
    unfolding cstr_map_def Some option.case cstr_into_Some(6)[OF Some c pm] progress_And_cmp[OF c pm] by simp
qed (simp add: cstr_map_def)

lemma cstr_map_wty: "S, E \<turnstile> e \<Longrightarrow> S, E \<turnstile> c \<Longrightarrow> S, E \<turnstile> cstr_map c e"
proof (cases "cstr_into c e")
  case (Some e')
  assume "S, E \<turnstile> e" "S, E \<turnstile> c"
  then have "S, E \<turnstile> e'"
    by (intro cstr_into_wty[OF Some] wty_formula.And)
  then show ?thesis
    using Some by (simp add: cstr_map_def)
qed (simp add: cstr_map_def)

lemma ands_map_cstr:
  assumes c: "is_cmp c" "c \<in> set l"
  shows "Formula.fvi b (Formula.Ands (map (cstr_map c) l)) = Formula.fvi b (Formula.Ands l)"
    "safe_formula (Formula.Ands (map (cstr_map c) l)) = safe_formula (Formula.Ands l)"
    "Safety.future_bounded (Formula.Ands (map (cstr_map c) l)) = Safety.future_bounded (Formula.Ands l)"
proof -
  note F = cstr_map_facts[OF c(1)]
  show "Formula.fvi b (Formula.Ands (map (cstr_map c) l)) = Formula.fvi b (Formula.Ands l)"
    by (simp add: F(1))
  have n: "map (cstr_map c) (filter (\<lambda>x. \<not> safe_formula x) l) = filter (\<lambda>x. \<not> safe_formula x) l"
    by (rule map_idI) (simp add: F(4))
  have p: "partition safe_formula (map (cstr_map c) l) =
    (map (cstr_map c) (filter safe_formula l), filter (Not \<circ> safe_formula) l)"
    by (auto simp: filter_map o_def F(2) n cong: filter_cong)
  show "safe_formula (Formula.Ands (map (cstr_map c) l)) = safe_formula (Formula.Ands l)"
    unfolding safe_formula.simps p by (auto simp: F(3))
  show "Safety.future_bounded (Formula.Ands (map (cstr_map c) l)) = Safety.future_bounded (Formula.Ands l)"
    by (simp add: list.pred_map o_def F(5))
qed

lemma ands_map_cstr_sat:
  assumes c: "is_cmp c" "c \<in> set l"
  shows "Formula.sat \<sigma> V v i (Formula.Ands (map (cstr_map c) l)) = Formula.sat \<sigma> V v i (Formula.Ands l)"
proof (cases "Formula.sat \<sigma> V v i c")
  case False
  moreover have "c \<in> set (map (cstr_map c) l)"
    using c by (force simp: cstr_map_cmp)
  ultimately show ?thesis
    using c by auto
qed (auto simp: cstr_map_sat[OF c(1)])

lemma ands_map_cstr_progress:
  "is_cmp c \<Longrightarrow> pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow>
    progress \<sigma> P (Formula.Ands (map (cstr_map c) l)) j = progress \<sigma> P (Formula.Ands l) j"
  by (simp add: cstr_map_progress o_def)

lemma ands_map_cstr_wty:
  assumes "c \<in> set l" "S, E \<turnstile> Formula.Ands l"
  shows "S, E \<turnstile> Formula.Ands (map (cstr_map c) l)"
proof -
  have "\<forall>\<phi> \<in> set l. S, E \<turnstile> \<phi>"
    using wty_formula_AndsD[OF assms(2)] by simp
  then show ?thesis
    using assms(1) by (auto intro!: wty_formula.Ands cstr_map_wty)
qed

lemma ands_push_gen:
  assumes "\<forall>c \<in> set cs. is_cmp c \<and> c \<in> set l"
  shows "Formula.fvi b (Formula.Ands (fold (\<lambda>c. map (cstr_map c)) cs l)) = Formula.fvi b (Formula.Ands l) \<and>
    safe_formula (Formula.Ands (fold (\<lambda>c. map (cstr_map c)) cs l)) = safe_formula (Formula.Ands l) \<and>
    Safety.future_bounded (Formula.Ands (fold (\<lambda>c. map (cstr_map c)) cs l)) = Safety.future_bounded (Formula.Ands l)"
  using assms
proof (induction cs arbitrary: l)
  case (Cons c cs)
  have c: "is_cmp c" "c \<in> set l"
    using Cons.prems by auto
  have keep: "c' \<in> set (map (cstr_map c) l)" if "is_cmp c'" "c' \<in> set l" for c'
    using that by (force simp: cstr_map_cmp)
  have "\<forall>c' \<in> set cs. is_cmp c' \<and> c' \<in> set (map (cstr_map c) l)"
    using Cons.prems keep by auto
  note IH = Cons.IH[OF this]
  note M = ands_map_cstr[OF c]
  show ?case
    using IH M by simp
qed simp

lemma ands_push:
  "Formula.fvi b (Formula.Ands (ands_push l)) = Formula.fvi b (Formula.Ands l)"
  "safe_formula (Formula.Ands (ands_push l)) = safe_formula (Formula.Ands l)"
  "Safety.future_bounded (Formula.Ands (ands_push l)) = Safety.future_bounded (Formula.Ands l)"
  using ands_push_gen[of "filter is_cmp l" l b] unfolding ands_push_def by auto

lemma ands_push_sat: "Formula.sat \<sigma> V v i (Formula.Ands (ands_push l)) = Formula.sat \<sigma> V v i (Formula.Ands l)"
proof -
  have "Formula.sat \<sigma> V v i (Formula.Ands (fold (\<lambda>c. map (cstr_map c)) cs l)) = Formula.sat \<sigma> V v i (Formula.Ands l)"
    if "\<forall>c \<in> set cs. is_cmp c \<and> c \<in> set l" for cs
    using that
  proof (induction cs arbitrary: l)
    case (Cons c cs)
    have keep: "c' \<in> set (map (cstr_map c) l)" if "is_cmp c'" "c' \<in> set l" for c'
      using that by (force simp: cstr_map_cmp)
    have "\<forall>c' \<in> set cs. is_cmp c' \<and> c' \<in> set (map (cstr_map c) l)"
      using Cons.prems keep by auto
    then show ?case
      using Cons.IH ands_map_cstr_sat Cons.prems by simp
  qed simp
  then show ?thesis
    unfolding ands_push_def by simp
qed

lemma ands_push_progress:
  assumes pm: "pred_mapping (\<lambda>x. x \<le> j) P"
  shows "progress \<sigma> P (Formula.Ands (ands_push l)) j = progress \<sigma> P (Formula.Ands l) j"
proof -
  have "progress \<sigma> P (Formula.Ands (fold (\<lambda>c. map (cstr_map c)) cs l)) j = progress \<sigma> P (Formula.Ands l) j"
    if "\<forall>c \<in> set cs. is_cmp c" for cs
    using that
  proof (induction cs arbitrary: l)
    case (Cons c cs)
    have "progress \<sigma> P (Formula.Ands (fold (\<lambda>c. map (cstr_map c)) (c # cs) l)) j =
      progress \<sigma> P (Formula.Ands (fold (\<lambda>c. map (cstr_map c)) cs (map (cstr_map c) l))) j"
      by (simp only: fold.simps comp_apply)
    also have "\<dots> = progress \<sigma> P (Formula.Ands (map (cstr_map c) l)) j"
      by (rule Cons.IH) (use Cons.prems in simp)
    also have "\<dots> = progress \<sigma> P (Formula.Ands l) j"
      by (rule ands_map_cstr_progress) (use Cons.prems pm in simp_all)
    finally show ?case .
  qed simp
  then show ?thesis
    unfolding ands_push_def by simp
qed

lemma ands_push_gen_wty:
  assumes "\<forall>c \<in> set cs. is_cmp c \<and> c \<in> set l" "S, E \<turnstile> Formula.Ands l"
  shows "S, E \<turnstile> Formula.Ands (fold (\<lambda>c. map (cstr_map c)) cs l)"
  using assms
proof (induction cs arbitrary: l)
  case (Cons c cs)
  have keep: "c' \<in> set (map (cstr_map c) l)" if "is_cmp c'" "c' \<in> set l" for c'
    using that by (force simp: cstr_map_cmp)
  have "\<forall>c' \<in> set cs. is_cmp c' \<and> c' \<in> set (map (cstr_map c) l)"
    using Cons.prems keep by auto
  then show ?case
    using Cons.IH ands_map_cstr_wty Cons.prems by simp
qed simp

lemma ands_push_wty: "S, E \<turnstile> Formula.Ands l \<Longrightarrow> S, E \<turnstile> Formula.Ands (ands_push l)"
  unfolding ands_push_def by (rule ands_push_gen_wty) auto

lemma ands_push_wty_mem: "\<phi> \<in> set (ands_push l) \<Longrightarrow> \<forall>\<psi> \<in> set l. S, E \<turnstile> \<psi> \<Longrightarrow> S, E \<turnstile> \<phi>"
  using ands_push_wty[OF wty_formula.Ands, of l S E] wty_formula_AndsD by blast

lemma ands_push_map_wty:
  "\<forall>\<psi> \<in> set l. S, E \<turnstile> \<psi> \<and> S, E \<turnstile> f \<psi> \<Longrightarrow> \<phi> \<in> set (ands_push (map f l)) \<Longrightarrow> S, E \<turnstile> \<phi>"
  using ands_push_wty_mem[of \<phi> "map f l" S E] by auto

subsection \<open>Moving quantifiers inward\<close>

lemma fvi_push_ex[simp]: "Formula.fvi b (push_ex \<phi>) = Formula.fvi b \<phi>"
proof (induct \<phi> arbitrary: b)
  case (Ands l)
  have "Formula.fvi b (push_ex (Formula.Ands l)) = Formula.fvi b (Formula.Ands (map push_ex l))"
    unfolding push_ex.simps by (rule ands_push(1))
  then show ?case
    using Ands by auto
qed (auto simp: push_ex_And)

lemma nfv_push_ex[simp]: "Formula.nfv (push_ex \<phi>) = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)

lemma sat_push_ex[simp]: "Formula.sat \<sigma> V v i (push_ex \<phi>) = Formula.sat \<sigma> V v i \<phi>"
proof (induct \<phi> arbitrary: V v i)
  case (Ands l)
  have "Formula.sat \<sigma> V v i (push_ex (Formula.Ands l)) = Formula.sat \<sigma> V v i (Formula.Ands (map push_ex l))"
    unfolding push_ex.simps by (rule ands_push_sat)
  then show ?case
    using Ands by auto
qed (auto simp: push_ex_And split: nat.splits)

subsubsection \<open>Shapes and safety\<close>

text \<open>The safety conditions inspect comparisons, assignments and negations; the quantifier's step
  produces none of them, and the rest of the traversal keeps them.\<close>

lemma ex_into_shape: "(\<exists>\<psi>. ex_into t \<phi> = Formula.Exists t \<psi>) \<or>
  (\<exists>I \<psi>. ex_into t \<phi> = Formula.Since Formula.TT I \<psi>) \<or> (\<exists>I \<psi>. ex_into t \<phi> = Formula.Until Formula.TT I \<psi>)"
  by (cases "(t, \<phi>)" rule: ex_into.cases) simp_all

lemma ex_into_shapes[simp]:
  "\<not> is_constraint (ex_into t \<phi>)"
  "\<not> safe_assignment X (ex_into t \<phi>)"
  "ex_into t \<phi> \<noteq> Formula.Neg \<psi>"
  "remove_neg (ex_into t \<phi>) = ex_into t \<phi>"
  "\<not> Formula.is_Trigger (ex_into t \<phi>)"
  "\<not> Formula.is_Release (ex_into t \<phi>)"
  "ex_into t \<phi> \<noteq> Formula.Eq t1 t2"
  "ex_into t \<phi> \<noteq> Formula.Less t1 t2"
  "ex_into t \<phi> \<noteq> Formula.LessEq t1 t2"
  using ex_into_shape[of t \<phi>] by (elim disjE exE; simp add: safe_assignment_def)+

lemma push_ex_Neg_iff:
  "push_ex \<phi> = Formula.Neg \<psi> \<longleftrightarrow> (\<exists>\<phi>'. \<phi> = Formula.Neg \<phi>' \<and> \<psi> = push_ex \<phi>')"
  by (cases \<phi>) (auto simp: push_ex_And)

lemma push_ex_comparison:
  "push_ex \<phi> = Formula.Eq t1 t2 \<longleftrightarrow> \<phi> = Formula.Eq t1 t2"
  "push_ex \<phi> = Formula.Less t1 t2 \<longleftrightarrow> \<phi> = Formula.Less t1 t2"
  "push_ex \<phi> = Formula.LessEq t1 t2 \<longleftrightarrow> \<phi> = Formula.LessEq t1 t2"
  by (cases \<phi>; simp add: push_ex_And)+

lemma is_constraint_push_ex[simp]: "is_constraint (push_ex \<phi>) = is_constraint \<phi>"
proof (cases \<phi>)
  case (Neg \<psi>)
  then show ?thesis by (auto simp: is_constraint_Neg_iff push_ex_comparison)
qed (auto simp: push_ex_And)

lemma safe_assignment_push_ex[simp]: "safe_assignment X (push_ex \<phi>) = safe_assignment X \<phi>"
proof (cases \<phi>)
  case (Exists t \<psi>)
  then show ?thesis
    using ex_into_shapes(2)[of X t "push_ex \<psi>"] by (simp add: safe_assignment_def)
next
  case (And \<phi>1 \<psi>)
  then show ?thesis
    using and_cstr_shapes(2)[of X "push_ex \<phi>1" "push_ex \<psi>"] by (simp add: push_ex_And safe_assignment_def)
qed (simp_all add: push_ex_And safe_assignment_def)

lemma remove_neg_push_ex[simp]: "remove_neg (push_ex \<phi>) = push_ex (remove_neg \<phi>)"
  by (cases \<phi>) (auto simp: push_ex_And)

lemma is_Trigger_push_ex[simp]: "Formula.is_Trigger (push_ex \<phi>) = Formula.is_Trigger \<phi>"
  and is_Release_push_ex[simp]: "Formula.is_Release (push_ex \<phi>) = Formula.is_Release \<phi>"
  by (cases \<phi>; simp add: push_ex_And)+

lemma safe_And_not_TR:
  "\<not> Formula.is_Trigger \<psi> \<Longrightarrow> \<not> Formula.is_Release \<psi> \<Longrightarrow>
   safe_formula (Formula.And \<phi> \<psi>) = (safe_formula \<phi> \<and>
     (safe_assignment (Formula.fv \<phi>) \<psi> \<or> safe_formula \<psi> \<or> Formula.fv \<psi> \<subseteq> Formula.fv \<phi> \<and>
       (is_constraint \<psi> \<or> (case \<psi> of Formula.Neg \<psi>' \<Rightarrow> safe_formula \<psi>' | _ \<Rightarrow> False))))"
  by (cases \<psi>) simp_all

lemma case_Neg_push_ex:
  "(case push_ex \<phi> of Formula.Neg \<psi> \<Rightarrow> f \<psi> | _ \<Rightarrow> False)
   = (case \<phi> of Formula.Neg \<psi> \<Rightarrow> f (push_ex \<psi>) | _ \<Rightarrow> False)"
  by (simp add: case_Neg_iff push_ex_Neg_iff) blast

lemma safe_push_ex[simp]: "safe_formula (push_ex \<phi>) = safe_formula \<phi>"
proof (induct \<phi> rule: measure_induct_rule[where f = size])
  case (less \<phi>)
  show ?case
  proof (cases \<phi>)
    case (And \<phi>1 \<psi>)
    show ?thesis
    proof (cases "Formula.is_Trigger \<psi> \<or> Formula.is_Release \<psi>")
      case True
      then show ?thesis by (simp add: And push_ex_And)
    next
      case False
      then have nt: "\<not> Formula.is_Trigger \<psi>" "\<not> Formula.is_Release \<psi>" by simp_all
      have i1: "safe_formula (push_ex \<phi>1) = safe_formula \<phi>1"
        and i2: "safe_formula (push_ex \<psi>) = safe_formula \<psi>"
        by (rule less; simp add: And)+
      have i3: "(case \<psi> of Formula.Neg \<psi>' \<Rightarrow> safe_formula (push_ex \<psi>') | _ \<Rightarrow> False)
          = (case \<psi> of Formula.Neg \<psi>' \<Rightarrow> safe_formula \<psi>' | _ \<Rightarrow> False)"
        by (cases \<psi>) (simp_all add: And less)
      show ?thesis
        unfolding And push_ex_And
        by (simp del: safe_formula.simps(10) add: nt safe_And_not_TR case_Neg_push_ex i1 i2 i3)
    qed
  next
    case (Ands l)
    have s1: "size x < size \<phi>" if "x \<in> set l" for x
      using size_list_estimation'[of x l "size x" size] that by (simp add: Ands)
    have s2: "size (remove_neg x) < size \<phi>" if "x \<in> set l" for x
      using size_list_estimation'[of x l "size (remove_neg x)" size] that size_remove_neg[of x]
      by (simp add: Ands)
    have i: "\<And>x. x \<in> set l \<Longrightarrow> safe_formula (push_ex x) = safe_formula x"
      by (rule less, rule s1)
    have j: "\<And>x. x \<in> set l \<Longrightarrow> safe_formula (push_ex (remove_neg x)) = safe_formula (remove_neg x)"
      by (rule less, rule s2)
    have p: "partition safe_formula (map push_ex l)
        = (map push_ex (filter safe_formula l), map push_ex (filter (Not \<circ> safe_formula) l))"
      by (auto simp: filter_map o_def i cong: filter_cong)
    have a: "safe_formula (push_ex (Formula.Ands l)) = safe_formula (Formula.Ands (map push_ex l))"
      unfolding push_ex.simps by (rule ands_push(2))
    show ?thesis
      unfolding Ands a safe_formula.simps p
      by (auto simp: list.pred_map list_all_iff o_def j)
  next
    case (Since \<phi>1 I \<psi>)
    have "(case \<phi>1 of Formula.Neg \<psi>' \<Rightarrow> safe_formula (push_ex \<psi>') | _ \<Rightarrow> False)
        = (case \<phi>1 of Formula.Neg \<psi>' \<Rightarrow> safe_formula \<psi>' | _ \<Rightarrow> False)"
      by (cases \<phi>1) (simp_all add: Since less)
    then show ?thesis by (simp add: Since case_Neg_push_ex less)
  next
    case (Until \<phi>1 I \<psi>)
    have "(case \<phi>1 of Formula.Neg \<psi>' \<Rightarrow> safe_formula (push_ex \<psi>') | _ \<Rightarrow> False)
        = (case \<phi>1 of Formula.Neg \<psi>' \<Rightarrow> safe_formula \<psi>' | _ \<Rightarrow> False)"
      by (cases \<phi>1) (simp_all add: Until less)
    then show ?thesis by (simp add: Until case_Neg_push_ex less)
  qed (simp_all add: less)
qed

subsubsection \<open>Monitorability, progress and typing\<close>

lemma future_bounded_push_ex[simp]: "Safety.future_bounded (push_ex \<phi>) = Safety.future_bounded \<phi>"
proof (induct \<phi>)
  case (Ands l)
  have "Safety.future_bounded (push_ex (Formula.Ands l)) = Safety.future_bounded (Formula.Ands (map push_ex l))"
    unfolding push_ex.simps by (rule ands_push(3))
  then show ?case
    using Ands by (auto simp: list.pred_map o_def cong: list.pred_cong)
qed (auto simp: push_ex_And list.pred_map o_def cong: list.pred_cong)

lemma mmonitorable_push_ex[simp]: "mmonitorable (push_ex \<phi>) = mmonitorable \<phi>"
  by (simp add: mmonitorable_def)

lemma progress_ex_into[simp]: "progress \<sigma> P (ex_into t \<phi>) j = progress \<sigma> P \<phi> j"
  by (induct t \<phi> arbitrary: P rule: ex_into.induct) (simp_all add: Formula.TT_def)

lemma progress_push_ex: "pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow> progress \<sigma> P (push_ex \<phi>) j = progress \<sigma> P \<phi> j"
proof (induct \<phi> arbitrary: P)
  case (Let p \<phi> \<psi>)
  have "pred_mapping (\<lambda>x. x \<le> j) (P((p, Formula.nfv \<phi>) \<mapsto> progress \<sigma> P \<phi> j))"
    using Let.prems progress_le_gen[OF Let.prems] by simp
  then show ?case
    using Let by simp
next
  case (Ands l)
  have "progress \<sigma> P (push_ex (Formula.Ands l)) j = progress \<sigma> P (Formula.Ands (map push_ex l)) j"
    unfolding push_ex.simps by (rule ands_push_progress[OF Ands.prems])
  then show ?case
    using Ands by (auto simp: o_def cong: map_cong)
qed (auto simp: push_ex_And progress_and_cstr o_def cong: map_cong)

lemma progress_push_ex_empty[simp]: "progress \<sigma> Map.empty (push_ex \<phi>) j = progress \<sigma> Map.empty \<phi> j"
  by (simp add: progress_push_ex)

lemma pprogress_push_ex[simp]: "pprogress (push_ex \<phi>) = pprogress \<phi>"
  by (simp add: pprogress_def fun_eq_iff progress_push_ex)

lemma wty_ex_into: "S, case_nat t E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> ex_into t \<phi>"
proof (induct t \<phi> arbitrary: E rule: ex_into.induct)
  case (1 t \<phi> I \<psi>)
  then show ?case
    by (auto intro!: wty_formula.intros elim: wty_formula.cases)
next
  case (2 t \<phi> I \<psi>)
  then show ?case
    by (auto intro!: wty_formula.intros elim: wty_formula.cases)
qed (simp only: ex_into.simps, rule wty_formula.Exists, assumption)+

lemma wty_push_ex: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> push_ex \<phi>"
  by (induct rule: wty_formula.induct)
    (auto simp: push_ex_And fun_upd_def intro!: wty_formula.intros wty_ex_into wty_and_cstr elim: regex.pred_mono_strong
      intro: ands_push_map_wty)

subsection \<open>Prepared formula\<close>

lemma fvi_eprep[simp]: "Formula.fvi b (eprep rw \<phi>) = Formula.fvi b \<phi>"
  by (simp add: eprep_def)

lemma nfv_eprep[simp]: "Formula.nfv (eprep rw \<phi>) = Formula.nfv \<phi>"
  by (simp add: eprep_def)

lemma sat_eprep[simp]: "Formula.sat \<sigma> V v i (eprep rw \<phi>) = Formula.sat \<sigma> V v i \<phi>"
  by (simp add: eprep_def)

lemma pprogress_eprep[simp]: "pprogress (eprep rw \<phi>) = pprogress \<phi>"
  by (simp add: pprogress_def fun_eq_iff eprep_def)

lemma wty_eprep: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> eprep rw \<phi>"
  by (simp add: eprep_def wty_early_opt wty_float_opt wty_push_ex wty_frz_opt wty_sq_opt)

lemma mmonitorable_eprep: "mmonitorable \<phi> \<Longrightarrow> mmonitorable (eprep rw \<phi>)"
  by (simp add: eprep_def mmonitorable_early_opt mmonitorable_float_opt mmonitorable_frz_opt mmonitorable_sq_opt)

subsection \<open>Verdicts up to column order\<close>

text \<open>Formulas with the same free variables, satisfaction and progress have the same verdicts, up to
  the order of their columns.\<close>

context
  fixes \<phi> \<psi> :: "ty Formula.formula" and S :: sig and E :: tyenv
  assumes fb: "future_bounded_mfodl \<phi> S E" "future_bounded_mfodl \<psi> S E"
    and fv: "Formula.fv \<psi> = Formula.fv \<phi>" and nfv: "Formula.nfv \<psi> = Formula.nfv \<phi>"
    and sat: "\<And>\<sigma> v i. Formula.sat \<sigma> Map.empty v i \<psi> = Formula.sat \<sigma> Map.empty v i \<phi>"
    and pp: "pprogress \<psi> = pprogress \<phi>"
begin

interpretation p: future_bounded_mfodl \<phi> S E
  by (rule fb(1))

interpretation q: future_bounded_mfodl \<psi> S E
  by (rule fb(2))

lemma M_perm: "q.M \<pi> = (\<lambda>(i, v). (i, restrict (Formula.fv_list \<psi>) (Formula.fv_list \<phi>) v)) ` p.M \<pi>"
proof -
  let ?ds = "Formula.fv_list \<psi>"
  let ?cs = "Formula.fv_list \<phi>"
  have set_cs: "set ?ds = set ?cs" "set ?cs = set ?ds"
    by (simp_all add: fv)
  have restrict_back: "restrict ?ds ?cs (restrict ?cs ?ds v) = v"
    if "wf_tuple ?ds v" for v :: "event_data list"
    using that by (subst restrict_restrict) (simp_all add: fv restrict_idle)
  have val_ds: "val (Formula.nfv \<phi>) ?ds (restrict ?ds ?cs v) = val (Formula.nfv \<phi>) ?cs v"
    for v :: "event_data list"
    by (rule val_restrict_perm) (rule set_cs)
  have val_cs: "val (Formula.nfv \<phi>) ?cs (restrict ?cs ?ds v) = val (Formula.nfv \<phi>) ?ds v"
    for v :: "event_data list"
    by (rule val_restrict_perm) (rule set_cs)
  have to_\<phi>: "wf_tuple ?ds v \<and> (i, restrict ?cs ?ds v) \<in> p.M \<pi>" if "(i, v) \<in> q.M \<pi>" for i v
    using that unfolding q.M_def p.M_def
    by (simp add: sat nfv pp val_cs)
  have to_\<psi>: "(i, restrict ?ds ?cs v) \<in> q.M \<pi>" if "(i, v) \<in> p.M \<pi>" for i v
    using that unfolding q.M_def p.M_def
    by (simp add: sat nfv pp val_ds)
  show ?thesis
  proof (rule set_eqI, safe)
    fix i v
    assume "(i, v) \<in> q.M \<pi>"
    with to_\<phi>[OF this] show "(i, v) \<in> (\<lambda>(i, v). (i, restrict ?ds ?cs v)) ` p.M \<pi>"
      by (auto simp: restrict_back intro!: image_eqI[where x = "(i, restrict ?cs ?ds v)"])
  qed (rule to_\<psi>)
qed

lemma Mt_perm: "q.Mt \<pi> = (\<lambda>(i, t, v). (i, t, restrict (Formula.fv_list \<psi>) (Formula.fv_list \<phi>) v)) ` p.Mt \<pi>"
  unfolding q.Mt_def p.Mt_def M_perm image_image
  by (simp add: split_beta)

end

text \<open>The verdicts with their tuples over other columns of the free variables.\<close>

lemma (in future_bounded_mfodl) Mt_cols:
  assumes d: "distinct cs" and s: "set cs = Formula.fv \<phi>"
  shows "(\<lambda>(i, t, v). (i, t, restrict cs (Formula.fv_list \<phi>) v)) ` Mt \<pi> =
    {(i, pts \<pi> ! i, v) | i v. i < pprogress \<phi> \<pi> \<and> wf_tuple cs v \<and>
      (\<forall>\<sigma> \<in> traces. prefix_of \<pi> \<sigma> \<longrightarrow>
        Formula.sat \<sigma> Map.empty (val (Formula.nfv \<phi>) cs v) i \<phi>)}" (is "?L = ?R")
proof -
  let ?ks = "Formula.fv_list \<phi>"
  have sets: "set cs = set ?ks" "set ?ks = set cs"
    by (simp_all add: s)
  have inv: "restrict cs ?ks (restrict ?ks cs v) = v" if "wf_tuple cs v" for v :: "event_data list"
    using that by (subst restrict_restrict) (simp_all add: s restrict_idle[OF d])
  have "?L \<subseteq> ?R"
    by (auto simp: Mt_def M_def wf_tuple_def val_restrict_perm[OF sets(1)])
  moreover have "x \<in> ?L" if "x \<in> ?R" for x
  proof -
    from that obtain i v where x: "x = (i, pts \<pi> ! i, v)" and i: "i < pprogress \<phi> \<pi>"
      and wf: "wf_tuple cs v"
      and sat: "\<forall>\<sigma> \<in> traces. prefix_of \<pi> \<sigma> \<longrightarrow> Formula.sat \<sigma> Map.empty (val (Formula.nfv \<phi>) cs v) i \<phi>"
      by blast
    have "(i, pts \<pi> ! i, restrict ?ks cs v) \<in> Mt \<pi>"
      using i sat by (auto simp: Mt_def M_def wf_tuple_def val_restrict_perm[OF sets(2)])
    then show ?thesis
      unfolding x by (rule image_eqI[rotated]) (simp add: inv[OF wf])
  qed
  ultimately show ?thesis
    by blast
qed


subsection \<open>Monitor on the prepared formula\<close>

text \<open>The rewrites change the order of the free variables but not their set, so the ascending
  columns, at which the executable verdicts are read, stay the same.\<close>

lemma fv_list_eprep_ecols: "ecols (Formula.fv_list (eprep rw \<phi>)) = ecols (Formula.fv_list \<phi>)"
  by (rule ecols_cong) simp

context verimon_spec
begin

theorem emonitor_mverdicts_push:
  assumes zf: "efail_nodes (emstate_m (eof_state (Formula.nfv \<phi>) (Formula.fv_list (eprep rw \<phi>))
      (ecols (Formula.fv_list (eprep rw \<phi>))) (minit_safe (eprep rw \<phi>)))) = 0"
    and f: "pfinite \<pi>" and wty: "wty_prefix SIG \<pi>"
  shows "flatten_verdicts (emonitor (eof_state (Formula.nfv \<phi>) (Formula.fv_list (eprep rw \<phi>))
      (ecols (Formula.fv_list (eprep rw \<phi>))) (minit_safe (eprep rw \<phi>))) \<pi>) =
    (\<lambda>(i, t, v). (i, t, restrict (ecols (Formula.fv_list \<phi>)) (Formula.fv_list \<phi>) v)) ` Mt \<pi>"
proof -
  let ?\<chi> = "eprep rw \<phi>"
  interpret p: verimon_spec ?\<chi> SIG ENV
    by unfold_locales
      (simp_all add: wty_eprep[OF well_typed] mmonitorable_eprep[OF monitorable])
  let ?ks = "Formula.fv_list ?\<chi>" and ?ls = "Formula.fv_list \<phi>" and ?cs = "ecols (Formula.fv_list \<phi>)"
  have cs: "ecols ?ks = ?cs"
    by (rule fv_list_eprep_ecols)
  have v: "flatten_verdicts (emonitor (eof_state (Formula.nfv \<phi>) ?ks ?cs (minit_safe ?\<chi>)) \<pi>) =
      (\<lambda>(i, t, v). (i, t, restrict ?cs ?ks v)) ` p.Mt \<pi>"
    using p.emonitor_mverdicts_dof[OF _ f wty] zf by (simp add: cs)
  have Mt: "Mt \<pi> = (\<lambda>(i, t, v). (i, t, restrict ?ls ?ks v)) ` p.Mt \<pi>"
    by (rule Mt_perm[where S = SIG and E = ENV])
      (simp_all add: future_bounded_mfodl_axioms p.future_bounded_mfodl_axioms fun_eq_iff)
  have r: "restrict ?cs ?ls (restrict ?ls ?ks d) = restrict ?cs ?ks d" for d :: "event_data list"
    by (rule restrict_restrict) (simp add: eframeD(3)[OF eframe_fv_list])
  show ?thesis
    unfolding cs v Mt image_image by (simp add: split_beta r)
qed

end

lemma eminit_push_eq:
  "eminit_push rw \<phi>
   = eof_state (Formula.nfv \<phi>) (Formula.fv_list (eprep rw \<phi>))
       (ecols (Formula.fv_list (eprep rw \<phi>))) (minit_safe (eprep rw \<phi>))"
  by (simp add: eminit_push_def eminit_safe_def)

subsection \<open>VeriMon's preparation\<close>

text \<open>@{const prepare_verimon} type checks and, with rewriting on, possibly rewrites the input
  formula; @{const eminit_push} builds the executable state from it, with rewriting on after
  @{const inline_opt} and @{const share_opt}, then optionally after multi-way conversion, and with rewriting on after the
  rewrites of @{const eprep}.\<close>

lemma verimon_spec_share_opt: "verimon_spec \<phi> S E \<Longrightarrow> verimon_spec (share_opt (inline_opt \<phi>)) S E"
  by (auto simp: verimon_spec_def verimon_spec_axioms_def wty_mfodl_def wty_share_opt
    mmonitorable_share_opt wty_inline_opt mmonitorable_inline_opt)

text \<open>Facts about the formula with definitions inlined and releases shared only if rewriting is on.\<close>

lemma verimon_spec_share_if:
  "verimon_spec \<phi> S E \<Longrightarrow> verimon_spec (if rw then share_opt (inline_opt \<phi>) else \<phi>) S E"
  by (simp add: verimon_spec_share_opt)

lemma fvi_share_if: "Formula.fvi b (if rw then share_opt (inline_opt \<phi>) else \<phi>) = Formula.fvi b \<phi>"
  by simp

lemma nfv_share_if: "Formula.nfv (if rw then share_opt (inline_opt \<phi>) else \<phi>) = Formula.nfv \<phi>"
  by simp

context verimon_prepare
begin

definition "\<psi>_sh = (if rw then share_opt (inline_opt \<psi>) else \<psi>)"

definition "\<psi>_mw mw = (if mw then convert_multiway else id) \<psi>_sh"

lemma eminit_verimon_\<psi>_mw: "eminit_verimon ix mw rw sig \<phi> = Inr (eindex ix (eminit_push rw (\<psi>_mw mw)))"
  by (simp add: eminit_verimon_def prepare_\<psi> \<psi>_mw_def \<psi>_sh_def)

lemma verimon_spec_\<psi>_sh:
  "verimon_spec \<psi>_sh (map_sig (convert_tysym o check_subst) sig) (convert_tysym o check_subst o TAny)"
  unfolding \<psi>_sh_def by (rule verimon_spec_share_if[OF verimon_spec_\<psi>])

lemma verimon_spec_\<psi>_mw:
  "verimon_spec (\<psi>_mw mw) (map_sig (convert_tysym o check_subst) sig) (convert_tysym o check_subst o TAny)"
  by (cases mw) (simp_all add: \<psi>_mw_def verimon_spec_convert_multiway verimon_spec_\<psi>_sh)

lemma safe_\<psi>_sh: "safe_formula \<psi>_sh"
  using verimon_spec.monitorable[OF verimon_spec_\<psi>_sh]
  by (simp add: mmonitorable_def)

lemma fvi_\<psi>_sh: "Formula.fvi b \<psi>_sh = Formula.fvi b \<psi>"
  unfolding \<psi>_sh_def by (rule fvi_share_if)

lemma nfv_\<psi>_sh: "Formula.nfv \<psi>_sh = Formula.nfv \<psi>"
  unfolding \<psi>_sh_def by (rule nfv_share_if)

lemma fvi_\<psi>_mw: "Formula.fvi b (\<psi>_mw mw) = Formula.fvi b \<phi>"
  by (simp add: \<psi>_mw_def fv_convert_multiway fvi_\<psi>_sh fvi_\<psi>)

lemma nfv_\<psi>_mw: "Formula.nfv (\<psi>_mw mw) = Formula.nfv \<phi>"
  by (simp add: \<psi>_mw_def nfv_convert_multiway nfv_\<psi>_sh nfv_\<psi>)

lemma sat_\<psi>_mw: "Formula.sat \<sigma> V v i (\<psi>_mw mw) = Formula.sat \<sigma> V v i \<psi>"
  by (simp add: \<psi>_mw_def sat_convert_multiway[OF safe_\<psi>_sh]) (simp add: \<psi>_sh_def)

lemma pprogress_\<psi>_mw: "pprogress (\<psi>_mw mw) \<pi> = pprogress \<psi> \<pi>"
  by (simp add: \<psi>_mw_def pprogress_def progress_convert_multiway[OF safe_\<psi>_sh])
    (simp add: \<psi>_sh_def)

context
  fixes mw :: bool
begin

interpretation verimon_mw: verimon_spec "\<psi>_mw mw" "map_sig (convert_tysym o check_subst) sig"
  "convert_tysym o check_subst o TAny"
  using verimon_spec_\<psi>_mw by (auto simp: verimon_spec_def verimon_spec_axioms_def wty_mfodl_def)

interpretation monitor_\<phi>: future_bounded_mfodl "Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>"
  "map_sig (convert_tysym o check_subst) sig" "convert_tysym o check_subst o TAny"
  using future_bounded_\<phi> by (auto simp: future_bounded_mfodl_def future_bounded_mfodl_axioms_def wty_mfodl_def)

text \<open>The state of @{const eminit_verimon} simulates the kernel's initial state for the prepared
  formula, so it is good after the empty prefix.\<close>

theorem eminit_verimon_emgood:
  assumes init: "eminit_verimon ix mw rw sig \<phi> = Inr ust"
    and zf: "efail_nodes (emstate_m ust) = 0"
  shows "emgood (map_sig (convert_tysym o check_subst) sig) (convert_tysym o check_subst o TAny)
    (eprep rw (\<psi>_mw mw)) (Formula.nfv (eprep rw (\<psi>_mw mw))) (ecols (Formula.fv_list (eprep rw (\<psi>_mw mw)))) pnil ust"
proof -
  let ?\<psi> = "\<psi>_mw mw"
  let ?\<chi> = "eprep rw ?\<psi>"
  interpret p: verimon_spec ?\<chi> "map_sig (convert_tysym o check_subst) sig" "convert_tysym o check_subst o TAny"
    by unfold_locales
      (simp_all add: wty_eprep[OF verimon_mw.well_typed] mmonitorable_eprep[OF verimon_mw.monitorable])
  have ust: "ust = eindex ix (eminit_push rw ?\<psi>)"
    using init by (simp add: eminit_verimon_\<psi>_mw)
  have n: "Formula.nfv ?\<psi> = Formula.nfv ?\<chi>"
    by simp
  have R: "eminit_push rw ?\<psi> = eof_state (Formula.nfv ?\<chi>) (Formula.fv_list ?\<chi>)
      (ecols (Formula.fv_list ?\<chi>)) (minit_safe ?\<chi>)"
    unfolding n[symmetric] by (rule eminit_push_eq)
  have zf': "efail_nodes (emstate_m (eof_state (Formula.nfv ?\<chi>) (Formula.fv_list ?\<chi>)
      (ecols (Formula.fv_list ?\<chi>)) (minit_safe ?\<chi>))) = 0"
    using zf by (simp only: ust efail_nodes_eindex R)
  have e: "emsim_state (Formula.nfv ?\<chi>) (Formula.fv_list ?\<chi>) (ecols (Formula.fv_list ?\<chi>)) 0 (minit_safe ?\<chi>) ust"
    using p.emsim_state_dof[OF zf'] unfolding ust R by (simp add: emsim_state_def eindex_def)
  have w: "kwf_mstate (map_sig (convert_tysym o check_subst) sig) (convert_tysym o check_subst o TAny)
      ?\<chi> pnil UNIV (minit_safe ?\<chi>)"
    by (rule kmaux_wf_mstate_minit_safe[OF p.well_typed p.monitorable])
  show ?thesis
    unfolding emgood_def using e w by (auto simp: last_ts.rep_eq pnil.rep_eq)
qed

text \<open>Started from the state of @{const eminit_verimon}, the executable monitor outputs the verdicts
  the input formula prescribes, with the columns in ascending order, provided no node failed to
  compile.\<close>

theorem eminit_verimon_mverdicts:
  assumes init: "eminit_verimon ix mw rw sig \<phi> = Inr ust"
    and zf: "efail_nodes (emstate_m ust) = 0"
    and f: "pfinite \<pi>" and wty: "wty_prefix (map_sig (convert_tysym o check_subst) sig) \<pi>"
  shows "flatten_verdicts (emonitor ust \<pi>) =
    (\<lambda>(i, t, v). (i, t, restrict (ecols (Formula.fv_list \<phi>)) (Formula.fv_list \<phi>) v)) ` monitor_\<phi>.Mt \<pi>"
proof -
  let ?\<psi> = "\<psi>_mw mw"
  let ?\<chi> = "eprep rw ?\<psi>"
  let ?cs = "ecols (Formula.fv_list \<phi>)"
  have ust: "ust = eindex ix (eminit_push rw ?\<psi>)"
    using init by (simp add: eminit_verimon_\<psi>_mw)
  have R: "eminit_push rw ?\<psi> = eof_state (Formula.nfv ?\<psi>) (Formula.fv_list ?\<chi>)
      (ecols (Formula.fv_list ?\<chi>)) (minit_safe ?\<chi>)"
    by (rule eminit_push_eq)
  have zf': "efail_nodes (emstate_m (eof_state (Formula.nfv ?\<psi>) (Formula.fv_list ?\<chi>)
      (ecols (Formula.fv_list ?\<chi>)) (minit_safe ?\<chi>))) = 0"
    using zf by (simp only: ust efail_nodes_eindex R)
  have cs: "ecols (Formula.fv_list ?\<psi>) = ?cs"
    by (rule ecols_cong) (simp add: fvi_\<psi>_mw)
  have A: "flatten_verdicts (emonitor ust \<pi>) =
      (\<lambda>(i, t, v). (i, t, restrict ?cs (Formula.fv_list ?\<psi>) v)) ` verimon_mw.Mt \<pi>"
    using verimon_mw.emonitor_mverdicts_push[OF zf' f wty] by (simp only: ust emonitor_eindex R cs)
  have Mt: "monitor_\<phi>.Mt \<pi> = (\<lambda>(i, t, v). (i, t, restrict
      (Formula.fv_list (Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>))
      (Formula.fv_list ?\<psi>) v)) ` verimon_mw.Mt \<pi>"
    by (rule Mt_perm) (auto simp: fvi_\<psi>_mw nfv_\<psi>_mw sat_\<psi>_mw sat_\<psi> pprogress_\<psi>_mw pprogress_\<psi> fun_eq_iff
      intro: monitor_\<phi>.future_bounded_mfodl_axioms verimon_mw.future_bounded_mfodl_axioms)
  have r: "restrict ?cs (Formula.fv_list \<phi>) (restrict (Formula.fv_list \<phi>) (Formula.fv_list ?\<psi>) d) =
      restrict ?cs (Formula.fv_list ?\<psi>) d" for d :: "event_data list"
    by (rule restrict_restrict) (simp add: eframeD(3)[OF eframe_fv_list])
  show ?thesis
    unfolding A Mt image_image by (simp add: split_beta r)
qed

end

end

(*<*)
end
(*>*)
