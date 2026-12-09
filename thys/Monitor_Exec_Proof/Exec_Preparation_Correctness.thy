(*<*)
theory Exec_Preparation_Correctness
  imports "Monitor_Exec.Exec_Preparation" Exec_Compiler_Correctness Freeze_Hoisting_Correctness Release_Sharing_Correctness "Monitor_Algorithm_Proof.Correct_Preparation" "Monitor_Impl_Proof.Monitor_Instance_Valid"
begin
(*>*)

section \<open>Correctness of the preparation\<close>

subsection \<open>Moving comparisons inward\<close>

lemma is_cmp_cases:
  assumes "is_cmp c"
  obtains t1 t2 where "c = Formula.Less t1 t2" | t1 t2 where "c = Formula.LessEq t1 t2"
  using assms by (cases c) (simp_all add: is_cmp_def)

lemma cstr_into_cases:
  assumes "cstr_into c e = Some e'"
  obtains "e' = Formula.And e c" "safe_formula e" "Formula.fv c \<subseteq> Formula.fv e"
  | \<alpha> I \<beta> where "e = Formula.Since \<alpha> I \<beta>" "e' = Formula.Since \<alpha> I (Formula.And \<beta> c)"
      "safe_formula e" "Formula.fv c \<subseteq> Formula.fv \<beta>"
  | \<alpha> I \<beta> where "e = Formula.Until \<alpha> I \<beta>" "e' = Formula.Until \<alpha> I (Formula.And \<beta> c)"
      "safe_formula e" "Formula.fv c \<subseteq> Formula.fv \<beta>"
proof (cases "is_wagg e \<and> safe_formula e \<and> Formula.fv c \<subseteq> Formula.fv e")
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
  qed (use assms False in \<open>simp_all add: cstr_into_def is_wagg_def split: if_splits\<close>)
qed

lemma safe_And_cmp: "is_cmp c \<Longrightarrow> safe_formula (Formula.And X c) = (safe_formula X \<and> Formula.fv c \<subseteq> Formula.fv X)"
  by (erule is_cmp_cases) (simp_all add: safe_assignment_def)

lemma sat_cmp_time: "is_cmp c \<Longrightarrow> Formula.sat \<sigma> V v i c = Formula.sat \<sigma> V v k c"
  by (erule is_cmp_cases) simp_all

lemma cmp_is_constraint: "is_cmp c \<Longrightarrow> is_constraint c"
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
    "Safety.matches v e' ev = Safety.matches v (Formula.And e c) ev"
    "pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow> progress \<sigma> P e' j = progress \<sigma> P (Formula.And e c) j"
    "(\<exists>a b. e' = Formula.And a b) \<or> (\<exists>a I b. e' = Formula.Since a I b) \<or> (\<exists>a I b. e' = Formula.Until a I b)"
proof -
  have m: "\<not> Safety.matches v c ev" for v ev
    using c by (cases rule: is_cmp_cases) simp_all
  have pc: "progress \<sigma> P c j = j" for P
    using c by (cases rule: is_cmp_cases) simp_all
  from s show "safe_formula e" "Formula.fv c \<subseteq> Formula.fv e"
    by (cases rule: cstr_into_cases; auto)+
  from s show "Formula.fvi b e' = Formula.fvi b (Formula.And e c)"
    by (cases rule: cstr_into_cases) auto
  from s show "safe_formula e'"
    by (cases rule: cstr_into_cases) (use c in \<open>auto simp: safe_And_cmp cmp_is_constraint\<close>)
  from s show "Safety.future_bounded e' = Safety.future_bounded (Formula.And e c)"
    by (cases rule: cstr_into_cases) (use c in \<open>auto elim: is_cmp_cases\<close>)
  from s show "Safety.matches v e' ev = Safety.matches v (Formula.And e c) ev"
    by (cases rule: cstr_into_cases) (auto simp: m)
  show "progress \<sigma> P e' j = progress \<sigma> P (Formula.And e c) j" if pm: "pred_mapping (\<lambda>x. x \<le> j) P"
  proof -
    have pe: "progress \<sigma> P (Formula.And e c) j = progress \<sigma> P e j"
      by (rule progress_And_cmp[OF c pm])
    from s show ?thesis
      unfolding pe by (cases rule: cstr_into_cases)
        (auto simp: pc progress_le_gen[OF pm] min_absorb1 intro!: arg_cong[where f=Inf])
  qed
  from s show "(\<exists>a b. e' = Formula.And a b) \<or> (\<exists>a I b. e' = Formula.Since a I b) \<or> (\<exists>a I b. e' = Formula.Until a I b)"
    by (cases rule: cstr_into_cases) auto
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

lemma cstr_into_wty:
  assumes s: "cstr_into c e = Some e'" and w: "S, E \<turnstile> Formula.And e c"
  shows "S, E \<turnstile> e'"
  proof -
    have we: "S, E \<turnstile> e" and wc: "S, E \<turnstile> c"
      using wty_formula_AndD[OF w] by simp_all
    from s show ?thesis
      by (cases rule: cstr_into_cases)
        (use w we wc in \<open>auto intro!: wty_formula.intros elim: wty_formula.cases\<close>)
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
    using cstr_into_Some(8)[OF Into(2,1)] by auto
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

lemma matches_and_cstr[simp]: "Safety.matches v (and_cstr X c) e = Safety.matches v (Formula.And X c) e"
proof (cases rule: and_cstr_cases[of X c])
  case (Ands xs e ys e')
  then show ?thesis
    using cstr_into_Some(6)[OF Ands(3,2)] by auto
next
  case (Into X')
  then show ?thesis
    using cstr_into_Some(6)[OF Into(2,1)] by auto
qed simp

lemma progress_and_cstr:
  assumes pm: "pred_mapping (\<lambda>x. x \<le> j) P"
  shows "progress \<sigma> P (and_cstr X c) j = progress \<sigma> P (Formula.And X c) j"
proof (cases rule: and_cstr_cases[of X c])
  case (Ands xs e ys e')
  from Ands(2) have pc: "progress \<sigma> P c j = j" by (cases rule: is_cmp_cases) simp_all
  have pe: "progress \<sigma> P e' j = min (progress \<sigma> P e j) j"
    by (subst cstr_into_Some(7)[OF Ands(3,2) pm]) (simp add: pc)
  show ?thesis
    using Ands pc pe
    by (cases "set (map (\<lambda>\<phi>. progress \<sigma> P \<phi> j) xs) \<union> set (map (\<lambda>\<phi>. progress \<sigma> P \<phi> j) ys) = {}")
      (auto simp: min.assoc min.commute min.left_commute)
next
  case (Into X')
  then show ?thesis using cstr_into_Some(7)[OF Into(2,1) pm] by simp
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
    unfolding safe_And_cmp[OF Ands(2)] Ands(1) by blast
  show ?thesis
    by (simp only: Ands(4) l r)
next
  case (Into X')
  note e = cstr_into_Some[OF Into(2,1)]
  show ?thesis
    using e(1,2,4) by (simp add: Into(3) safe_And_cmp[OF Into(1)] cmp_is_constraint[OF Into(1)])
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

subsection \<open>Moving quantifiers inward\<close>

lemma fvi_push_ex[simp]: "Formula.fvi b (push_ex \<phi>) = Formula.fvi b \<phi>"
  by (induct \<phi> arbitrary: b) (auto simp: push_ex_And)

lemma nfv_push_ex[simp]: "Formula.nfv (push_ex \<phi>) = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)

lemma sat_push_ex[simp]: "Formula.sat \<sigma> V v i (push_ex \<phi>) = Formula.sat \<sigma> V v i \<phi>"
  by (induct \<phi> arbitrary: V v i) (auto simp: push_ex_And split: nat.splits)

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
    show ?thesis
      unfolding Ands push_ex.simps safe_formula.simps p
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
  by (induct \<phi>) (auto simp: push_ex_And list.pred_map o_def cong: list.pred_cong)

lemma mmonitorable_push_ex[simp]: "mmonitorable (push_ex \<phi>) = mmonitorable \<phi>"
  by (simp add: mmonitorable_def)

lemma matches_push_ex[simp]: "Safety.matches v (push_ex \<phi>) e = Safety.matches v \<phi> e"
  by (induct \<phi> arbitrary: v e) (auto simp: push_ex_And)

lemma progress_ex_into[simp]: "progress \<sigma> P (ex_into t \<phi>) j = progress \<sigma> P \<phi> j"
  by (induct t \<phi> arbitrary: P rule: ex_into.induct) (simp_all add: Formula.TT_def)

lemma progress_push_ex: "pred_mapping (\<lambda>x. x \<le> j) P \<Longrightarrow> progress \<sigma> P (push_ex \<phi>) j = progress \<sigma> P \<phi> j"
proof (induct \<phi> arbitrary: P)
  case (Let p \<phi> \<psi>)
  have "pred_mapping (\<lambda>x. x \<le> j) (P((p, Formula.nfv \<phi>) \<mapsto> progress \<sigma> P \<phi> j))"
    using Let.prems progress_le_gen[OF Let.prems] by simp
  then show ?case
    using Let by simp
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
    (auto simp: push_ex_And fun_upd_def intro!: wty_formula.intros wty_ex_into wty_and_cstr elim: regex.pred_mono_strong)

subsection \<open>Prepared formula\<close>

lemma fvi_eprep[simp]: "Formula.fvi b (eprep \<phi>) = Formula.fvi b \<phi>"
  by (simp add: eprep_def)

lemma nfv_eprep[simp]: "Formula.nfv (eprep \<phi>) = Formula.nfv \<phi>"
  by (simp add: eprep_def)

lemma sat_eprep[simp]: "Formula.sat \<sigma> V v i (eprep \<phi>) = Formula.sat \<sigma> V v i \<phi>"
  by (simp add: eprep_def)

lemma pprogress_eprep[simp]: "pprogress (eprep \<phi>) = pprogress \<phi>"
  by (simp add: pprogress_def fun_eq_iff eprep_def)

lemma wty_eprep: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> eprep \<phi>"
  by (simp add: eprep_def wty_share_opt wty_push_ex wty_frz_opt)

lemma mmonitorable_eprep: "mmonitorable \<phi> \<Longrightarrow> mmonitorable (eprep \<phi>)"
  by (simp add: eprep_def mmonitorable_share_opt mmonitorable_frz_opt)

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

lemma fv_list_eprep_ecols: "ecols (Formula.fv_list (eprep \<phi>)) = ecols (Formula.fv_list \<phi>)"
  by (rule ecols_cong) simp

context verimon_spec
begin

theorem emonitor_mverdicts_push:
  assumes zf: "efail_nodes (eabs (emstate_m (eof_state (Formula.nfv \<phi>) (Formula.fv_list (eprep \<phi>))
      (ecols (Formula.fv_list (eprep \<phi>))) (minit_safe (eprep \<phi>))))) = 0"
    and f: "pfinite \<pi>" and wty: "wty_prefix SIG \<pi>"
  shows "flatten_verdicts (emonitor (eof_state (Formula.nfv \<phi>) (Formula.fv_list (eprep \<phi>))
      (ecols (Formula.fv_list (eprep \<phi>))) (minit_safe (eprep \<phi>))) \<pi>) =
    (\<lambda>(i, t, v). (i, t, restrict (ecols (Formula.fv_list \<phi>)) (Formula.fv_list \<phi>) v)) ` Mt \<pi>"
proof -
  let ?\<chi> = "eprep \<phi>"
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
  "eminit_push \<phi>
   = eof_state (Formula.nfv \<phi>) (Formula.fv_list (eprep \<phi>))
       (ecols (Formula.fv_list (eprep \<phi>))) (minit_safe (eprep \<phi>))"
  by (simp add: eminit_push_def eminit_safe_def)

subsection \<open>VeriMon's preparation\<close>

text \<open>@{const prepare_verimon} type checks and possibly rewrites the input formula;
  @{const eminit_push} builds the executable state from it, optionally after multi-way conversion.\<close>

lemma verimon_spec_share_opt: "verimon_spec \<phi> S E \<Longrightarrow> verimon_spec (share_opt \<phi>) S E"
  by (auto simp: verimon_spec_def verimon_spec_axioms_def wty_mfodl_def wty_share_opt
    mmonitorable_share_opt)

context verimon_prepare
begin

definition "\<psi>_mw mw = (if mw then convert_multiway (share_opt \<psi>) else \<psi>)"

lemma eminit_verimon_\<psi>_mw: "eminit_verimon ix mw rw sig \<phi> = Inr (eindex ix (eminit_push (\<psi>_mw mw)))"
  by (simp add: eminit_verimon_def prepare_\<psi> \<psi>_mw_def)

lemma verimon_spec_\<psi>_mw:
  "verimon_spec (\<psi>_mw mw) (map_sig (convert_tysym o check_subst) sig) (convert_tysym o check_subst o TAny)"
  by (cases mw) (simp_all add: \<psi>_mw_def verimon_spec_\<psi> verimon_spec_convert_multiway
    verimon_spec_share_opt)

lemma safe_share_opt_\<psi>: "safe_formula (share_opt \<psi>)"
  using verimon_spec.monitorable[OF verimon_spec_share_opt[OF verimon_spec_\<psi>]]
  by (simp add: mmonitorable_def)

lemma fvi_\<psi>_mw: "Formula.fvi b (\<psi>_mw mw) = Formula.fvi b \<phi>"
  by (simp add: \<psi>_mw_def fv_convert_multiway fvi_\<psi>)

lemma nfv_\<psi>_mw: "Formula.nfv (\<psi>_mw mw) = Formula.nfv \<phi>"
  by (simp add: \<psi>_mw_def nfv_convert_multiway nfv_\<psi>)

lemma sat_\<psi>_mw: "Formula.sat \<sigma> V v i (\<psi>_mw mw) = Formula.sat \<sigma> V v i \<psi>"
  by (simp add: \<psi>_mw_def sat_convert_multiway[OF safe_share_opt_\<psi>])

lemma pprogress_\<psi>_mw: "pprogress (\<psi>_mw mw) \<pi> = pprogress \<psi> \<pi>"
  by (simp add: \<psi>_mw_def pprogress_def progress_convert_multiway[OF safe_share_opt_\<psi>])

context
  fixes mw :: bool
begin

interpretation verimon_mw: verimon_spec "\<psi>_mw mw" "map_sig (convert_tysym o check_subst) sig"
  "convert_tysym o check_subst o TAny"
  using verimon_spec_\<psi>_mw by (auto simp: verimon_spec_def verimon_spec_axioms_def wty_mfodl_def)

interpretation monitor_\<phi>: future_bounded_mfodl "Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>"
  "map_sig (convert_tysym o check_subst) sig" "convert_tysym o check_subst o TAny"
  using future_bounded_\<phi> by (auto simp: future_bounded_mfodl_def future_bounded_mfodl_axioms_def wty_mfodl_def)

text \<open>Started from the state of @{const eminit_verimon}, the executable monitor outputs the verdicts
  the input formula prescribes, with the columns in ascending order, provided no node failed to
  compile.\<close>

text \<open>The state of @{const eminit_verimon} simulates the kernel's initial state for the prepared
  formula, so it is good after the empty prefix.\<close>

theorem eminit_verimon_emgood:
  assumes init: "eminit_verimon ix mw rw sig \<phi> = Inr ust"
    and zf: "efail_nodes (eabs (emstate_m ust)) = 0"
  shows "emgood (map_sig (convert_tysym o check_subst) sig) (convert_tysym o check_subst o TAny)
    (eprep (\<psi>_mw mw)) (Formula.nfv (eprep (\<psi>_mw mw))) (ecols (Formula.fv_list (eprep (\<psi>_mw mw)))) pnil ust"
proof -
  let ?\<psi> = "\<psi>_mw mw"
  let ?\<chi> = "eprep ?\<psi>"
  interpret p: verimon_spec ?\<chi> "map_sig (convert_tysym o check_subst) sig" "convert_tysym o check_subst o TAny"
    by unfold_locales
      (simp_all add: wty_eprep[OF verimon_mw.well_typed] mmonitorable_eprep[OF verimon_mw.monitorable])
  have ust: "ust = eindex ix (eminit_push ?\<psi>)"
    using init by (simp add: eminit_verimon_\<psi>_mw)
  have n: "Formula.nfv ?\<psi> = Formula.nfv ?\<chi>"
    by simp
  have R: "eminit_push ?\<psi> = eof_state (Formula.nfv ?\<chi>) (Formula.fv_list ?\<chi>)
      (ecols (Formula.fv_list ?\<chi>)) (minit_safe ?\<chi>)"
    unfolding n[symmetric] by (rule eminit_push_eq)
  have zf': "efail_nodes (eabs (emstate_m (eof_state (Formula.nfv ?\<chi>) (Formula.fv_list ?\<chi>)
      (ecols (Formula.fv_list ?\<chi>)) (minit_safe ?\<chi>)))) = 0"
    using zf by (simp only: ust eabs_eindex R)
  have e: "emsim_state (Formula.nfv ?\<chi>) (Formula.fv_list ?\<chi>) (ecols (Formula.fv_list ?\<chi>)) 0 (minit_safe ?\<chi>) ust"
    using p.emsim_state_dof[OF zf'] unfolding ust R by (simp add: emsim_state_def eindex_def)
  have w: "kwf_mstate (map_sig (convert_tysym o check_subst) sig) (convert_tysym o check_subst o TAny)
      ?\<chi> pnil UNIV (minit_safe ?\<chi>)"
    by (rule kmaux_wf_mstate_minit_safe[OF p.well_typed p.monitorable])
  show ?thesis
    unfolding emgood_def using e w by (auto simp: last_ts.rep_eq pnil.rep_eq)
qed

theorem eminit_verimon_mverdicts:
  assumes init: "eminit_verimon ix mw rw sig \<phi> = Inr ust"
    and zf: "efail_nodes (eabs (emstate_m ust)) = 0"
    and f: "pfinite \<pi>" and wty: "wty_prefix (map_sig (convert_tysym o check_subst) sig) \<pi>"
  shows "flatten_verdicts (emonitor ust \<pi>) =
    (\<lambda>(i, t, v). (i, t, restrict (ecols (Formula.fv_list \<phi>)) (Formula.fv_list \<phi>) v)) ` monitor_\<phi>.Mt \<pi>"
proof -
  let ?\<psi> = "\<psi>_mw mw"
  let ?\<chi> = "eprep ?\<psi>"
  let ?cs = "ecols (Formula.fv_list \<phi>)"
  have ust: "ust = eindex ix (eminit_push ?\<psi>)"
    using init by (simp add: eminit_verimon_\<psi>_mw)
  have R: "eminit_push ?\<psi> = eof_state (Formula.nfv ?\<psi>) (Formula.fv_list ?\<chi>)
      (ecols (Formula.fv_list ?\<chi>)) (minit_safe ?\<chi>)"
    by (rule eminit_push_eq)
  have zf': "efail_nodes (eabs (emstate_m (eof_state (Formula.nfv ?\<psi>) (Formula.fv_list ?\<chi>)
      (ecols (Formula.fv_list ?\<chi>)) (minit_safe ?\<chi>)))) = 0"
    using zf by (simp only: ust eabs_eindex R)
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
