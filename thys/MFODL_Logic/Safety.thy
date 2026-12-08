(*<*)
theory Safety
  imports Release_Rewriting Recursive_Predicates
begin
(*>*)

section \<open>Safety of formulas\<close>

subsection \<open>Constraints and assignments\<close>

unbundle MFODL_notation

fun is_constraint :: "'t Formula.formula \<Rightarrow> bool" 
  where "is_constraint (t1 =\<^sub>F t2) = True"
  | "is_constraint (t1 <\<^sub>F t2) = True"
  | "is_constraint (t1 \<le>\<^sub>F t2) = True"
  | "is_constraint (\<not>\<^sub>F (t1 =\<^sub>F t2)) = True"
  | "is_constraint (\<not>\<^sub>F (t1 <\<^sub>F t2)) = True"
  | "is_constraint (\<not>\<^sub>F (t1 \<le>\<^sub>F t2)) = True"
  | "is_constraint _ = False"

lemma is_constraint_Neg_iff: "is_constraint (\<not>\<^sub>F \<alpha>) \<longleftrightarrow> 
  (\<exists>t1 t2. \<alpha> = t1 =\<^sub>F t2 \<or> \<alpha> = t1 <\<^sub>F t2 \<or> \<alpha> = t1 \<le>\<^sub>F t2)"
  by (cases \<alpha>, simp_all)

lemma is_constraint_iff: "is_constraint \<alpha> \<longleftrightarrow> (\<exists>t1 t2. \<alpha> = t1 =\<^sub>F t2 \<or> \<alpha> = t1 <\<^sub>F t2 
  \<or> \<alpha> = t1 \<le>\<^sub>F t2 \<or> \<alpha> = \<not>\<^sub>F (t1 =\<^sub>F t2) \<or> \<alpha> = \<not>\<^sub>F (t1 <\<^sub>F t2) \<or> \<alpha> = \<not>\<^sub>F (t1 \<le>\<^sub>F t2))"
  by (cases \<alpha>, simp_all add: is_constraint_Neg_iff)

lemma no_constr_release_safe_bounded [simp]: 
  "\<not> is_constraint (release_safe_bounded \<phi>'' I \<psi>')"
  unfolding is_constraint_iff release_safe_bounded_def 
  by simp

definition safe_assignment :: "nat set \<Rightarrow> 'a Formula.formula \<Rightarrow> bool" where
  "safe_assignment X \<alpha> = (case \<alpha> of
       \<^bold>v x =\<^sub>F \<^bold>v y \<Rightarrow> (x \<notin> X \<longleftrightarrow> y \<in> X)
     | \<^bold>v x =\<^sub>F t \<Rightarrow> (x \<notin> X \<and> fv_trm t \<subseteq> X)
     | t =\<^sub>F \<^bold>v x \<Rightarrow> (x \<notin> X \<and> fv_trm t \<subseteq> X)
     | _ \<Rightarrow> False)"

lemma safe_assignment_Eq_iff: "safe_assignment X (t1 =\<^sub>F t2) 
  \<longleftrightarrow> (\<exists>x y. t1 = \<^bold>v x \<and> t2 = \<^bold>v y \<and> (x \<notin> X \<longleftrightarrow> y \<in> X)) 
    \<or> (\<exists>x. t1 = \<^bold>v x \<and> (x \<notin> X \<and> FV\<^sub>t t2 \<subseteq> X)) 
    \<or> (\<exists>x. t2 = \<^bold>v x \<and> (x \<notin> X \<and> FV\<^sub>t t1 \<subseteq> X))"
  by (cases t1; cases t2, auto simp: safe_assignment_def)

lemma safe_assignment_iff: "safe_assignment X \<beta> 
  \<longleftrightarrow> (\<exists>x y. \<beta> = (\<^bold>v x =\<^sub>F \<^bold>v y) \<and> (x \<notin> X \<longleftrightarrow> y \<in> X)) 
    \<or> (\<exists>x t. \<beta> = (\<^bold>v x =\<^sub>F t) \<and> (x \<notin> X \<and> FV\<^sub>t t \<subseteq> X)) 
    \<or> (\<exists>x t. \<beta> = (t =\<^sub>F \<^bold>v x) \<and> (x \<notin> X \<and> FV\<^sub>t t \<subseteq> X))"
  by (cases \<beta>; simp add: safe_assignment_Eq_iff) 
    (simp_all add: safe_assignment_def)

lemma safe_assignment_Neg_iff[simp]: "safe_assignment X (\<not>\<^sub>F \<beta>) \<longleftrightarrow> False"
  unfolding safe_assignment_iff by auto

lemma no_safe_assign_release_safe_bounded [simp]: 
  "\<not> safe_assignment X (release_safe_bounded \<phi>'' I \<psi>')"
  unfolding safe_assignment_iff release_safe_bounded_def 
  by simp

lemma no_safe_assign_trigger: "\<not> safe_assignment (fv \<phi>) (formula.Trigger \<alpha> I \<beta>)"
  unfolding safe_assignment_def
  by auto


subsection \<open>Recursion safety\<close>

subsubsection \<open>Recursion safety values\<close>

text \<open>How a formula refers to a predicate: not at all, only at past time points, at no future time
point, or arbitrarily.\<close>

datatype rec_safety = Unused | PastRec | NonFutuRec | AnyRec

instantiation rec_safety :: "{finite, bounded_semilattice_sup_bot, monoid_mult, mult_zero}"
begin

fun less_eq_rec_safety where
  "Unused \<le> _ = True"
| "PastRec \<le> PastRec = True"
| "PastRec \<le> NonFutuRec = True"
| "PastRec \<le> AnyRec = True"
| "NonFutuRec \<le> NonFutuRec = True"
| "NonFutuRec \<le> AnyRec = True"
| "AnyRec \<le> AnyRec = True"
| "(_::rec_safety) \<le> _ = False"

definition "(x::rec_safety) < y \<longleftrightarrow> x \<le> y \<and> x \<noteq> y"

definition [code_unfold]: "\<bottom> = Unused"

fun sup_rec_safety where
  "AnyRec \<squnion> _ = AnyRec"
| "_ \<squnion> AnyRec = AnyRec"
| "NonFutuRec \<squnion> _ = NonFutuRec"
| "_ \<squnion> NonFutuRec = NonFutuRec"
| "PastRec \<squnion> _ = PastRec"
| "_ \<squnion> PastRec = PastRec"
| "Unused \<squnion> Unused = Unused"

definition [code_unfold]: "0 = Unused"
definition [code_unfold]: "1 = NonFutuRec"

fun times_rec_safety where
  "Unused * _ = Unused"
| "_ * Unused = Unused"
| "AnyRec * _ = AnyRec"
| "_ * AnyRec = AnyRec"
| "PastRec * _ = PastRec"
| "_ * PastRec = PastRec"
| "NonFutuRec * NonFutuRec = NonFutuRec"

instance proof
  fix x y z :: rec_safety
  have "x \<in> {Unused, PastRec, NonFutuRec, AnyRec}" for x
    by (cases x) simp_all
  then have UNIV_alt: "UNIV = \<dots>" by blast
  show "finite (UNIV :: rec_safety set)"
    unfolding UNIV_alt by blast
  show "(x < y) = (x \<le> y \<and> \<not> y \<le> x)"
    unfolding less_rec_safety_def
    by (cases x; cases y) simp_all
  show "x \<le> x"
    by (cases x) simp_all
  show "x \<le> y \<Longrightarrow> y \<le> z \<Longrightarrow> x \<le> z"
    by (cases x; cases y; cases z) simp_all
  show "x \<le> y \<Longrightarrow> y \<le> x \<Longrightarrow> x = y"
    by (cases x; cases y) simp_all
  show "x \<le> x \<squnion> y"
    by (cases x; cases y) simp_all
  show "y \<le> x \<squnion> y"
    by (cases x; cases y) simp_all
  show "y \<le> x \<Longrightarrow> z \<le> x \<Longrightarrow> y \<squnion> z \<le> x"
    by (cases x; cases y; cases z) simp_all
  show "\<bottom> \<le> x"
    unfolding bot_rec_safety_def
    by (cases x) simp_all
  show "(x * y) * z = x * (y * z)"
    by (cases x; cases y; cases z) simp_all
  show "1 * x = x"
    unfolding one_rec_safety_def
    by (cases x) simp_all
  show "x * 1 = x"
    unfolding one_rec_safety_def
    by (cases x) simp_all
  show "0 * x = 0"
    unfolding zero_rec_safety_def by simp
  show "x * 0 = 0"
    unfolding zero_rec_safety_def
    by (cases x) simp_all
qed

end

instantiation rec_safety :: Sup
begin

definition "\<Squnion> A = Finite_Set.fold (\<squnion>) Unused A"

instance ..

end

lemma mult_sup_distrib: "(x::rec_safety) * (a \<squnion> b) = x * a \<squnion> x * b"
  by (cases x; cases a; cases b; clarsimp)

lemma Sup_rec_safety_empty[simp]: "\<Squnion> {} = Unused"
  by (simp add: Sup_rec_safety_def)

lemma Sup_rec_safety_insert[simp]: "\<Squnion>(insert (x::rec_safety) A) = x \<squnion> \<Squnion>A"
  by (simp add: Sup_rec_safety_def comp_fun_idem_on.fold_insert_idem[OF comp_fun_idem_sup[unfolded comp_fun_idem_def']])

lemma Sup_rec_safety_union: "\<Squnion>((A::rec_safety set) \<union> B) = \<Squnion>A \<squnion> \<Squnion>B"
  unfolding Sup_rec_safety_def
  using finite[of A]
  by (induction A rule: finite_induct) (simp_all flip: bot_rec_safety_def
      add: comp_fun_idem_on.fold_insert_idem[OF comp_fun_idem_sup[unfolded comp_fun_idem_def']] sup_assoc)

lemma sup_Unused[simp]: "x \<squnion> Unused = x" "Unused \<squnion> x = x"
  by (simp_all flip: bot_rec_safety_def)

lemma sup_eq_Unused_iff: "(x::rec_safety) \<squnion> y = Unused \<longleftrightarrow> x = Unused \<and> y = Unused"
  by (cases x; cases y) simp_all

lemma sup_eq_NonFutuRec_iff: "x \<squnion> y = NonFutuRec \<longleftrightarrow>
    (x = NonFutuRec \<and> y \<le> NonFutuRec) \<or> (x \<le> NonFutuRec \<and> y = NonFutuRec)"
  by (cases x; cases y) simp_all

lemma Sup_rec_safety_le_iff: "\<Squnion> A \<le> (x::rec_safety) \<longleftrightarrow> (\<forall>y\<in>A. y \<le> x)"
  unfolding Sup_rec_safety_def using finite[of A]
  by (induction A rule: finite_induct)
    (simp_all add: comp_fun_idem_on.fold_insert_idem[OF comp_fun_idem_sup[unfolded comp_fun_idem_def']])

lemma le_Sup_rec_safety_iff: "(x::rec_safety) \<le> \<Squnion> A \<longleftrightarrow> (\<exists>y\<in>insert Unused A. x \<le> y)"
proof -
  have le_sup_rec_safety_iff: "x \<le> a \<squnion> b \<longleftrightarrow> x \<le> a \<or> x \<le> b" for a b :: rec_safety
    by (cases x; cases a; cases b) simp_all
  show ?thesis
    unfolding Sup_rec_safety_def using finite[of A]
    by (induction A rule: finite_induct)
      (simp_all add: comp_fun_idem_on.fold_insert_idem[OF comp_fun_idem_sup[unfolded comp_fun_idem_def']]
        le_sup_rec_safety_iff disj_left_commute)
qed

lemma Sup_eq_Unused_iff: "\<Squnion> A = Unused \<longleftrightarrow> A \<subseteq> {Unused}"
proof -
  have "\<Squnion> A = Unused \<longleftrightarrow> \<Squnion> A \<le> Unused"
    by (simp flip: bot_rec_safety_def add: bot_unique)
  also have "\<dots> \<longleftrightarrow> (\<forall>y\<in>A. y \<le> Unused)"
    unfolding Sup_rec_safety_le_iff ..
  finally show ?thesis
    by (auto simp flip: bot_rec_safety_def simp add: bot_unique)
qed

lemma mult_Unused[simp]: "x * Unused = Unused"
  by (simp flip: zero_rec_safety_def)

lemma mult_eq_Unused_iff: "(x::rec_safety) * y = Unused \<longleftrightarrow> x = Unused \<or> y = Unused"
  by (cases x; cases y) simp_all

lemma mult_le_NonFutuRec_iff:
  "x * y \<le> NonFutuRec \<longleftrightarrow> x = Unused \<or> y = Unused \<or> x \<le> NonFutuRec \<and> y \<le> NonFutuRec"
  by (cases x; cases y) simp_all

lemma mult_le_NonFutuRec_cases:
  assumes "x * y \<le> NonFutuRec"
  obtains (unused1) "x = Unused" | (unused2) "y = Unused"
  | (NonFutuRec) "x \<le> NonFutuRec" and "y \<le> NonFutuRec"
  using assms by (auto simp add: mult_le_NonFutuRec_iff)

lemma mult_eq_NonFutuRec_iff: "x * y = NonFutuRec \<longleftrightarrow> x = NonFutuRec \<and> y = NonFutuRec"
  by (cases x; cases y) simp_all

lemma NonFutuRec_times[simp]: "NonFutuRec * x = x"
  by (cases x) auto

definition frz_dep where
  "frz_dep x y = (if x = Unused then Unused else y)"

lemma frz_dep_eq_Unused_iff[simp]: "frz_dep x y = Unused \<longleftrightarrow> x = Unused \<or> y = Unused"
  by (cases x; cases y) (simp_all add: frz_dep_def)

lemma frz_dep_le_NonFutuRec_iff[simp]: "frz_dep x y \<le> NonFutuRec \<longleftrightarrow> x = Unused \<or> y \<le> NonFutuRec"
  by (cases x; cases y) (simp_all add: frz_dep_def)

subsubsection \<open>Recursion safety of formulas\<close>

context begin

fun safe_letpast :: "Formula.name \<times> nat \<Rightarrow> 't Formula.formula \<Rightarrow> rec_safety" 
  where "safe_letpast p (t1 =\<^sub>F t2) = Unused"
  | "safe_letpast p (t1 <\<^sub>F t2) = Unused"
  | "safe_letpast p (t1 \<le>\<^sub>F t2) = Unused"
  | "safe_letpast p (e \<dagger> ts) = (if p = (e, length ts) then NonFutuRec else Unused)"
  | "safe_letpast p (Formula.Let e \<phi> \<psi>) =
        (safe_letpast (e, Formula.nfv \<phi>) \<psi> * safe_letpast p \<phi>) \<squnion>
        (if p = (e, Formula.nfv \<phi>) then Unused else safe_letpast p \<psi>)"
  | "safe_letpast p (Formula.Frz e \<phi> \<psi>) =
        (frz_dep (safe_letpast (e, Formula.nfv \<phi>) \<psi>) (safe_letpast p \<phi>)) \<squnion>
        (if p = (e, Formula.nfv \<phi>) then Unused else safe_letpast p \<psi>)"
  | "safe_letpast p (Formula.LetPast e \<phi> \<psi>) =
        (if p = (e, Formula.nfv \<phi>) then Unused else
          (safe_letpast (e, Formula.nfv \<phi>) \<psi> * safe_letpast p \<phi>) \<squnion> safe_letpast p \<psi>)"
  | "safe_letpast p (\<not>\<^sub>F \<phi>) = safe_letpast p \<phi>"
  | "safe_letpast p (\<phi> \<or>\<^sub>F \<psi>) = (safe_letpast p \<phi> \<squnion> safe_letpast p \<psi>)"
  | "safe_letpast p (\<phi> \<and>\<^sub>F \<psi>) = (safe_letpast p \<phi> \<squnion> safe_letpast p \<psi>)"
  | "safe_letpast p (\<And>\<^sub>F l) = \<Squnion>(safe_letpast p ` set l)"
  | "safe_letpast p (\<exists>\<^sub>F:t. \<phi>) = safe_letpast p \<phi>"
  | "safe_letpast p (Formula.Agg y \<omega> tys f \<phi>) = safe_letpast p \<phi>"
  | "safe_letpast p (\<^bold>Y I \<phi>) = PastRec * safe_letpast p \<phi>"
  | "safe_letpast p (\<^bold>X I \<phi>) = AnyRec * safe_letpast p \<phi>"
  | "safe_letpast p (\<phi> \<^bold>S I \<psi>) = safe_letpast p \<phi> \<squnion>
        ((if memL I 0 then NonFutuRec else PastRec) * safe_letpast p \<psi>)"
  | "safe_letpast p (\<phi> \<^bold>U I \<psi>) = AnyRec * (safe_letpast p \<phi> \<squnion> safe_letpast p \<psi>)"
  | "safe_letpast p (\<phi> \<^bold>T I \<psi>) = safe_letpast p \<phi> \<squnion> safe_letpast p \<psi>"
  | "safe_letpast p (\<phi> \<^bold>R I \<psi>) = AnyRec * (safe_letpast p \<phi> \<squnion> safe_letpast p \<psi>)"
  | "safe_letpast p (Formula.MatchP I r) = \<Squnion>(safe_letpast p ` Regex.atms r)"
  | "safe_letpast p (Formula.MatchF I r) =  AnyRec * \<Squnion>(safe_letpast p ` Regex.atms r)"
  | "safe_letpast p (Formula.TP t) = Unused"
  | "safe_letpast p (Formula.TS t) = Unused"
  | "safe_letpast p (Formula.LetRec e \<phi> \<psi>) =
        (if p = (e, Formula.nfv \<phi>) then Unused else
          (safe_letpast (e, Formula.nfv \<phi>) \<psi> * safe_letpast p \<phi>) \<squnion> safe_letpast p \<psi>)"

lemma safe_letpast_simps2[simp]: 
  "safe_letpast p Formula.TT = Unused"
  "safe_letpast p (eventually I \<phi>) = AnyRec * safe_letpast p \<phi>"
  "safe_letpast p (once I \<phi>) = (if mem I 0 then NonFutuRec * safe_letpast p \<phi> else PastRec * safe_letpast p \<phi>)"
  by (simp_all add: Formula.TT_def eventually_def once_def bot_rec_safety_def[symmetric])

lemma safe_letpast_Unused: "safe_letpast p \<phi> = Unused \<Longrightarrow> \<not> contains_pred p \<phi>"
  by (induction \<phi> arbitrary: p) (auto simp add: sup_eq_Unused_iff Sup_eq_Unused_iff
      mult_eq_Unused_iff split: if_splits)

lemma V_subst_letpast_gen:
  "safe_letpast p \<phi> \<le> NonFutuRec \<Longrightarrow>
  (safe_letpast p \<phi> = NonFutuRec \<Longrightarrow> (\<And>v j. j \<le> i \<Longrightarrow> f v j = g v j)) \<Longrightarrow>
  (\<And>v j. j < i \<Longrightarrow> f v j = g v j) \<Longrightarrow>
  Formula.sat \<sigma> (V(p \<mapsto> f)) v i \<phi> = Formula.sat \<sigma> (V(p \<mapsto> g)) v i \<phi>"
proof (induction \<phi> arbitrary: p V v i f g)
  case (Pred e tms)
  then show ?case by (auto split: if_splits)
next
  case (Let e \<phi> \<psi>)
  let ?en = "(e, Formula.nfv \<phi>)"
  let ?s\<phi> = "\<lambda>V v i. Formula.sat \<sigma> V v i \<phi>"
  let ?s\<psi> = "\<lambda>V. Formula.sat \<sigma> V v i \<psi>"
  from Let.prems(1) have "safe_letpast ?en \<psi> * safe_letpast p \<phi> \<le> NonFutuRec" by simp
  then have "?s\<psi> (V(p \<mapsto> f, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> f)))) = ?s\<psi> (V(p \<mapsto> f, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> g))))"
  proof (cases rule: mult_le_NonFutuRec_cases)
    case unused1
    then show ?thesis by (simp add: safe_letpast_Unused)
  next
    case unused2
    then show ?thesis by (simp add: safe_letpast_Unused)
  next
    case NonFutuRec
    have "?s\<phi> (V(p \<mapsto> f)) v j = ?s\<phi> (V(p \<mapsto> g)) v j"
      if "safe_letpast ?en \<psi> = NonFutuRec" "j \<le> i" for v j
      using NonFutuRec(2)
    proof (rule Let.IH(1))
      assume "safe_letpast p \<phi> = NonFutuRec"
      with that(1) Let.prems(1) have "safe_letpast p (Formula.Let e \<phi> \<psi>) = NonFutuRec"
        by (simp add: sup.absorb_iff1 split: if_splits)
      then show "f v' j' = g v' j'" if "j' \<le> j" for v' j'
        using Let.prems(2) that \<open>j \<le> i\<close> by simp
    next
      show "f v' j' = g v' j'" if "j' < j" for v' j'
        using Let.prems(3) that \<open>j \<le> i\<close> by simp
    qed
    moreover have "?s\<phi> (V(p \<mapsto> f)) v j = ?s\<phi> (V(p \<mapsto> g)) v j" if "j < i" for v j
      using NonFutuRec(2)
    proof (rule Let.IH(1))
      show "f v' j' = g v' j'" if "j' \<le> j" for v' j'
        using Let.prems(3) that \<open>j < i\<close> by simp
      show "f v' j' = g v' j'" if "j' < j" for v' j'
        using Let.prems(3) that \<open>j < i\<close> by simp
    qed
    ultimately show ?thesis
      using NonFutuRec(1)
      by (intro Let.IH(2)) simp_all
  qed
  also have "\<dots> = ?s\<psi> (V(p \<mapsto> g, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> g))))"
  proof (cases "p = ?en")
    case True
    then show ?thesis by simp
  next
    case False
    from Let.prems(1) False have "safe_letpast p \<psi> \<le> NonFutuRec"
      by simp
    then have "?s\<psi> (V(?en \<mapsto> ?s\<phi> (V(p \<mapsto> g)), p \<mapsto> f)) = ?s\<psi> (V(?en \<mapsto> ?s\<phi> (V(p \<mapsto> g)), p \<mapsto> g))"
    proof (rule Let.IH(2))
      assume "safe_letpast p \<psi> = NonFutuRec"
      with Let.prems(1) False have "safe_letpast p (Formula.Let e \<phi> \<psi>) = NonFutuRec"
        by (simp add: sup.absorb2)
      then show "f v' j = g v' j" if "j \<le> i" for v' j
        using that by (rule Let.prems(2))
    qed (rule Let.prems(3))
    then show ?thesis
      using False by (simp add: fun_upd_twist[of p])
  qed
  finally show ?case by (simp del: fun_upd_apply)
next
  case (Frz e \<phi> \<psi>)
  let ?en = "(e, Formula.nfv \<phi>)"
  let ?s\<phi> = "\<lambda>V v j. Formula.sat \<sigma> V v i \<phi>"
  let ?s\<psi> = "\<lambda>V. Formula.sat \<sigma> V v i \<psi>"
  have eq1: "?s\<psi> (V(p \<mapsto> f, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> f)))) = ?s\<psi> (V(p \<mapsto> f, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> g))))"
  proof (cases "safe_letpast ?en \<psi> = Unused")
    case True
    then show ?thesis
      by (simp add: safe_letpast_Unused)
  next
    case False
    from Frz.prems(1) False have "safe_letpast p \<phi> \<le> NonFutuRec"
      by simp
    have eq_\<phi>: "?s\<phi> (V(p \<mapsto> f)) = ?s\<phi> (V(p \<mapsto> g))"
    proof (rule ext)
      fix v'
      show "?s\<phi> (V(p \<mapsto> f)) v' = ?s\<phi> (V(p \<mapsto> g)) v'"
      proof (rule ext)
        fix j
        show "?s\<phi> (V(p \<mapsto> f)) v' j = ?s\<phi> (V(p \<mapsto> g)) v' j"
          using `safe_letpast p \<phi> \<le> NonFutuRec` Frz.prems(1,2,3) False
          by (intro Frz.IH(1)) (simp_all add: frz_dep_def sup_eq_NonFutuRec_iff)
      qed
    qed
    then show ?thesis
      by (simp add: eq_\<phi>)
  qed
  have eq2: "?s\<psi> (V(p \<mapsto> f, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> g)))) = ?s\<psi> (V(p \<mapsto> g, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> g))))"
  proof (cases "p = ?en")
    case True
    then show ?thesis by simp
  next
    case False
    from Frz.prems(1) False have "safe_letpast p \<psi> \<le> NonFutuRec"
      by simp
    moreover have "safe_letpast p \<psi> = NonFutuRec \<Longrightarrow> (\<And>v j. j \<le> i \<Longrightarrow> f v j = g v j)"
    proof -
      assume p\<psi>: "safe_letpast p \<psi> = NonFutuRec"
      have "NonFutuRec \<le> safe_letpast p (Formula.Frz e \<phi> \<psi>)"
        using False p\<psi> by simp
      moreover have "safe_letpast p (Formula.Frz e \<phi> \<psi>) \<le> NonFutuRec"
        using Frz.prems(1) .
      ultimately have "safe_letpast p (Formula.Frz e \<phi> \<psi>) = NonFutuRec"
        by order
      with Frz.prems(2) show "\<And>v j. j \<le> i \<Longrightarrow> f v j = g v j" .
    qed
    moreover have "\<And>v j. j < i \<Longrightarrow> f v j = g v j"
      by (rule Frz.prems(3))
    ultimately have "?s\<psi> (V(?en \<mapsto> ?s\<phi> (V(p \<mapsto> g)), p \<mapsto> f)) = ?s\<psi> (V(?en \<mapsto> ?s\<phi> (V(p \<mapsto> g)), p \<mapsto> g))"
      by (intro Frz.IH(2)) blast+
    then show ?thesis
      using False by (simp add: fun_upd_twist[of p])
  qed
  show "Formula.sat \<sigma> (V(p \<mapsto> f)) v i (Formula.Frz e \<phi> \<psi>) = Formula.sat \<sigma> (V(p \<mapsto> g)) v i (Formula.Frz e \<phi> \<psi>)"
    using eq1 eq2 by (simp del: fun_upd_apply)
next
  case (LetPast e \<phi> \<psi>)
  let ?en = "(e, Formula.nfv \<phi>)"
  let ?s\<phi>1 = "\<lambda>V v i. Formula.sat \<sigma> V v i \<phi>"
  let ?s\<phi> = "\<lambda>V. letpast_sat (\<lambda>X. ?s\<phi>1 (V(?en \<mapsto> X)))"
  let ?s\<psi> = "\<lambda>V. Formula.sat \<sigma> V v i \<psi>"
  show ?case
  proof (cases "p = ?en")
    case True
    then show ?thesis by (simp add: Let_def del: fun_upd_apply)
  next
    case False
    with LetPast.prems(1) have "safe_letpast ?en \<psi> * safe_letpast p \<phi> \<le> NonFutuRec"
      by simp
    then have "?s\<psi> (V(p \<mapsto> f, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> f)))) = ?s\<psi> (V(p \<mapsto> f, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> g))))"
    proof (cases rule: mult_le_NonFutuRec_cases)
      case unused1
      then show ?thesis by (simp add: safe_letpast_Unused)
    next
      case unused2
      with False show ?thesis by (simp add: safe_letpast_Unused fun_upd_twist[of p])
    next
      case NonFutuRec
      have \<phi>_le: "?s\<phi>1 (W(p \<mapsto> f)) v j = ?s\<phi>1 (W(p \<mapsto> g)) v j"
        if "safe_letpast ?en \<psi> = NonFutuRec" "j \<le> i" for W v j
        using NonFutuRec(2)
      proof (rule LetPast.IH(1))
        assume "safe_letpast p \<phi> = NonFutuRec"
        with that(1) LetPast.prems(1) False
        have "safe_letpast p (Formula.LetPast e \<phi> \<psi>) = NonFutuRec"
          by (simp add: sup.absorb1)
        then show "f v' j' = g v' j'" if "j' \<le> j" for v' j'
          using LetPast.prems(2) that \<open>j \<le> i\<close> by simp
      next
        show "f v' j' = g v' j'" if "j' < j" for v' j'
          using LetPast.prems(3) that \<open>j \<le> i\<close> by simp
      qed
      have \<phi>_less: "?s\<phi>1 (W(p \<mapsto> f)) v j = ?s\<phi>1 (W(p \<mapsto> g)) v j" if "j < i" for W v j
        using NonFutuRec(2)
      proof (rule LetPast.IH(1))
        show "f v' j' = g v' j'" if "j' \<le> j" for v' j'
          using LetPast.prems(3) that \<open>j < i\<close> by simp
        show "f v' j' = g v' j'" if "j' < j" for v' j'
          using LetPast.prems(3) that \<open>j < i\<close> by simp
      qed
      have twist: "V(p \<mapsto> h, ?en \<mapsto> X) = (V(?en \<mapsto> X))(p \<mapsto> h)" for h X
        using False by (rule fun_upd_twist)
      show ?thesis
        using NonFutuRec(1)
      proof (rule LetPast.IH(2))
        assume en\<psi>: "safe_letpast ?en \<psi> = NonFutuRec"
        show "?s\<phi> (V(p \<mapsto> f)) v' j = ?s\<phi> (V(p \<mapsto> g)) v' j" if "j \<le> i" for v' j
          unfolding twist
        proof (rule V_subst_letpast_sat)
          show "?s\<phi>1 ((V(?en \<mapsto> X))(p \<mapsto> f)) v'' j' = ?s\<phi>1 ((V(?en \<mapsto> X))(p \<mapsto> g)) v'' j'"
            if "j' \<le> j" for X v'' j'
            using en\<psi> that \<open>j \<le> i\<close> by (intro \<phi>_le) simp_all
        qed
      next
        show "?s\<phi> (V(p \<mapsto> f)) v' j = ?s\<phi> (V(p \<mapsto> g)) v' j" if "j < i" for v' j
          unfolding twist
        proof (rule V_subst_letpast_sat)
          show "?s\<phi>1 ((V(?en \<mapsto> X))(p \<mapsto> f)) v'' j' = ?s\<phi>1 ((V(?en \<mapsto> X))(p \<mapsto> g)) v'' j'"
            if "j' \<le> j" for X v'' j'
            using that \<open>j < i\<close> by (intro \<phi>_less) simp
        qed
      qed
    qed
    moreover have "?s\<psi> (V(?en \<mapsto> ?s\<phi> (V(p \<mapsto> g)), p \<mapsto> f)) = ?s\<psi> (V(?en \<mapsto> ?s\<phi> (V(p \<mapsto> g)), p \<mapsto> g))"
    proof (rule LetPast.IH(2))
      show "safe_letpast p \<psi> \<le> NonFutuRec"
        using LetPast.prems(1) False by simp
    next
      assume "safe_letpast p \<psi> = NonFutuRec"
      with LetPast.prems(1) False have "safe_letpast p (Formula.LetPast e \<phi> \<psi>) = NonFutuRec"
        by (simp add: sup.absorb2)
      then show "f v' j = g v' j" if "j \<le> i" for v' j
        using that by (rule LetPast.prems(2))
    qed (rule LetPast.prems(3))
    ultimately show ?thesis
      by (simp add: Let_def fun_upd_twist[of p, OF False] del: fun_upd_apply)
  qed
next
  case (LetRec e \<phi> \<psi>)
  let ?en = "(e, Formula.nfv \<phi>)"
  let ?s\<phi>1 = "\<lambda>V v i. Formula.sat \<sigma> V v i \<phi>"
  let ?s\<phi> = "\<lambda>V. letrec_sat (Formula.nfv \<phi>) (\<lambda>X. ?s\<phi>1 (V(?en \<mapsto> X)))"
  let ?s\<psi> = "\<lambda>V. Formula.sat \<sigma> V v i \<psi>"
  show ?case
  proof (cases "p = ?en")
    case True
    then show ?thesis by (simp add: Let_def del: fun_upd_apply)
  next
    case False
    with LetRec.prems(1) have "safe_letpast ?en \<psi> * safe_letpast p \<phi> \<le> NonFutuRec"
      by simp
    then have "?s\<psi> (V(p \<mapsto> f, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> f)))) = ?s\<psi> (V(p \<mapsto> f, ?en \<mapsto> ?s\<phi> (V(p \<mapsto> g))))"
    proof (cases rule: mult_le_NonFutuRec_cases)
      case unused1
      then show ?thesis by (simp add: safe_letpast_Unused)
    next
      case unused2
      with False show ?thesis by (simp add: safe_letpast_Unused fun_upd_twist[of p])
    next
      case NonFutuRec
      have \<phi>_le: "?s\<phi>1 (W(p \<mapsto> f)) v j = ?s\<phi>1 (W(p \<mapsto> g)) v j"
        if "safe_letpast ?en \<psi> = NonFutuRec" "j \<le> i" for W v j
        using NonFutuRec(2)
      proof (rule LetRec.IH(1))
        assume "safe_letpast p \<phi> = NonFutuRec"
        with that(1) LetRec.prems(1) False
        have "safe_letpast p (Formula.LetRec e \<phi> \<psi>) = NonFutuRec"
          by (simp add: sup.absorb1)
        then show "f v' j' = g v' j'" if "j' \<le> j" for v' j'
          using LetRec.prems(2) that \<open>j \<le> i\<close> by simp
      next
        show "f v' j' = g v' j'" if "j' < j" for v' j'
          using LetRec.prems(3) that \<open>j \<le> i\<close> by simp
      qed
      have \<phi>_less: "?s\<phi>1 (W(p \<mapsto> f)) v j = ?s\<phi>1 (W(p \<mapsto> g)) v j" if "j < i" for W v j
        using NonFutuRec(2)
      proof (rule LetRec.IH(1))
        show "f v' j' = g v' j'" if "j' \<le> j" for v' j'
          using LetRec.prems(3) that \<open>j < i\<close> by simp
        show "f v' j' = g v' j'" if "j' < j" for v' j'
          using LetRec.prems(3) that \<open>j < i\<close> by simp
      qed
      have twist: "V(p \<mapsto> h, ?en \<mapsto> X) = (V(?en \<mapsto> X))(p \<mapsto> h)" for h X
        using False by (rule fun_upd_twist)
      show ?thesis
        using NonFutuRec(1)
      proof (rule LetRec.IH(2))
        assume en\<psi>: "safe_letpast ?en \<psi> = NonFutuRec"
        show "?s\<phi> (V(p \<mapsto> f)) v' j = ?s\<phi> (V(p \<mapsto> g)) v' j" if "j \<le> i" for v' j
          unfolding twist
        proof (rule V_subst_letrec_sat)
          show "?s\<phi>1 ((V(?en \<mapsto> X))(p \<mapsto> f)) v'' j' = ?s\<phi>1 ((V(?en \<mapsto> X))(p \<mapsto> g)) v'' j'"
            if "j' \<le> j" for X v'' j'
            using en\<psi> that \<open>j \<le> i\<close> by (intro \<phi>_le) simp_all
        qed
      next
        show "?s\<phi> (V(p \<mapsto> f)) v' j = ?s\<phi> (V(p \<mapsto> g)) v' j" if "j < i" for v' j
          unfolding twist
        proof (rule V_subst_letrec_sat)
          show "?s\<phi>1 ((V(?en \<mapsto> X))(p \<mapsto> f)) v'' j' = ?s\<phi>1 ((V(?en \<mapsto> X))(p \<mapsto> g)) v'' j'"
            if "j' \<le> j" for X v'' j'
            using that \<open>j < i\<close> by (intro \<phi>_less) simp
        qed
      qed
    qed
    moreover have "?s\<psi> (V(?en \<mapsto> ?s\<phi> (V(p \<mapsto> g)), p \<mapsto> f)) = ?s\<psi> (V(?en \<mapsto> ?s\<phi> (V(p \<mapsto> g)), p \<mapsto> g))"
    proof (rule LetRec.IH(2))
      show "safe_letpast p \<psi> \<le> NonFutuRec"
        using LetRec.prems(1) False by simp
    next
      assume "safe_letpast p \<psi> = NonFutuRec"
      with LetRec.prems(1) False have "safe_letpast p (Formula.LetRec e \<phi> \<psi>) = NonFutuRec"
        by (simp add: sup.absorb2)
      then show "f v' j = g v' j" if "j \<le> i" for v' j
        using that by (rule LetRec.prems(2))
    qed (rule LetRec.prems(3))
    ultimately show ?thesis
      by (simp add: Let_def fun_upd_twist[of p, OF False] del: fun_upd_apply)
  qed
next
  case (Neg \<phi>)
  show ?case
    using Neg.IH[of p i f g V v] Neg.prems
    by simp
next
  case (Or \<phi> \<psi>)
  show ?case
    using Or.IH[of p i f g V v] Or.prems
    by (simp add: sup.absorb1 sup.absorb2 del: fun_upd_apply)
next
  case (And \<phi> \<psi>)
  show ?case
    using And.IH[of p i f g V v] And.prems
    by (simp add: sup.absorb1 sup.absorb2 del: fun_upd_apply)
next
  case (Ands l)
  show ?case
    using Ands.IH[of _ p i f g V v] Ands.prems
    by (fastforce simp add: Sup_rec_safety_le_iff le_Sup_rec_safety_iff eq_iff[of _ NonFutuRec]
        simp del: fun_upd_apply)
next
  case (Exists \<phi>)
  show ?case
    using Exists.IH[of p i f g V] Exists.prems
    by simp
next
  case (Agg y \<omega> b h \<phi>)
  show ?case
    using Agg.IH[of p i f g V] Agg.prems
    by simp
next
  case (Prev I \<phi>)
  show ?case
    using Prev.IH[of p "i-1" f g V] Prev.prems
    by (auto simp add: mult_le_NonFutuRec_iff split: nat.split)
next
  case (Next I \<phi>)
  show ?case
    using Next.IH[of p "i+1" f g V] Next.prems
    by (simp add: mult_le_NonFutuRec_iff safe_letpast_Unused del: fun_upd_apply)
next
  case (Since \<phi> I \<psi>)
  have "k \<le> i \<Longrightarrow> Formula.sat \<sigma> (V(p \<mapsto> f)) v k \<phi> = Formula.sat \<sigma> (V(p \<mapsto> g)) v k \<phi>" for k
    using Since.prems
    by (intro Since.IH(1)) (auto simp add: sup_eq_NonFutuRec_iff)
  moreover have "j \<le> i \<Longrightarrow> memL I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<Longrightarrow>
      Formula.sat \<sigma> (V(p \<mapsto> f)) v j \<psi> = Formula.sat \<sigma> (V(p \<mapsto> g)) v j \<psi>" for j
    using Since.prems
    by (intro Since.IH(2)) (auto simp add: sup_eq_NonFutuRec_iff mult_le_NonFutuRec_iff split: if_splits,
        (metis diff_self_eq_0 le_neq_implies_less order.strict_trans1)+)
  ultimately show ?case
    by (auto intro!: ex_cong ball_cong simp del: fun_upd_apply)
next
  case (Until \<phi> I \<psi>)
  show ?case
    using Until.IH[of p _ f g V] Until.prems
    by (simp add: mult_le_NonFutuRec_iff safe_letpast_Unused sup_eq_Unused_iff del: fun_upd_apply)
next
  case (Trigger \<phi> I \<psi>)
  have "k \<le> i \<Longrightarrow> Formula.sat \<sigma> (V(p \<mapsto> f)) v k \<phi> = Formula.sat \<sigma> (V(p \<mapsto> g)) v k \<phi>" for k
    using Trigger.prems
    by (intro Trigger.IH(1)) (auto simp add: sup_eq_NonFutuRec_iff)
  moreover have "j \<le> i \<Longrightarrow> memL I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<Longrightarrow>
      Formula.sat \<sigma> (V(p \<mapsto> f)) v j \<psi> = Formula.sat \<sigma> (V(p \<mapsto> g)) v j \<psi>" for j
    using Trigger.prems
    by (intro Trigger.IH(2)) 
      (auto simp add: sup_eq_NonFutuRec_iff mult_le_NonFutuRec_iff split: if_splits)
  ultimately show ?case
    by (auto intro!: ex_cong ball_cong simp del: fun_upd_apply)
next
  case (Release \<phi> I \<psi>)
  show ?case
    using Release.IH[of p _ f g V] Release.prems
    by (simp add: mult_le_NonFutuRec_iff safe_letpast_Unused sup_eq_Unused_iff del: fun_upd_apply)
next
  case (MatchF I r)
  have atms: "\<not> contains_pred p \<phi>" if "\<phi> \<in> Regex.atms r" for \<phi>
    using MatchF.prems(1) that
    by (intro safe_letpast_Unused) (auto simp add: mult_le_NonFutuRec_iff Sup_eq_Unused_iff)
  have "Regex.match (Formula.sat \<sigma> (V(p \<mapsto> f)) v) r i j = Regex.match (Formula.sat \<sigma> (V(p \<mapsto> g)) v) r i j" for j
    by (intro match_cong_strong) (simp add: atms del: fun_upd_apply)
  then show ?case
    by (simp del: fun_upd_apply)
next
  case (MatchP I r)
  have atms: "Formula.sat \<sigma> (V(p \<mapsto> f)) v k \<phi> = Formula.sat \<sigma> (V(p \<mapsto> g)) v k \<phi>"
    if "\<phi> \<in> Regex.atms r" "k \<le> i" for \<phi> k
  proof (rule MatchP.IH[OF that(1)])
    show "safe_letpast p \<phi> \<le> NonFutuRec"
      using MatchP.prems(1) that(1) by (simp add: Sup_rec_safety_le_iff)
  next
    assume "safe_letpast p \<phi> = NonFutuRec"
    with that(1) have "NonFutuRec \<le> safe_letpast p (Formula.MatchP I r)"
      by (auto simp add: le_Sup_rec_safety_iff intro!: bexI[where x = \<phi>])
    with MatchP.prems(1) have "safe_letpast p (Formula.MatchP I r) = NonFutuRec"
      by (rule order.antisym)
    then show "f v' j = g v' j" if "j \<le> k" for v' j
      using MatchP.prems(2) that \<open>k \<le> i\<close> by simp
  next
    show "f v' j = g v' j" if "j < k" for v' j
      using MatchP.prems(3) that \<open>k \<le> i\<close> by simp
  qed
  have "Regex.match (Formula.sat \<sigma> (V(p \<mapsto> f)) v) r j i = Regex.match (Formula.sat \<sigma> (V(p \<mapsto> g)) v) r j i" for j
    by (intro match_cong_strong) (simp add: atms del: fun_upd_apply)
  then show ?case
    by (simp del: fun_upd_apply)
qed simp_all

lemma V_subst_letpast:
  "safe_letpast p \<phi> \<le> PastRec \<Longrightarrow>
  (\<And>v j. j < i \<Longrightarrow> f v j = g v j) \<Longrightarrow>
  Formula.sat \<sigma> (V(p \<mapsto> f)) v i \<phi> = Formula.sat \<sigma> (V(p \<mapsto> g)) v i \<phi>"
  by (intro V_subst_letpast_gen) (auto intro: order_trans)


subsection \<open>Safe formulas\<close>

subsubsection \<open>Dual operators\<close>

fun remove_neg :: "'t Formula.formula \<Rightarrow> 't Formula.formula" 
  where "remove_neg (\<not>\<^sub>F \<phi>) = \<phi>"
  | "remove_neg \<phi> = \<phi>"

lemma fvi_remove_neg[simp]: "Formula.fvi b (remove_neg \<phi>) = Formula.fvi b \<phi>"
  by (cases \<phi>) simp_all

lemma fvi_list_remove_neg[simp]: "Formula.fvi_list b (remove_neg \<phi>) = Formula.fvi_list b \<phi>"
  by (cases \<phi> rule: remove_neg.cases) simp_all

lemma fv_remove_neg: "fv \<phi> = fv (remove_neg \<phi>)"
  by simp

definition safe_dual where "
  safe_dual conjoined safety_pred \<phi> I \<psi> = (if mem I 0 then
    (safety_pred \<psi> \<and> fv \<phi> \<subseteq> fv \<psi> 
        \<and> (safety_pred \<phi>
        \<or> (case \<phi> of Formula.Neg \<phi>' \<Rightarrow> safety_pred \<phi>' | _ \<Rightarrow> False)
        ))
    else (conjoined \<and> safety_pred \<phi> \<and> safety_pred \<psi> \<and> fv \<phi> = fv \<psi>))"

subsubsection \<open>Termination measure\<close>

lemma size_remove_neg[termination_simp]: "size (remove_neg \<phi>) \<le> size \<phi>"
  by (cases \<phi>) simp_all

lemma size_regex_cong [fundef_cong]:
  assumes "\<And>f. size f < Regex.size_regex size r \<Longrightarrow> size' f = size'' f"
  shows "Regex.size_regex size' r = Regex.size_regex size'' r"
  using assms
  by (induction r) (auto)

lemma safe_dual_size [fundef_cong]:
  assumes "\<And>f. size f \<le> size \<phi> + size \<psi> \<Longrightarrow> safety_pred f = safety_pred' f"
  shows "safe_dual b safety_pred \<phi> I \<psi> = safe_dual b safety_pred' \<phi> I \<psi>"
  using assms
  by (auto simp add: safe_dual_def split: formula.splits)

text \<open>The weights of releases and of conjunctions with a release exceed the sizes of their safe
rewritings.\<close>

fun size' :: "'t Formula.formula \<Rightarrow> nat" 
  where "size' (r \<dagger> ts) = 0"
  | "size' (Formula.Let p \<phi> \<psi>) = size' \<psi> + size' \<phi> + 1"
  | "size' (Formula.Frz p \<phi> \<psi>) = size' \<psi> + size' \<phi> + 1"
  | "size' (Formula.LetPast p \<phi> \<psi>) = size' \<psi> + size' \<phi> + 1"
  | "size' (Formula.LetRec p \<phi> \<psi>) = size' \<psi> + size' \<phi> + 1"
  | "size' (t1 =\<^sub>F t2) = 0"
  | "size' (t1 <\<^sub>F t2) = 0"
  | "size' (t1 \<le>\<^sub>F t2) = 0"
  | "size' (\<not>\<^sub>F \<phi>) = size' \<phi> + 1"
  | "size' (\<phi> \<or>\<^sub>F \<psi>) = size' \<phi> + size' \<psi> + 1"
  | "size' (\<phi> \<and>\<^sub>F \<psi>) = (case \<psi> of
      (\<phi>' \<^bold>R I \<psi>') \<Rightarrow> 2 * size' \<phi> + 2 * size' \<psi> + 1
      | _ \<Rightarrow> size' \<phi> + size' \<psi> + 1
    )"
  | "size' (\<And>\<^sub>F \<phi>s) = sum_list (map (size') \<phi>s) + 1"
  | "size' (\<exists>\<^sub>F:t. \<phi>) = size' \<phi> + 1"
  | "size' (Formula.Agg y \<omega> tys f \<phi>) = size' \<phi> + 1"
  | "size' (\<^bold>Y I \<phi>) = size' \<phi> + 1"
  | "size' (\<^bold>X I \<phi>) = size' \<phi> + 1"
  | "size' (\<phi> \<^bold>S I \<psi>) = size' \<phi> + size' \<psi> + 1"
  | "size' (\<phi> \<^bold>U I \<psi>) = size' \<phi> + size' \<psi> + 1"
  | "size' (\<phi> \<^bold>T I \<psi>) = size' \<phi> + size' \<psi> + 1"
  | "size' (\<phi> \<^bold>R I \<psi>) = 6 * size' \<phi> + 24 * size' \<psi> + 110"
  | "size' (Formula.MatchF I r) = Suc (Regex.size_regex (size') r)"
  | "size' (Formula.MatchP I r) = Suc (Regex.size_regex (size') r)"
  | "size' (formula.TP t) = 0"
  | "size' (formula.TS t) = 0"

lemma size'_Or:
  "size' \<phi> < size' (\<phi> \<and>\<^sub>F \<psi>)"
  "size' \<psi> < size' (\<phi> \<and>\<^sub>F \<psi>)"
  by (auto split: formula.splits)

lemma size'_remove_neg[termination_simp]: "size' (remove_neg \<phi>) \<le> size' \<phi>"
  by (induct \<phi>) auto

lemma size'_regex_cong [fundef_cong]:
  assumes "\<And>f. size' f < Regex.size_regex size' r \<Longrightarrow> size1 f = size2 f"
  shows "Regex.size_regex size1 r = Regex.size_regex size2 r"
  using assms
  by (induction r) (auto)

lemma sum_list_mem_leq:
  fixes f::"'a \<Rightarrow> nat"
  shows "x \<in> set l \<Longrightarrow> f x \<le> sum_list (map f l)"
  by (induction l) (auto)

lemma regex_atms_size': "x \<in> regex.atms r \<Longrightarrow> size' x < regex.size_regex size' r"
  by (induction r) (auto)

lemma safe_dual_size' [fundef_cong]:
  assumes "\<And>f. size' f \<le> size' \<phi> + size' \<psi> \<Longrightarrow> safety_pred f = safety_pred' f"
  shows "safe_dual b safety_pred \<phi> I \<psi> = safe_dual b safety_pred' \<phi> I \<psi>"
  using assms
  by (auto simp add: safe_dual_def split: formula.splits)

lemma size'_and_release: "size' (\<phi> \<and>\<^sub>F (\<phi>' \<^bold>R I \<psi>')) \<ge> size' (and_release_safe_bounded \<phi> \<phi>' I \<psi>') + 1"
  by (clarsimp simp add: and_release_safe_bounded_def eventually_def once_def
      release_safe_bounded_def always_safe_bounded_def Formula.TT_def Formula.FF_def
      split: formula.splits)

lemma size'_Release: "size' (\<phi> \<^bold>R I \<psi>) \<ge> size' (release_safe_0 \<phi> I \<psi>) + size' (release_safe_bounded \<phi> I \<psi>) + 1"
  by (clarsimp simp add: release_safe_0_def eventually_def once_def always_safe_0_def
      release_safe_bounded_def always_safe_bounded_def Formula.TT_def Formula.FF_def
      split: formula.splits)

lemma size'_release_aux:
  "size' (and_release_safe_bounded \<phi> \<phi>' I \<psi>') < 221 + (2 * size' \<phi> + (12 * size' \<phi>' + 48 * size' \<psi>'))"
  "(case \<phi> of \<phi>' \<^bold>R I \<psi>' \<Rightarrow> 2 * size' \<psi> + 2 * size' \<phi> + 1 | _ \<Rightarrow> size' \<psi> + size' \<phi> + 1) + size' (always_safe_0 I \<psi>) < 23 * size' \<psi> + (108 + 6 * size' \<phi>)"
  "size' (release_safe_bounded \<phi> I \<psi>) < 6 * size' \<phi> + 24 * size' \<psi> + 110"
  "size' (release_safe_0 \<phi> I \<psi>) < 6 * size' \<phi> + 24 * size' \<psi> + 110"
  unfolding and_release_safe_bounded_def release_safe_0_def release_safe_bounded_def 
    always_safe_bounded_def always_safe_0_def eventually_def once_def 
    Formula.TT_def Formula.FF_def 
  by (auto split: formula.split)


subsubsection \<open>Boundedness of recursive definitions\<close>

datatype gstat = GGen | GCopy | GNone

text \<open>A recursive definition @{term "Formula.LetRec p \<phi> \<psi>"} defines @{term p} at each time point as
  the least fixpoint of its body, which the monitor reaches by iterating the body from the empty
  table.  The fixpoint need not be finite (@{text "p(x) = a(x) \<or> \<exists>y. p(y) \<and> x = y + 1"}).  The
  analysis below gives each variable of the body a status: @{const GGen} if its values lie in a
  finite set that does not depend on the current table of @{term p}, @{const GCopy} if they lie in
  such a set or among the components of the current table's tuples, and @{const GNone} otherwise.
  If every parameter of @{term p} is @{const GGen} or @{const GCopy}, the fixpoint lies within a
  finite set of tuples (theory @{text Safe_Finite}).

  The analysis keeps an environment of the predicates that depend on the current table: @{term p}
  itself and the predicates that @{const Formula.Let}, @{const Formula.Frz},
  @{const Formula.LetPast} and nested @{const Formula.LetRec} define from it.  Each entry gives the
  status of each parameter and says whether the predicate may depend on the current table also at
  earlier time points (a frozen predicate does, and so does one whose definition refers to such a
  predicate or to a predicate of the environment at a later time point).  A definition that refers
  to no predicate of the environment (for @{const Formula.Frz}: only at earlier time points, and
  not at all to flagged ones) removes the defined predicate from it.  A subformula that
  refers to the predicates of the environment only at earlier time points, and not at all to those
  that may depend on the current table at earlier time points, is a leaf: its variables are
  @{const GGen}.  Conjunctions and negations are analysed by their parts only, so that the
  analysis of a conjunction does not depend on how it is nested.  The analysis follows J.
  Schneider's unfinished one for MonPoly (branch @{text letrec2}).\<close>

fun gnum :: "gstat \<Rightarrow> nat" where
  "gnum GGen = 0"
| "gnum GCopy = 1"
| "gnum GNone = 2"

definition gmax :: "gstat \<Rightarrow> gstat \<Rightarrow> gstat" where
  "gmax a b = (if gnum a \<le> gnum b then b else a)"

definition gmin :: "gstat \<Rightarrow> gstat \<Rightarrow> gstat" where
  "gmin a b = (if gnum a \<le> gnum b then a else b)"

definition tstat :: "(nat \<Rightarrow> gstat) \<Rightarrow> Formula.trm \<Rightarrow> gstat" where
  "tstat A t = (case t of Formula.Var y \<Rightarrow> A y
     | _ \<Rightarrow> if \<forall>y\<in>Formula.fv_trm t. A y = GGen then GGen else GNone)"

definition eq_stat :: "(nat \<Rightarrow> gstat) \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> gstat" where
  "eq_stat A t1 t2 x = gmin (if t1 = Formula.Var x then tstat A t2 else GNone)
     (if t2 = Formula.Var x then tstat A t1 else GNone)"

text \<open>An environment maps a predicate to a flag, set if the predicate may depend on the current
  table at earlier time points, and to the statuses of its parameters.\<close>

type_synonym genv = "((Formula.name \<times> nat) \<times> bool \<times> gstat list) list"

definition gget :: "gstat list \<Rightarrow> nat \<Rightarrow> gstat" where
  "gget gs c = (if c < length gs then gs ! c else GNone)"

definition pstat :: "gstat list \<Rightarrow> Formula.trm list \<Rightarrow> nat \<Rightarrow> gstat" where
  "pstat gs ts x = foldr gmin (map (\<lambda>c. if ts ! c = Formula.Var x then gget gs c else GNone)
     [0..<length ts]) GNone"

definition lmode :: "rec_mode \<Rightarrow> bool \<Rightarrow> rec_mode" where
  "lmode m d = (if d then RUnused else m)"

text \<open>@{term "genv_ok m G \<chi>"}: the formula refers to the predicates of the environment at most in
  mode @{term m}, and not at all to those that may depend on the current table at earlier time
  points.\<close>

definition genv_ok :: "rec_mode \<Rightarrow> genv \<Rightarrow> 't Formula.formula \<Rightarrow> bool" where
  "genv_ok m G \<chi> \<longleftrightarrow> (\<forall>q d gs. map_of G q = Some (d, gs) \<longrightarrow> safe_letrec q \<chi> \<le> lmode m d)"

lemma genv_ok_code[code]: "genv_ok m G \<chi> \<longleftrightarrow> list_all (\<lambda>(q, _). case map_of G q of
    Some (d, _) \<Rightarrow> safe_letrec q \<chi> \<le> lmode m d | None \<Rightarrow> True) G"
proof
  assume H: "genv_ok m G \<chi>"
  show "list_all (\<lambda>(q, _). case map_of G q of Some (d, _) \<Rightarrow> safe_letrec q \<chi> \<le> lmode m d | None \<Rightarrow> True) G"
    unfolding list_all_iff
  proof (intro ballI, clarify)
    fix q d gs
    show "case map_of G q of Some (d, _) \<Rightarrow> safe_letrec q \<chi> \<le> lmode m d | None \<Rightarrow> True"
    proof (cases "map_of G q")
      case (Some e)
      moreover obtain d' gs' where "e = (d', gs')"
        by (cases e)
      ultimately show ?thesis
        using H[unfolded genv_ok_def, rule_format, of q d' gs'] by simp
    qed simp
  qed
next
  assume H: "list_all (\<lambda>(q, _). case map_of G q of Some (d, _) \<Rightarrow> safe_letrec q \<chi> \<le> lmode m d | None \<Rightarrow> True) G"
  show "genv_ok m G \<chi>"
    unfolding genv_ok_def
  proof (intro allI impI)
    fix q d gs
    assume q: "map_of G q = Some (d, gs)"
    then have "(q, d, gs) \<in> set G"
      by (rule map_of_SomeD)
    with H have "case map_of G q of Some (d, _) \<Rightarrow> safe_letrec q \<chi> \<le> lmode m d | None \<Rightarrow> True"
      by (auto simp: list_all_iff)
    with q show "safe_letrec q \<chi> \<le> lmode m d"
      by simp
  qed
qed

definition genv_del :: "Formula.name \<times> nat \<Rightarrow> genv \<Rightarrow> genv" where
  "genv_del q G = filter (\<lambda>(r, _). r \<noteq> q) G"

definition genv_ext :: "Formula.name \<times> nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> gstat list \<Rightarrow> genv \<Rightarrow> genv" where
  "genv_ext q u d gs G = (if u then genv_del q G else (q, d, gs) # genv_del q G)"

text \<open>The parameters of a nested recursive definition: one whose values lie in a finite set in the
  body keeps its status, and the others are bounded by the values of the parameters if all are
  bounded.\<close>

definition rec_stats :: "gstat list \<Rightarrow> gstat list" where
  "rec_stats gs = map (\<lambda>g. if g = GGen then GGen else if list_all (\<lambda>g. g \<noteq> GNone) gs then GCopy else GNone) gs"

definition bleaf :: "genv \<Rightarrow> 't Formula.formula \<Rightarrow> nat \<Rightarrow> gstat \<Rightarrow> gstat" where
  "bleaf G \<chi> x r = (if genv_ok RPast G \<chi> \<and> x \<in> fv \<chi> then GGen else r)"

fun bst :: "genv \<Rightarrow> 't Formula.formula \<Rightarrow> nat \<Rightarrow> gstat" where
  "bst G (Formula.Pred e ts) x = bleaf G (Formula.Pred e ts :: 't Formula.formula) x
     (case map_of G (e, length ts) of None \<Rightarrow> GNone | Some (d, gs) \<Rightarrow> pstat gs ts x)"
| "bst G (Formula.Or \<phi> \<psi>) x = bleaf G (Formula.Or \<phi> \<psi>) x (gmax (bst G \<phi> x) (bst G \<psi> x))"
| "bst G (Formula.And \<phi> \<psi>) x = gmin (bst G \<phi> x)
     (case \<psi> of Formula.Eq t1 t2 \<Rightarrow> eq_stat (\<lambda>y. bst G \<phi> y) t1 t2 x
      | Formula.Less t1 t2 \<Rightarrow> GNone
      | Formula.LessEq t1 t2 \<Rightarrow> GNone
      | Formula.Neg \<psi>' \<Rightarrow> GNone
      | Formula.Trigger \<phi>' I \<psi>' \<Rightarrow> (if mem I 0 then bst G \<psi>' x else GNone)
      | Formula.Release \<phi>' I \<psi>' \<Rightarrow> (if mem I 0 then bst G \<psi> x else GNone)
      | _ \<Rightarrow> bst G \<psi> x)"
| "bst G (Formula.Ands l) x = foldr gmin (map (\<lambda>\<phi>. bst G \<phi> x) l) GNone"
| "bst G (Formula.Neg \<phi>) x = GNone"
| "bst G (Formula.Exists t \<phi>) x = bleaf G (Formula.Exists t \<phi>) x (bst G \<phi> (Suc x))"
| "bst G (Formula.Since \<phi> I \<psi>) x = bleaf G (Formula.Since \<phi> I \<psi>) x
     (if genv_ok RNonFutu G \<psi> then
        (if memL I 0 then bst G \<psi> x else if x \<in> fv \<psi> then GGen else GNone)
      else GNone)"
| "bst G (Formula.Trigger \<phi> I \<psi>) x = bleaf G (Formula.Trigger \<phi> I \<psi>) x
     (if mem I 0 then bst G \<psi> x else GNone)"
| "bst G (Formula.Release \<phi> I \<psi>) x =
     (if mem I 0 then bleaf G (Formula.Release \<phi> I \<psi>) x (bst G \<psi> x) else GNone)"
| "bst G (Formula.Let q \<alpha> \<beta>) x = bleaf G (Formula.Let q \<alpha> \<beta>) x
     (bst (genv_ext (q, Formula.nfv \<alpha>) (genv_ok RUnused G \<alpha>) (\<not> genv_ok RNonFutu G \<alpha>)
       (map (\<lambda>c. bst G \<alpha> c) [0..<Formula.nfv \<alpha>]) G) \<beta> x)"
| "bst G (Formula.Frz q \<alpha> \<beta>) x = bleaf G (Formula.Frz q \<alpha> \<beta>) x
     (bst (genv_ext (q, Formula.nfv \<alpha>) (genv_ok RPast G \<alpha>) True
       (map (\<lambda>c. bst G \<alpha> c) [0..<Formula.nfv \<alpha>]) G) \<beta> x)"
| "bst G (Formula.LetPast q \<alpha> \<beta>) x = bleaf G (Formula.LetPast q \<alpha> \<beta>) x
     (bst (genv_ext (q, Formula.nfv \<alpha>) (genv_ok RUnused (genv_del (q, Formula.nfv \<alpha>) G) \<alpha>)
       (\<not> genv_ok RNonFutu (genv_del (q, Formula.nfv \<alpha>) G) \<alpha>)
       (map (\<lambda>c. bst (((q, Formula.nfv \<alpha>), \<not> genv_ok RNonFutu (genv_del (q, Formula.nfv \<alpha>) G) \<alpha>,
          replicate (Formula.nfv \<alpha>) GNone) # genv_del (q, Formula.nfv \<alpha>) G) \<alpha> c) [0..<Formula.nfv \<alpha>]) G) \<beta> x)"
| "bst G (Formula.LetRec q \<alpha> \<beta>) x = bleaf G (Formula.LetRec q \<alpha> \<beta>) x
     (bst (genv_ext (q, Formula.nfv \<alpha>) (genv_ok RUnused (genv_del (q, Formula.nfv \<alpha>) G) \<alpha>)
       (\<not> genv_ok RNonFutu (genv_del (q, Formula.nfv \<alpha>) G) \<alpha>)
       (rec_stats (map (\<lambda>c. bst (((q, Formula.nfv \<alpha>), \<not> genv_ok RNonFutu (genv_del (q, Formula.nfv \<alpha>) G) \<alpha>,
          replicate (Formula.nfv \<alpha>) GCopy) # genv_del (q, Formula.nfv \<alpha>) G) \<alpha> c) [0..<Formula.nfv \<alpha>])) G) \<beta> x)"
| "bst G \<phi> x = bleaf G \<phi> x GNone"

definition letrec_bounded :: "Formula.name \<times> nat \<Rightarrow> 't Formula.formula \<Rightarrow> bool" where
  "letrec_bounded pn \<phi> \<longleftrightarrow> (\<forall>c < snd pn. bst [(pn, False, replicate (snd pn) GCopy)] \<phi> c \<noteq> GNone)"

lemma letrec_bounded_code[code]:
  "letrec_bounded pn \<phi> \<longleftrightarrow> list_all (\<lambda>c. bst [(pn, False, replicate (snd pn) GCopy)] \<phi> c \<noteq> GNone) [0..<snd pn]"
  by (auto simp: letrec_bounded_def list_all_iff)

lemma foldr_gmin_mem: "foldr gmin xs GNone \<noteq> GNone \<Longrightarrow> \<exists>a\<in>set xs. foldr gmin xs GNone = a"
  by (induct xs) (auto simp: gmin_def)

lemma pstat_GNoneD:
  assumes "pstat gs ts x \<noteq> GNone"
  shows "\<exists>c<length ts. ts ! c = Formula.Var x \<and> pstat gs ts x = gget gs c"
proof -
  let ?l = "map (\<lambda>c. if ts ! c = Formula.Var x then gget gs c else GNone) [0..<length ts]"
  obtain a where a: "a \<in> set ?l" "pstat gs ts x = a"
    using foldr_gmin_mem[of ?l] assms unfolding pstat_def by blast
  with assms show ?thesis
    by (auto split: if_splits)
qed

lemma map_of_genv_del: "map_of (genv_del q G) = (map_of G)(q := None)"
  by (induction G) (auto simp: genv_del_def fun_eq_iff)

lemma map_of_genv_ext: "map_of (genv_ext q u d gs G) r =
    (if r = q then (if u then None else Some (d, gs)) else map_of G r)"
  by (simp add: genv_ext_def map_of_genv_del)

lemma genv_okD: "genv_ok m G \<chi> \<Longrightarrow> map_of G q = Some (d, gs) \<Longrightarrow> safe_letrec q \<chi> \<le> lmode m d"
  unfolding genv_ok_def by blast

subsubsection \<open>Safety predicate\<close>

function (sequential) safe_formula :: "'t Formula.formula \<Rightarrow> bool" 
  where "safe_formula (t1 =\<^sub>F t2) = (Formula.is_Const t1 
      \<and> (Formula.is_Const t2 \<or> Formula.is_Var t2) \<or> Formula.is_Var t1 \<and> Formula.is_Const t2)"
  | "safe_formula (t1 <\<^sub>F t2) = False"
  | "safe_formula (t1 \<le>\<^sub>F t2) = False"
  | "safe_formula (e \<dagger> ts) = (\<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t)"
  | "safe_formula (Formula.Let p \<phi> \<psi>) = ({0..<Formula.nfv \<phi>} \<subseteq> fv \<phi> \<and> safe_formula \<phi> \<and> safe_formula \<psi>)"
  | "safe_formula (Formula.Frz p \<phi> \<psi>) = ({0..<Formula.nfv \<phi>} \<subseteq> fv \<phi> \<and> safe_formula \<phi> \<and> safe_formula \<psi>)"
  | "safe_formula (Formula.LetPast p \<phi> \<psi>) = (safe_letpast (p, Formula.nfv \<phi>) \<phi> \<le> PastRec \<and> {0..<Formula.nfv \<phi>} \<subseteq> fv \<phi> \<and> safe_formula \<phi> \<and> safe_formula \<psi>)"
  | "safe_formula (\<not>\<^sub>F \<phi>) = (fv \<phi> = {} \<and> safe_formula \<phi>)"
  | "safe_formula (\<phi> \<or>\<^sub>F \<psi>) = (fv \<psi> = fv \<phi> \<and> safe_formula \<phi> \<and> safe_formula \<psi>)"
  | "safe_formula (\<phi> \<and>\<^sub>F \<psi>) = (safe_formula \<phi> \<and>
      (safe_assignment (fv \<phi>) \<psi> \<or> safe_formula \<psi> \<or>
        fv \<psi> \<subseteq> fv \<phi> \<and> (is_constraint \<psi> 
        \<or> (case \<psi> of 
          \<not>\<^sub>F \<psi>' \<Rightarrow> safe_formula \<psi>'
        | (\<phi>' \<^bold>T I \<psi>') \<Rightarrow> safe_dual True safe_formula \<phi>' I \<psi>'
        | (\<phi>' \<^bold>R I \<psi>') \<Rightarrow> (bounded I \<and> \<not> mem I 0 \<and>
            safe_formula \<phi>' \<and> safe_formula \<psi>' \<and> fv \<phi>' = fv \<psi>' \<and>
            safe_formula (and_release_safe_bounded \<phi> \<phi>' I \<psi>')
          )
        | _ \<Rightarrow> False))))"
  | "safe_formula (\<And>\<^sub>F l) = (let (pos, neg) = partition safe_formula l in pos \<noteq> [] \<and>
      list_all safe_formula (map remove_neg neg) \<and> \<Union>(set (map fv neg)) \<subseteq> \<Union>(set (map fv pos)))"
  | "safe_formula (\<exists>\<^sub>F:t. \<phi>) = (safe_formula \<phi> \<and> 0 \<in> fv \<phi>)"
  | "safe_formula (Formula.Agg y \<omega> tys f \<phi>) = (safe_formula \<phi> \<and> y + length tys \<notin> fv \<phi> \<and> {0..<length tys} \<subseteq> fv \<phi> \<and> fv_trm f \<subseteq> fv \<phi>)"
  | "safe_formula (\<^bold>Y I \<phi>) = (safe_formula \<phi>)"
  | "safe_formula (\<^bold>X I \<phi>) = (safe_formula \<phi>)"
  | "safe_formula (\<phi> \<^bold>S I \<psi>) = (fv \<phi> \<subseteq> fv \<psi> \<and>
      (safe_formula \<phi> \<or> (case \<phi> of \<not>\<^sub>F \<phi>' \<Rightarrow> safe_formula \<phi>' | _ \<Rightarrow> False)) \<and> safe_formula \<psi>)"
  | "safe_formula (\<phi> \<^bold>U I \<psi>) = (fv \<phi> \<subseteq> fv \<psi> \<and>
      (safe_formula \<phi> \<or> (case \<phi> of \<not>\<^sub>F \<phi>' \<Rightarrow> safe_formula \<phi>' | _ \<Rightarrow> False)) \<and> safe_formula \<psi>)"
  | "safe_formula (\<phi> \<^bold>T I \<psi>) = safe_dual False safe_formula \<phi> I \<psi>"
  | "safe_formula (\<phi> \<^bold>R I \<psi>) = (mem I 0 \<and> bounded I \<and> safe_formula \<psi> 
        \<and> fv \<phi> \<subseteq> fv \<psi> \<and> safe_formula (\<psi> \<and>\<^sub>F \<phi>))"
  | "safe_formula (Formula.MatchP I r) = Regex.safe_regex fv (\<lambda>g \<phi>. safe_formula \<phi> \<or>
       (g = Lax \<and> (case \<phi> of \<not>\<^sub>F \<phi>' \<Rightarrow> safe_formula \<phi>' | _ \<Rightarrow> False))) Past Strict r"
  | "safe_formula (Formula.MatchF I r) = Regex.safe_regex fv (\<lambda>g \<phi>. safe_formula \<phi> \<or>
       (g = Lax \<and> (case \<phi> of \<not>\<^sub>F \<phi>' \<Rightarrow> safe_formula \<phi>' | _ \<Rightarrow> False))) Futu Strict r"
  | "safe_formula (Formula.TP t) = (Formula.is_Var t \<or> Formula.is_Const t)"
  | "safe_formula (Formula.TS t) = (Formula.is_Var t \<or> Formula.is_Const t)"
  | "safe_formula (Formula.LetRec p \<phi> \<psi>) = (safe_letrec (p, Formula.nfv \<phi>) \<phi> \<le> RPos \<and>
      safe_letpast (p, Formula.nfv \<phi>) \<phi> \<le> NonFutuRec \<and> {0..<Formula.nfv \<phi>} \<subseteq> fv \<phi> \<and>
      letrec_bounded (p, Formula.nfv \<phi>) \<phi> \<and> safe_formula \<phi> \<and> safe_formula \<psi>)"
  by pat_completeness auto

termination safe_formula
proof ((relation "measure size'"; simp split: formula.splits), 
    goal_cases R_self_bdd Ands1 Ands2 rgx1 rgx2 rgx3 rgx4)
  case (R_self_bdd \<phi> \<psi> \<psi>\<^sub>L I \<psi>\<^sub>R)
  then show ?case
    by (clarsimp simp add: and_release_safe_bounded_def release_safe_bounded_def 
        Formula.eventually_def Formula.once_def always_safe_bounded_def Formula.TT_def 
        split: formula.splits)
next
  case (Ands1 l \<phi>)
  then show ?case 
    by (force dest!: sum_list_mem_leq[of _ _ size'])
next
  case (Ands2 l pair safes \<phi>)
  then obtain \<psi> where "\<psi> \<in> set l" and "\<phi> = remove_neg \<psi>"
    by blast
  then have "size' \<phi> \<le> sum_list (map size' l)"
    using size'_remove_neg[of \<psi>] sum_list_mem_leq[of \<psi> l size']
    by simp
  then show ?case 
    by simp
qed (auto dest!: regex_atms_size')

lemma safe_abbrevs[simp]: "safe_formula Formula.TT" "safe_formula Formula.FF"
  unfolding Formula.TT_def Formula.FF_def by auto

lemma first_safe[simp]: "safe_formula Formula.first"
  by (simp add: Formula.first_def)

lemma once_safe[simp]: "safe_formula (once I \<phi>) = safe_formula \<phi>"
  by (simp add: once_def)

lemma eventually_safe[simp]: "safe_formula (eventually I \<phi>) = safe_formula \<phi>"
  by (simp add: eventually_def)

lemma safe_eventually_TT [simp]: "safe_formula (\<not>\<^sub>F Formula.eventually I Formula.TT)"
  by (simp add: eventually_def)

lemma always_safe_0_safe[simp]: "safe_formula (always_safe_0 I \<phi>) = safe_formula \<phi>"
  by (auto simp add: always_safe_0_def)

lemma always_safe_bounded_safe[simp]: "safe_formula (always_safe_bounded I \<phi>) = safe_formula \<phi>"
  by (auto simp add: always_safe_bounded_def)

lemma safe_release_bdd_iff: "safe_formula (release_safe_bounded \<phi>' I \<psi>') \<longleftrightarrow> 
  safe_formula \<phi>' \<and> safe_formula \<psi>' \<and> fv \<phi>' = fv \<psi>'"
  by (auto simp add: release_safe_bounded_def once_def safe_dual_def
      safe_assignment_iff)

lemma safe_formula_release_bounded:
  assumes "safe_formula \<phi> \<and> safe_formula \<psi> \<and> fv \<phi> = fv \<psi>"
  shows "safe_formula (release_safe_bounded \<phi> I \<psi>)"
  using assms safe_release_bdd_iff
  by blast


subsubsection \<open>Safe atoms of regular expressions\<close>

definition safe_neg :: "'t Formula.formula \<Rightarrow> bool" where
  "safe_neg \<phi> \<longleftrightarrow> safe_formula (remove_neg \<phi>)"

abbreviation "rgx_safe_pred \<equiv> (\<lambda>g \<phi>. safe_formula \<phi> \<or>
  (g = Lax \<and> (case \<phi> of \<not>\<^sub>F \<phi>' \<Rightarrow> safe_formula \<phi>' | _ \<Rightarrow> False)))"

lemma safe_regex_safe_formula:
  "Regex.safe_regex fv rgx_safe_pred m g r \<Longrightarrow> \<phi> \<in> Regex.atms r \<Longrightarrow> safe_formula \<phi> \<or>
  (\<exists>\<psi>. \<phi> = \<not>\<^sub>F \<psi> \<and> safe_formula \<psi>)"
  by (cases g) 
    (auto dest!: safe_regex_safe[rotated] 
      split: Formula.formula.splits[where formula=\<phi>])

definition safe_atms :: "'t Formula.formula Regex.regex \<Rightarrow> 't Formula.formula set" 
  where "safe_atms r = (\<Union>\<phi> \<in> Regex.atms r.
     if safe_formula \<phi> then {\<phi>} else case \<phi> of \<not>\<^sub>F \<phi>' \<Rightarrow> {\<phi>'} | _ \<Rightarrow> {})"

lemma safe_atms_simps[simp]:
  "safe_atms (Regex.Skip n) = {}"
  "safe_atms (Regex.Test \<phi>) = (if safe_formula \<phi> then {\<phi>} else case \<phi> of \<not>\<^sub>F \<phi>' \<Rightarrow> {\<phi>'} | _ \<Rightarrow> {})"
  "safe_atms (Regex.Plus r s) = safe_atms r \<union> safe_atms s"
  "safe_atms (Regex.Times r s) = safe_atms r \<union> safe_atms s"
  "safe_atms (Regex.Star r) = safe_atms r"
  unfolding safe_atms_def by auto

lemma finite_safe_atms[simp]: "finite (safe_atms r)"
  by (induct r) (auto split: Formula.formula.splits)

lemma match_safe_atms_fv:
  assumes "Regex.safe_regex fv rgx_safe_pred temp Strict r"
    "Regex.match P r j i"
    "x \<in> fv (formula.MatchP I r) \<or> x \<in> fv (formula.MatchF I r)"
  shows "\<exists>\<phi>\<in>safe_atms r. \<exists>k. P k \<phi> \<and> x \<in> fv \<phi>"
  using assms
proof (induction r arbitrary: i j)
  case (Plus r1 r2)
  from Plus.prems(1,3) have safe: "Regex.safe_regex fv rgx_safe_pred temp Strict r1"
      "Regex.safe_regex fv rgx_safe_pred temp Strict r2"
    and x: "x \<in> fv (formula.MatchP I r1) \<or> x \<in> fv (formula.MatchF I r1)"
      "x \<in> fv (formula.MatchP I r2) \<or> x \<in> fv (formula.MatchF I r2)"
    by auto
  from Plus.prems(2) consider (r1) "Regex.match P r1 j i"
    | (r2) "Regex.match P r2 j i"
    by auto
  then show ?case
  proof cases
    case r1
    from Plus.IH(1)[OF safe(1) this x(1)] show ?thesis
      by auto
  next
    case r2
    from Plus.IH(2)[OF safe(2) this x(2)] show ?thesis
      by auto
  qed
next
  case (Times r1 r2)
  from Times.prems(2) obtain k where
    m1: "Regex.match P r1 j k" and
    m2: "Regex.match P r2 k i"
    by auto
  show ?case
  proof (cases temp)
    case Past
    with Times.prems(1,3) have "Regex.safe_regex fv rgx_safe_pred temp Strict r1"
      and "x \<in> fv (formula.MatchP I r1) \<or> x \<in> fv (formula.MatchF I r1)"
      by auto
    from Times.IH(1)[OF this(1) m1 this(2)] show ?thesis
      by auto
  next
    case Futu
    with Times.prems(1,3) have "Regex.safe_regex fv rgx_safe_pred temp Strict r2"
      and "x \<in> fv (formula.MatchP I r2) \<or> x \<in> fv (formula.MatchF I r2)"
      by auto
    from Times.IH(2)[OF this(1) m2 this(2)] show ?thesis
      by auto
  qed
qed auto

lemma atms_size':
  assumes "x \<in> safe_atms r"
  shows "size' x < Regex.size_regex size' r"
proof -
  { fix y assume "y \<in> regex.atms r" "case y of formula.Neg z \<Rightarrow> x = z | _ \<Rightarrow> False"
    then have "size' x < Regex.size_regex size' r"
      by (cases y rule: formula.exhaust) (auto dest: regex_atms_size')
  }
  with assms show ?thesis
    unfolding safe_atms_def
    by (auto split: formula.splits dest: regex_atms_size')
qed

lemma fv_regex_alt2: "Regex.safe_regex fv rgx_safe_pred m g r
  \<Longrightarrow> Formula.fv_regex r = (\<Union>\<phi> \<in> safe_atms r. Formula.fv \<phi>)"
  unfolding fv_regex_alt safe_atms_def
  by (auto 0 3 dest: safe_regex_safe_formula)

lemma atms_empty_safe_atms: "Regex.safe_regex fv rgx_safe_pred m g r
  \<Longrightarrow> safe_atms r = {} \<longleftrightarrow> regex.atms r = {}"
  by (induct r rule: safe_regex_induct) (auto split: if_splits simp: case_Neg_iff)


subsection \<open>Induction on safe formulas\<close>

lemma safe_formula_induct[consumes 1, case_names Eq_Const Eq_Var1 Eq_Var2 Pred Let Frz LetPast
    And_assign And_safe And_constraint And_Not And_Trigger And_Release
    Ands Neg Or Exists Agg
    Prev Next Since Not_Since Until Not_Until
    Trigger_0 Trigger
    Release_0 Release
    MatchP MatchF TP TS LetRec]:
  assumes "safe_formula \<phi>"
    and Eq_Const: "\<And>c d. P (\<^bold>c c =\<^sub>F \<^bold>c d)"
    and Eq_Var1: "\<And>c x. P (\<^bold>c c =\<^sub>F \<^bold>v x)"
    and Eq_Var2: "\<And>c x. P (\<^bold>v x =\<^sub>F (\<^bold>c c))"
    and Pred: "\<And>e ts. \<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow> P (e \<dagger> ts)"
    and Let: "\<And>p \<phi> \<psi>. {0..<Formula.nfv \<phi>} \<subseteq> fv \<phi> \<Longrightarrow> safe_formula \<phi> \<Longrightarrow> safe_formula \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P (Formula.Let p \<phi> \<psi>)"
    and Frz: "\<And>p \<phi> \<psi>. {0..<Formula.nfv \<phi>} \<subseteq> fv \<phi> \<Longrightarrow> safe_formula \<phi> \<Longrightarrow> safe_formula \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P (Formula.Frz p \<phi> \<psi>)"
    and LetPast: "\<And>p \<phi> \<psi>. safe_letpast (p, Formula.nfv \<phi>) \<phi> \<le> PastRec 
      \<Longrightarrow> {0..<Formula.nfv \<phi>} \<subseteq> fv \<phi> \<Longrightarrow> safe_formula \<phi> \<Longrightarrow> safe_formula \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P (Formula.LetPast p \<phi> \<psi>)"
    and And_assign: "\<And>\<phi> \<psi>. safe_formula \<phi> \<Longrightarrow> safe_assignment (fv \<phi>) \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P (\<phi> \<and>\<^sub>F \<psi>)"
    and And_safe: "\<And>\<phi> \<psi>. safe_formula \<phi> \<Longrightarrow> \<not> safe_assignment (fv \<phi>) \<psi> \<Longrightarrow> safe_formula \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P (\<phi> \<and>\<^sub>F \<psi>)"
    and And_constraint: "\<And>\<phi> \<psi>. safe_formula \<phi> \<Longrightarrow> \<not> safe_assignment (fv \<phi>) \<psi> 
      \<Longrightarrow> \<not> safe_formula \<psi> \<Longrightarrow> fv \<psi> \<subseteq> fv \<phi> \<Longrightarrow> is_constraint \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P (\<phi> \<and>\<^sub>F \<psi>)"
    and And_Not: "\<And>\<phi> \<psi>. safe_formula \<phi> \<Longrightarrow> \<not> safe_assignment (fv \<phi>) (\<not>\<^sub>F \<psi>) 
      \<Longrightarrow> \<not> safe_formula (\<not>\<^sub>F \<psi>) \<Longrightarrow> fv (\<not>\<^sub>F \<psi>) \<subseteq> fv \<phi> \<Longrightarrow> \<not> is_constraint (\<not>\<^sub>F \<psi>) 
      \<Longrightarrow> safe_formula \<psi> \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P (\<phi> \<and>\<^sub>F (\<not>\<^sub>F \<psi>))"
    and And_Trigger: "\<And>\<phi> \<phi>' I \<psi>'. safe_formula \<phi> \<Longrightarrow> safe_formula \<phi>' 
      \<Longrightarrow> safe_dual True safe_formula \<phi>' I \<psi>' \<Longrightarrow> fv (\<phi>' \<^bold>T I \<psi>') \<subseteq> fv \<phi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<phi>' \<Longrightarrow> P \<psi>' \<Longrightarrow> P (\<phi> \<and>\<^sub>F (\<phi>' \<^bold>T I \<psi>'))"
    and And_Release: "\<And>\<phi> \<phi>' I \<psi>'. safe_formula \<phi> \<Longrightarrow> safe_formula \<phi>' 
      \<Longrightarrow> safe_formula \<psi>' \<Longrightarrow> fv \<phi>' = fv \<psi>' \<Longrightarrow> bounded I \<Longrightarrow> \<not> mem I 0 
      \<Longrightarrow> fv (\<phi>' \<^bold>R I \<psi>') \<subseteq> fv \<phi>  \<Longrightarrow> P (and_release_safe_bounded \<phi> \<phi>' I \<psi>') 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<phi>' \<Longrightarrow> P \<psi>' \<Longrightarrow> P (\<phi> \<and>\<^sub>F (\<phi>' \<^bold>R I \<psi>'))"
    and Ands: "\<And>l pos neg. (pos, neg) = partition safe_formula l \<Longrightarrow> pos \<noteq> [] \<Longrightarrow>
      list_all safe_formula pos \<Longrightarrow> list_all safe_formula (map remove_neg neg) \<Longrightarrow>
      (\<Union>\<phi>\<in>set neg. fv \<phi>) \<subseteq> (\<Union>\<phi>\<in>set pos. fv \<phi>) \<Longrightarrow>
      list_all P pos \<Longrightarrow> list_all P (map remove_neg neg) \<Longrightarrow> P (\<And>\<^sub>F l)"
    and Neg: "\<And>\<phi>. fv \<phi> = {} \<Longrightarrow> safe_formula \<phi> \<Longrightarrow> P \<phi> \<Longrightarrow> P (\<not>\<^sub>F \<phi>)"
    and Or: "\<And>\<phi> \<psi>. fv \<psi> = fv \<phi> \<Longrightarrow> safe_formula \<phi> \<Longrightarrow> safe_formula \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P (\<phi> \<or>\<^sub>F \<psi>)"
    and Exists: "\<And>t \<phi>. safe_formula \<phi> \<Longrightarrow> 0 \<in> fv \<phi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P (\<exists>\<^sub>F:t. \<phi>)"
    and Agg: "\<And>y \<omega> tys f \<phi>. y + length tys \<notin> fv \<phi> \<Longrightarrow> {0..<length tys} \<subseteq> fv \<phi> 
      \<Longrightarrow> fv_trm f \<subseteq> fv \<phi> \<Longrightarrow> safe_formula \<phi> 
      \<Longrightarrow> (\<And>\<phi>'. size' \<phi>' \<le> size' \<phi> \<Longrightarrow> safe_formula \<phi>' \<Longrightarrow> P \<phi>') \<Longrightarrow> P (Formula.Agg y \<omega> tys f \<phi>)"
    and Prev: "\<And>I \<phi>. safe_formula \<phi> \<Longrightarrow> P \<phi> \<Longrightarrow> P (\<^bold>Y I \<phi>)"
    and Next: "\<And>I \<phi>. safe_formula \<phi> \<Longrightarrow> P \<phi> \<Longrightarrow> P (\<^bold>X I \<phi>)"
    and Since: "\<And>\<phi> I \<psi>. fv \<phi> \<subseteq> fv \<psi> \<Longrightarrow> safe_formula \<phi> \<Longrightarrow> safe_formula \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P (\<phi> \<^bold>S I \<psi>)"
    and Not_Since: "\<And>\<phi> I \<psi>. fv (\<not>\<^sub>F \<phi>) \<subseteq> fv \<psi> \<Longrightarrow> safe_formula \<phi> 
      \<Longrightarrow> \<not> safe_formula (\<not>\<^sub>F \<phi>) \<Longrightarrow> safe_formula \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P ((\<not>\<^sub>F \<phi>) \<^bold>S I \<psi> )"
    and Until: "\<And>\<phi> I \<psi>. fv \<phi> \<subseteq> fv \<psi> \<Longrightarrow> safe_formula \<phi> \<Longrightarrow> safe_formula \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P (\<phi> \<^bold>U I \<psi>)"
    and Not_Until: "\<And>\<phi> I \<psi>. fv (\<not>\<^sub>F \<phi>) \<subseteq> fv \<psi> \<Longrightarrow> safe_formula \<phi> \<Longrightarrow> \<not> safe_formula (\<not>\<^sub>F \<phi>) 
      \<Longrightarrow> safe_formula \<psi> \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P ((\<not>\<^sub>F \<phi>) \<^bold>U I \<psi>)"
    and Trigger_0: "\<And>\<phi> I \<psi>. mem I 0 \<Longrightarrow> safe_formula \<psi> \<Longrightarrow> fv \<phi> \<subseteq> fv \<psi>  
      \<Longrightarrow> ((safe_formula \<phi> \<and> P \<phi>) 
        \<or> (case \<phi> of Formula.Neg \<phi>' \<Rightarrow> safe_formula \<phi>' \<and> P \<phi>' | _ \<Rightarrow> False))
      \<Longrightarrow> P \<psi> \<Longrightarrow> P (\<phi> \<^bold>T I \<psi>)"
    and Trigger: "\<And>\<phi> I \<psi>. False \<Longrightarrow> \<not> mem I 0 \<Longrightarrow> fv \<phi> = fv \<psi>
      \<Longrightarrow> safe_formula \<phi> \<Longrightarrow> safe_formula \<psi> 
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P (\<phi> \<^bold>T I \<psi>)"
    and Release_0: "\<And>\<phi> I \<psi>. mem I 0 \<Longrightarrow> bounded I \<Longrightarrow> safe_formula \<psi> \<Longrightarrow> fv \<phi> \<subseteq> fv \<psi> 
      \<Longrightarrow> safe_formula (\<psi> \<and>\<^sub>F \<phi>) \<Longrightarrow> P \<psi> \<Longrightarrow> P (\<psi> \<and>\<^sub>F \<phi>) \<Longrightarrow> (safe_formula \<phi> \<Longrightarrow> P \<phi>)
      \<Longrightarrow> (\<And>\<phi>'. \<phi> = \<not>\<^sub>F \<phi>' \<Longrightarrow> safe_formula \<phi>' \<Longrightarrow> P \<phi>') \<Longrightarrow> P (\<phi> \<^bold>R I \<psi>)"
    and Release: "\<And>\<phi> I \<psi>. False \<Longrightarrow> \<not>mem I 0 \<Longrightarrow> fv \<phi> = fv \<psi> \<Longrightarrow> safe_formula \<phi> 
      \<Longrightarrow> safe_formula \<psi> \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi> \<Longrightarrow> P (\<phi> \<^bold>R I \<psi>)"
    and MatchP: "\<And>I r. Regex.safe_regex fv rgx_safe_pred Past Strict r \<Longrightarrow> \<forall>\<phi> \<in> safe_atms r. P \<phi> \<Longrightarrow> P (Formula.MatchP I r)"
    and MatchF: "\<And>I r. Regex.safe_regex fv rgx_safe_pred Futu Strict r \<Longrightarrow> \<forall>\<phi> \<in> safe_atms r. P \<phi> \<Longrightarrow> P (Formula.MatchF I r)"
    and TP: "\<And>t. Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow> P (Formula.TP t)"
    and TS: "\<And>t. Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow> P (Formula.TS t)"
    and LetRec: "\<And>p \<phi> \<psi>. safe_letrec (p, Formula.nfv \<phi>) \<phi> \<le> RPos
      \<Longrightarrow> safe_letpast (p, Formula.nfv \<phi>) \<phi> \<le> NonFutuRec \<Longrightarrow> {0..<Formula.nfv \<phi>} \<subseteq> fv \<phi>
      \<Longrightarrow> letrec_bounded (p, Formula.nfv \<phi>) \<phi> \<Longrightarrow> safe_formula \<phi> \<Longrightarrow> safe_formula \<psi>
      \<Longrightarrow> P \<phi> \<Longrightarrow> P \<psi>
      \<Longrightarrow> (\<And>\<chi>. size' \<chi> < size' (Formula.LetRec p \<phi> \<psi>) \<Longrightarrow> safe_formula \<chi> \<Longrightarrow> P \<chi>)
      \<Longrightarrow> P (Formula.LetRec p \<phi> \<psi>)"
  shows "P \<phi>"
  using assms(1) 
proof (induction "size' \<phi>" arbitrary: \<phi> rule: nat_less_induct)
  case 1
  then have IH: "size' \<psi> < size' \<phi> \<Longrightarrow> safe_formula \<psi> \<Longrightarrow> P \<psi>" "safe_formula \<phi>" for \<psi>
    by auto
  then show ?case
  proof (cases \<phi> rule: safe_formula.cases)
    case (1 t1 t2)
    then show ?thesis 
      using Eq_Const Eq_Var1 Eq_Var2 IH 
      by (auto simp: trm.is_Const_def trm.is_Var_def)
  next
    case (10 \<phi>' \<psi>')
    from IH(2)[unfolded 10]
    consider (a) "safe_assignment (fv \<phi>') \<psi>'"
      | (b) "\<not> safe_assignment (fv \<phi>') \<psi>'" "safe_formula \<psi>'"
      | (c) "fv \<psi>' \<subseteq> fv \<phi>'" "\<not> safe_assignment (fv \<phi>') \<psi>'" "\<not> safe_formula \<psi>'" "is_constraint \<psi>'"
      | (d) \<psi>'' where "fv \<psi>' \<subseteq> fv \<phi>'" "\<not> safe_assignment (fv \<phi>') \<psi>'" "\<not> safe_formula \<psi>'"
        "\<not> is_constraint \<psi>'" "\<psi>' = \<not>\<^sub>F \<psi>''" "safe_formula \<psi>''"
            | (e) \<phi>'' I \<psi>'' where "\<psi>' = \<phi>'' \<^bold>T I \<psi>''" "safe_dual True safe_formula \<phi>'' I \<psi>''" 
          "fv \<psi>' \<subseteq> fv \<phi>'" "safe_formula \<phi>'"
      | (f) \<phi>'' I \<psi>'' where "\<psi>' = \<phi>'' \<^bold>R I \<psi>''" "\<not>mem I 0" "bounded I"
          "safe_formula (and_release_safe_bounded \<phi>' \<phi>'' I \<psi>'')" "safe_formula \<phi>'" 
          "safe_formula \<phi>''" "safe_formula \<psi>''" "fv \<phi>'' = fv \<psi>''" "fv \<psi>' \<subseteq> fv \<phi>'"
      by (cases \<psi>')
        (auto split: if_splits)
    then show ?thesis 
    proof cases
      case a
      thus ?thesis 
        using IH by (auto simp: 10 intro: And_assign split: formula.splits)
    next
      case b
      thus ?thesis 
        using IH by (auto simp: 10 intro: And_safe split: formula.splits)
    next
      case c
      thus ?thesis 
        using IH by (auto simp: 10 is_constraint_iff intro: And_constraint split: formula.splits)
    next
      case d
      thus ?thesis 
        using IH by (auto simp: 10 intro!: And_Not)
    next
      case e
      thus ?thesis 
        using IH \<open>safe_formula \<phi>'\<close>
      proof (cases "safe_formula \<phi>''")
        case False
        hence mem: "mem I 0"
          using e False
          by (auto simp add: safe_dual_def split: if_splits)
        hence safe_dual'_mem_0: "safe_dual False safe_formula \<phi>'' I \<psi>''"
          using e
          unfolding safe_dual_def
          by auto
        hence \<psi>_props:
          "\<not> safe_assignment (fv \<phi>') \<psi>'"
          "safe_formula \<psi>'"
          using e(1) safe_dual'_mem_0
          unfolding safe_assignment_def
          by auto
        thus ?thesis
          using IH \<open>safe_formula \<phi>'\<close>
          by (auto simp: 10 intro!: And_safe split: formula.splits)
      next
        case True
        from e(2) have "safe_formula \<psi>''"
          by (simp add: safe_dual_def split: if_splits)
        with \<open>safe_formula \<phi>'\<close> True have "P \<phi>'" "P \<phi>''" "P \<psi>''"
          by (auto simp: 10 e(1) intro!: IH)
        with e(4) True e(2) e(3)[unfolded e(1)] show ?thesis
          unfolding 10 e(1) by (rule And_Trigger)
      qed
    next
      case f
      hence p: "P \<phi>'" "P \<phi>''" "P \<psi>''"
        using f
        by (auto simp: 10 intro!: IH)
      have subs: "FV (\<phi>'' \<^bold>R I \<psi>'') \<subseteq> FV \<phi>'"
        using f(9)[unfolded f(1)] .
      show ?thesis
        unfolding 10
        using IH(2)
        by (auto simp: 10 f intro!: And_Release[OF \<open>safe_formula \<phi>'\<close> f(6,7,8,3,2) subs _ p]
            IH size'_and_release size'_release_aux split: formula.splits)
    qed
  next
    case (11 l)
    obtain pos neg where posneg: "(pos, neg) = partition safe_formula l" by simp
    have "pos \<noteq> []" using IH(2) posneg by (simp add: 11)
    moreover have "list_all safe_formula pos" 
      using posneg 
      by (simp add: list.pred_set)
    moreover have safe_remove_neg: "list_all safe_formula (map remove_neg neg)"
      using IH(2) posneg 
      by (auto simp: 11)
    moreover have "list_all P pos"
      using posneg IH(1)
      by (auto simp add: 11 list_all_iff le_imp_less_Suc size_list_estimation') 
        (meson le_imp_less_Suc sum_list_mem_leq)
    moreover have "list_all P (map remove_neg neg)"
      using IH(1) posneg safe_remove_neg
      by (auto simp add: 11 list_all_iff le_imp_less_Suc size_list_estimation' size_remove_neg)
        (meson le_imp_less_Suc order.trans size'_remove_neg sum_list_mem_leq)
    ultimately show ?thesis 
      using IH Ands posneg 
      by (simp add: 11)
  next
    case (16 \<phi>' I \<psi>')
    from IH(2) have fv: "fv \<phi>' \<subseteq> fv \<psi>'" and safe_\<psi>: "safe_formula \<psi>'"
      and safe_\<phi>: "safe_formula \<phi>' \<or> (case \<phi>' of \<not>\<^sub>F \<phi>'' \<Rightarrow> safe_formula \<phi>'' | _ \<Rightarrow> False)"
      by (simp_all add: 16)
    have P_\<psi>: "P \<psi>'"
      using safe_\<psi> by (intro IH(1)) (simp_all add: 16)
    from safe_\<phi> show ?thesis
    proof (rule disjE_Not2)
      assume safe_\<phi>': "safe_formula \<phi>'"
      then have P_\<phi>: "P \<phi>'"
        by (intro IH(1)) (simp_all add: 16)
      from fv safe_\<phi>' safe_\<psi> P_\<phi> P_\<psi> show ?thesis
        unfolding 16 by (rule Since)
    next
      assume unsafe: "\<not> safe_formula \<phi>'"
        and "case \<phi>' of \<not>\<^sub>F \<phi>'' \<Rightarrow> safe_formula \<phi>'' | _ \<Rightarrow> False"
      then obtain \<phi>'' where \<phi>': "\<phi>' = \<not>\<^sub>F \<phi>''" and safe_\<phi>'': "safe_formula \<phi>''"
        by (elim case_NegE)
      then have P_\<phi>: "P \<phi>''"
        by (intro IH(1)) (simp_all add: 16)
      from fv safe_\<phi>'' unsafe safe_\<psi> P_\<phi> P_\<psi> show ?thesis
        unfolding 16 \<phi>' by (rule Not_Since)
    qed
  next
    case (17 \<phi>' I \<psi>')
    from IH(2) have fv: "fv \<phi>' \<subseteq> fv \<psi>'" and safe_\<psi>: "safe_formula \<psi>'"
      and safe_\<phi>: "safe_formula \<phi>' \<or> (case \<phi>' of \<not>\<^sub>F \<phi>'' \<Rightarrow> safe_formula \<phi>'' | _ \<Rightarrow> False)"
      by (simp_all add: 17)
    have P_\<psi>: "P \<psi>'"
      using safe_\<psi> by (intro IH(1)) (simp_all add: 17)
    from safe_\<phi> show ?thesis
    proof (rule disjE_Not2)
      assume safe_\<phi>': "safe_formula \<phi>'"
      then have P_\<phi>: "P \<phi>'"
        by (intro IH(1)) (simp_all add: 17)
      from fv safe_\<phi>' safe_\<psi> P_\<phi> P_\<psi> show ?thesis
        unfolding 17 by (rule Until)
    next
      assume unsafe: "\<not> safe_formula \<phi>'"
        and "case \<phi>' of \<not>\<^sub>F \<phi>'' \<Rightarrow> safe_formula \<phi>'' | _ \<Rightarrow> False"
      then obtain \<phi>'' where \<phi>': "\<phi>' = \<not>\<^sub>F \<phi>''" and safe_\<phi>'': "safe_formula \<phi>''"
        by (elim case_NegE)
      then have P_\<phi>: "P \<phi>''"
        by (intro IH(1)) (simp_all add: 17)
      from fv safe_\<phi>'' unsafe safe_\<psi> P_\<phi> P_\<psi> show ?thesis
        unfolding 17 \<phi>' by (rule Not_Until)
    qed
  next
    case (18 \<phi>' I \<psi>')
    show ?thesis
    proof (cases "mem I 0")
      case mem0: True
      show ?thesis
      proof (cases "case \<phi>' of \<not>\<^sub>F \<gamma> \<Rightarrow> safe_formula \<gamma> | _ \<Rightarrow> False")
        case True
        then obtain \<phi>'' where "\<phi>' = \<not>\<^sub>F \<phi>''" 
          and "safe_formula \<phi>''"
          by (auto split: formula.splits)
        hence "P \<phi>''" "safe_formula \<psi>' \<Longrightarrow> P \<psi>'"
          by (auto simp: 18 intro!: IH)
        then show ?thesis 
          using mem0 18 \<open>\<phi>' = \<not>\<^sub>F \<phi>''\<close> \<open>safe_formula \<phi>\<close>
          by (auto simp add: safe_dual_def intro!: Trigger_0)
      next
        case False
        hence "safe_formula \<phi>' \<Longrightarrow> P \<phi>'" "safe_formula \<psi>' \<Longrightarrow> P \<psi>'"
          by (auto simp: 18 intro!: IH)
        then show ?thesis 
          using False mem0 18 \<open>safe_formula \<phi>\<close>
          by (auto simp add: safe_dual_def intro!: Trigger_0)
      qed
    next
      case False
      then show ?thesis 
        using \<open>safe_formula \<phi>\<close> IH Trigger[OF _ False]
        by (simp add: 18 safe_dual_def)
    qed
  next
    case (19 \<phi>' I \<psi>')
    then show ?thesis
    proof (cases "mem I 0")
      case mem: True
      have size_and: "size' (\<psi>' \<and>\<^sub>F \<phi>') < size' (\<phi>' \<^bold>R I \<psi>')"
        by (simp split: formula.splits)
      show ?thesis 
        unfolding 19
        using \<open>safe_formula \<phi>\<close>[unfolded 19] size_and
        by (intro Release_0) (auto intro!: IH[unfolded 19])
    next
      case False
      then show ?thesis 
        using \<open>safe_formula \<phi>\<close>
        by (simp add: 19 safe_dual_def)
    qed
  next
    case (20 I r)
    have case_Neg: "\<phi> \<in> (case x of \<not>\<^sub>F \<phi>' \<Rightarrow> {\<phi>'} | _ \<Rightarrow> {}) \<longleftrightarrow> x = \<not>\<^sub>F \<phi>" 
      for \<phi> :: "'t Formula.formula" and x
      by (auto split: Formula.formula.splits)
    {
      fix \<psi>
      assume atms: "\<psi> \<in> safe_atms r"
      then have "safe_formula \<psi>"
        using safe_regex_safe_formula IH(2)
        by (fastforce simp: 20 safe_atms_def)
      moreover have obs: "size' \<psi> \<le> regex.size_regex size' r"
        using atms
        by (auto simp: safe_atms_def size_regex_estimation' case_Neg)
      ultimately have "P \<psi>"
        using IH(1)
        by (auto simp: 20)
    }
    then show ?thesis
      using IH(2)
      by (auto simp: 20 intro!: MatchP)
  next
    case (21 I r)
    have case_Neg: "\<phi> \<in> (case x of \<not>\<^sub>F \<phi>' \<Rightarrow> {\<phi>'} | _ \<Rightarrow> {}) \<longleftrightarrow> x = \<not>\<^sub>F \<phi>" 
      for \<phi> :: "'t Formula.formula" and x
      by (auto split: Formula.formula.splits)
    {
      fix \<psi>
      assume atms: "\<psi> \<in> safe_atms r"
      then have "safe_formula \<psi>"
        using safe_regex_safe_formula IH(2)
        by (fastforce simp: 21 safe_atms_def)
      moreover have "size' \<psi> \<le> regex.size_regex size' r"
        using atms
        by (auto simp: safe_atms_def size_regex_estimation' case_Neg)
      ultimately have "P \<psi>"
        using IH(1)
        by (auto simp: 21)
    }
    then show ?thesis
      using IH(2)
      by (auto simp: 21 intro!: MatchF)
  next
    case (24 p \<phi>' \<psi>')
    have "P \<chi>" if "size' \<chi> < size' (Formula.LetRec p \<phi>' \<psi>')" "safe_formula \<chi>" for \<chi>
      using that by (intro IH(1)) (simp_all add: 24)
    then show ?thesis
      using IH(2) unfolding 24 by (intro LetRec) auto
  qed (auto simp: assms)
qed


subsection \<open>Future boundedness\<close>

qualified fun future_bounded :: "'t Formula.formula \<Rightarrow> bool" where
  "future_bounded (Formula.Pred _ _) = True"
| "future_bounded (Formula.Let p \<phi> \<psi>) = (future_bounded \<phi> \<and> future_bounded \<psi>)"
| "future_bounded (Formula.Frz p \<phi> \<psi>) = (future_bounded \<phi> \<and> future_bounded \<psi>)"
| "future_bounded (Formula.LetPast p \<phi> \<psi>) = (safe_letpast (p, Formula.nfv \<phi>) \<phi> \<le> PastRec \<and> future_bounded \<phi> \<and> future_bounded \<psi>)"
| "future_bounded (Formula.LetRec p \<phi> \<psi>) =
    (safe_letpast (p, Formula.nfv \<phi>) \<phi> \<le> NonFutuRec \<and> future_bounded \<phi> \<and> future_bounded \<psi>)"
| "future_bounded (Formula.Eq _ _) = True"
| "future_bounded (Formula.Less _ _) = True"
| "future_bounded (Formula.LessEq _ _) = True"
| "future_bounded (\<not>\<^sub>F \<phi>) = future_bounded \<phi>"
| "future_bounded (\<phi> \<or>\<^sub>F \<psi>) = (future_bounded \<phi> \<and> future_bounded \<psi>)"
| "future_bounded (\<phi> \<and>\<^sub>F \<psi>) = (future_bounded \<phi> \<and> future_bounded \<psi>)"
| "future_bounded (\<And>\<^sub>F l) = list_all future_bounded l"
| "future_bounded (\<exists>\<^sub>F:t. \<phi>) = future_bounded \<phi>"
| "future_bounded (Formula.Agg y \<omega> tys f \<phi>) = future_bounded \<phi>"
| "future_bounded (\<^bold>Y I \<phi>) = future_bounded \<phi>"
| "future_bounded (\<^bold>X I \<phi>) = future_bounded \<phi>"
| "future_bounded (\<phi> \<^bold>S I \<psi>) = (future_bounded \<phi> \<and> future_bounded \<psi>)"
| "future_bounded (\<phi> \<^bold>U I \<psi>) = (future_bounded \<phi> \<and> future_bounded \<psi> \<and> bounded I)"
| "future_bounded (Formula.Trigger \<phi> I \<psi>) = (future_bounded \<phi> \<and> future_bounded \<psi>)"
| "future_bounded (Formula.Release \<phi> I \<psi>) = (future_bounded \<phi> \<and> future_bounded \<psi> \<and> bounded I)"
| "future_bounded (Formula.MatchP I r) = Regex.pred_regex future_bounded r"
| "future_bounded (Formula.MatchF I r) = (Regex.pred_regex future_bounded r \<and> bounded I)"
| "future_bounded (Formula.TP _) = True"
| "future_bounded (Formula.TS _) = True"

lemma TT_future_bounded[simp]: "future_bounded Formula.TT"
  by (simp add: Formula.TT_def Formula.FF_def)

lemma first_future_bounded[simp]: "future_bounded Formula.first"
  by (simp add: Formula.first_def)

lemma once_future_bounded[simp]: "future_bounded (once I \<phi>) = future_bounded \<phi>"
  by (simp add: once_def)

lemma eventually_future_bounded[simp]: 
  "future_bounded (eventually I \<phi>) = (future_bounded \<phi> \<and> bounded I)"
  by (simp add: eventually_def)

lemma always_safe_0_future_bounded[simp]: 
  "future_bounded (always_safe_0 I \<phi>) = (future_bounded \<phi> \<and> bounded I)"
  by (simp add: always_safe_0_def bounded.rep_eq flip_int_double_upper.rep_eq)

lemma always_safe_bounded_future_bounded[simp]: 
  "future_bounded (always_safe_bounded I \<phi>) = (future_bounded \<phi> \<and> bounded I)"
  by (auto simp add: always_safe_bounded_def bounded.rep_eq int_remove_lower_bound.rep_eq)

lemma release_bounded_future_bounded: "future_bounded (release_safe_bounded \<phi> I \<psi>) 
  \<longleftrightarrow> (bounded I \<and> \<not>mem I 0 \<and> future_bounded \<psi> \<and> future_bounded \<phi>)"
proof (rule iffI)
  assume "future_bounded (release_safe_bounded \<phi> I \<psi>)"
  then show "bounded I \<and> \<not>mem I 0 \<and> future_bounded \<psi> \<and> future_bounded \<phi>"
    by (auto simp add: release_safe_bounded_def eventually_def bounded.rep_eq flip_int_less_lower.rep_eq)
next
  assume "bounded I \<and> \<not>mem I 0 \<and> future_bounded \<psi> \<and> future_bounded \<phi>"
  then show "future_bounded (release_safe_bounded \<phi> I \<psi>)"
    using flip_int_less_lower_props[of I "flip_int_less_lower I"] int_remove_lower_bound_bounded
  by (auto simp add: release_safe_bounded_def eventually_def)
qed

lemma release_safe_0_future_bounded[simp]:
  "future_bounded (release_safe_0 \<phi> I \<psi>) = (bounded I \<and> future_bounded \<psi> \<and> future_bounded \<phi>)"
  by (auto simp add: release_safe_0_def)

lemma future_bounded_remove_neg: "future_bounded (remove_neg \<phi>) = future_bounded \<phi>"
  by (cases \<phi>) auto

lemma safe_assignment_future_bounded: "safe_assignment X \<phi> \<Longrightarrow> future_bounded \<phi>"
  unfolding safe_assignment_def by (auto split: formula.splits)

lemma is_constraint_future_bounded: "is_constraint \<phi> \<Longrightarrow> future_bounded \<phi>"
  by (induction rule: is_constraint.induct) simp_all


subsection \<open>Slicing of traces\<close>

qualified fun matches ::
  "Formula.env \<Rightarrow> 't Formula.formula \<Rightarrow> Formula.name \<times> event_data list \<Rightarrow> bool" where
  "matches v (Formula.Pred r ts) e = (fst e = r \<and> map (Formula.eval_trm v) ts = snd e)"
| "matches v (Formula.Let p \<phi> \<psi>) e =
    ((\<exists>v'. length v' = Formula.nfv \<phi> \<and> matches v' \<phi> e \<and> matches v \<psi> (p, v')) \<or>
    (fst e \<noteq> p \<or> length (snd e) \<noteq> Formula.nfv \<phi>) \<and> matches v \<psi> e)"
| "matches v (Formula.Frz p \<phi> \<psi>) e =
    ((\<exists>v'. length v' = Formula.nfv \<phi> \<and> matches v' \<phi> e \<and> matches v \<psi> (p, v')) \<or>
    (fst e \<noteq> p \<or> length (snd e) \<noteq> Formula.nfv \<phi>) \<and> matches v \<psi> e)"
| "matches v (Formula.LetPast p \<phi> \<psi>) e =
    ((fst e \<noteq> p \<or> length (snd e) \<noteq> Formula.nfv \<phi>) \<and>
      (\<exists>e'. (\<lambda>e' e. matches (snd e') \<phi> e \<and> fst e' = p \<and> length (snd e') = Formula.nfv \<phi>)\<^sup>*\<^sup>* e' e \<and> matches v \<psi> e'))"
| "matches v (Formula.Eq _ _) e = False"
| "matches v (Formula.Less _ _) e = False"
| "matches v (Formula.LessEq _ _) e = False"
| "matches v (\<not>\<^sub>F \<phi>) e = matches v \<phi> e"
| "matches v (\<phi> \<or>\<^sub>F \<psi>) e = (matches v \<phi> e \<or> matches v \<psi> e)"
| "matches v (\<phi> \<and>\<^sub>F \<psi>) e = (matches v \<phi> e \<or> matches v \<psi> e)"
| "matches v (\<And>\<^sub>F l) e = (\<exists>\<phi>\<in>set l. matches v \<phi> e)"
| "matches v (\<exists>\<^sub>F:t. \<phi>) e = (\<exists>z. matches (z # v) \<phi> e)"
| "matches v (Formula.Agg y \<omega> tys f \<phi>) e = (\<exists>zs. length zs = length tys \<and> matches (zs @ v) \<phi> e)"
| "matches v (\<^bold>Y I \<phi>) e = matches v \<phi> e"
| "matches v (\<^bold>X I \<phi>) e = matches v \<phi> e"
| "matches v (\<phi> \<^bold>S I \<psi>) e = (matches v \<phi> e \<or> matches v \<psi> e)"
| "matches v (\<phi> \<^bold>U I \<psi>) e = (matches v \<phi> e \<or> matches v \<psi> e)"
| "matches v (Formula.Trigger \<phi> I \<psi>) e = (matches v \<phi> e \<or> matches v \<psi> e)"
| "matches v (Formula.Release \<phi> I \<psi>) e = (matches v \<phi> e \<or> matches v \<psi> e)"
| "matches v (Formula.MatchP I r) e = (\<exists>\<phi> \<in> Regex.atms r. matches v \<phi> e)"
| "matches v (Formula.MatchF I r) e = (\<exists>\<phi> \<in> Regex.atms r. matches v \<phi> e)"
| "matches v (Formula.TP _) e = False"
| "matches v (Formula.TS _) e = False"
| "matches v (Formula.LetRec p \<phi> \<psi>) e =
    ((fst e \<noteq> p \<or> length (snd e) \<noteq> Formula.nfv \<phi>) \<and>
      (\<exists>e'. (\<lambda>e' e. matches (snd e') \<phi> e \<and> fst e' = p \<and> length (snd e') = Formula.nfv \<phi>)\<^sup>*\<^sup>* e' e \<and>
        matches v \<psi> e'))"

abbreviation relevant_events where "relevant_events \<phi> S \<equiv> {e. S \<inter> {v. matches v \<phi> e} \<noteq> {}}"

lemma sat_slice_strong:
  assumes "v \<in> S" "dom V = dom V'"
    "\<And>p n v i. (p, n) \<in> dom V \<Longrightarrow> (p, v) \<in> relevant_events \<phi> S \<Longrightarrow> n = length v \<Longrightarrow>
      the (V (p, n)) v i = the (V' (p, n)) v i"
  shows "relevant_events \<phi> S - {e. (fst e, length (snd e)) \<in> dom V} \<subseteq> E \<Longrightarrow>
    Formula.sat \<sigma> V v i \<phi> \<longleftrightarrow> Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) V' v i \<phi>"
  using assms
proof (induction \<phi> arbitrary: V V' v S i)
  case (Pred r ts)
  let ?rn = "(r, length ts)"
  show ?case proof (cases "V ?rn")
    case None
    then have "V' ?rn = None" using \<open>dom V = dom V'\<close> by auto
    with None Pred(1,2) show ?thesis by (auto simp: domIff dest!: subsetD)
  next
    case (Some a)
    moreover obtain a' where "V' ?rn = Some a'" using Some \<open>dom V = dom V'\<close> by auto
    moreover have "the (V ?rn) (map (Formula.eval_trm v) ts) i = the (V' ?rn) (map (Formula.eval_trm v) ts) i"
      using Some Pred(2,4) by fastforce
    ultimately show ?thesis by simp
  qed
next
  case (Let p \<phi> \<psi>)
  from Let.prems show ?case unfolding sat.simps
  proof (intro Let(2)[of S], goal_cases relevant v dom V)
    case (V p' n v' i)
    then show ?case
    proof (cases "(p', n) = (p, Formula.nfv \<phi>)")
      case True
      with V show ?thesis
        unfolding fun_upd_apply eqTrueI[OF True] if_True option.sel mem_Collect_eq
      proof (intro conj_cong refl Let(1)[where
        S="{v'. (p, v') \<in> relevant_events \<psi> S \<and> length v' = Formula.nfv \<phi>}" and V=V],
        goal_cases relevant' v' dom' V')
        case relevant'
        then show ?case
          by (elim subset_trans[rotated]) auto
      next
        case v'
        with True show ?case by simp
      next
        case (V' p' v' i)
        then show ?case
          by (intro V(4)) auto
      qed auto
    next
      case False
      from V(3,5,6,7) show ?thesis
        unfolding fun_upd_apply eq_False[THEN iffD2, OF False] if_False
        using False by (intro V(4)) (auto simp add: dom_def)
    qed
  qed (auto simp: dom_def)
next
  case (Frz p \<phi> \<psi>)
  from Frz.prems show ?case unfolding sat.simps
  proof (intro Frz(2)[of S], goal_cases relevant v dom V)
    case (V p' n v' i)
    then show ?case
    proof (cases "(p', n) = (p, Formula.nfv \<phi>)")
      case True
      with V show ?thesis
        unfolding fun_upd_apply eqTrueI[OF True] if_True option.sel mem_Collect_eq
      proof (intro conj_cong refl Frz(1)[where
        S="{v'. (p, v') \<in> relevant_events \<psi> S \<and> length v' = Formula.nfv \<phi>}" and V=V],
        goal_cases relevant' v' dom' V')
        case relevant'
        then show ?case
          by (elim subset_trans[rotated]) auto
      next
        case v'
        with True show ?case by simp
      next
        case (V' p' v' i)
        then show ?case
          by (intro V(4)) auto
      qed auto
    next
      case False
      from V(3,5,6,7) show ?thesis
        unfolding fun_upd_apply eq_False[THEN iffD2, OF False] if_False
        using False by (intro V(4)) (auto simp add: dom_def)
    qed
  qed (auto simp: dom_def)
next
  case (LetPast p \<phi> \<psi>)
  show ?case unfolding sat.simps Let_def
  proof (intro LetPast.IH(2)[of "S"], goal_cases relevant v dom V)
    case (V p' n v' i')
    show ?case
    proof (cases "(p', n) = (p, Formula.nfv \<phi>)")
      case True
      let ?pn = "(p, Formula.nfv \<phi>)"
      let ?R = "(\<lambda>e' e. matches (snd e') \<phi> e \<and> fst e' = p \<and> length (snd e') = Formula.nfv \<phi>)\<^sup>*\<^sup>*"
      have inter_matches_imp_R: "?R (p, v') (p, w) \<Longrightarrow> matches w \<phi> (p'', u) \<Longrightarrow> length w = Formula.nfv \<phi> \<Longrightarrow>
        ?R (p, v') (p'', u)" for w p'' u
        by (auto intro: rtranclp.rtrancl_into_rtrancl)

      have "letpast_sat (\<lambda>X u k. Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k \<phi>) w j =
          letpast_sat (\<lambda>X u k. Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) (V'(?pn \<mapsto> X)) u k \<phi>) w j"
        if "?R (p, v') (p, w)" "length w = Formula.nfv \<phi>" "j \<le> i'" for w j
        using that
      proof (induct "\<lambda>X u k. Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k \<phi>" w j rule: letpast_sat.induct)
        case (1 w j)
        show ?case
        proof (subst (1 2) letpast_sat.simps,
            rule LetPast.IH(1)[where S="{w. ?R (p, v') (p, w) \<and> length w = Formula.nfv \<phi>}"],
            goal_cases relevant R dom eq)
          case relevant
          have "relevant_events \<phi> {w. ?R (p, v') (p, w) \<and> length w = Formula.nfv \<phi>} - {e. (fst e, length (snd e)) \<in> insert ?pn (dom V)}
          \<subseteq> relevant_events (Formula.LetPast p \<phi> \<psi>) S - {e. (fst e, length (snd e)) \<in> dom V}"
            using V(2) True
            by (auto dest!: inter_matches_imp_R)
          also have "insert ?pn (dom V) = dom (V(?pn \<mapsto> \<lambda>w j'. j' < j \<and> letpast_sat (\<lambda>X u k. Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k \<phi>) w j'))"
            by simp
          finally show ?case
            using LetPast.prems(1) by (rule subset_trans)
        next
          case R
          with 1 show ?case by simp
        next
          case dom
          then show ?case
            using LetPast.prems(3) by (auto simp add: dom_def)
        next
          case (eq p'' n' w' j')
          show ?case proof (cases "(p'', n') = ?pn")
            case True
            moreover have "letpast_sat (\<lambda>X u k. Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k \<phi>) w' j' =
            letpast_sat (\<lambda>X u k. Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) (V'(?pn \<mapsto> X)) u k \<phi>) w' j'"
              if "j' < j"
              using that eq "1" True
              by (auto split: if_splits dest: inter_matches_imp_R)
            ultimately show ?thesis
              by (simp cong: conj_cong)
          next
            case False
            then show ?thesis
              using eq V(2) LetPast.prems(4)[of p'' n' w' j'] True
              by (fastforce simp add: dom_def dest: inter_matches_imp_R)
          qed
        qed
      qed
      then show ?thesis
        using V(3) True by auto
    next
      case False
      then show ?thesis
        using V LetPast.prems(4)[of p' n v' i']
        by (fastforce simp: dom_def)
    qed
  qed (use LetPast.prems in \<open>auto simp: dom_def\<close>)
next
  case (LetRec p \<phi> \<psi>)
  let ?\<beta> = "\<phi>"
  note IH1 = LetRec.IH(1)
  show ?case unfolding sat.simps Let_def
  proof (intro LetRec.IH(2)[of "S"], goal_cases relevant v dom V)
    case (V p' n v' i')
    show ?case
    proof (cases "(p', n) = (p, Formula.nfv \<phi>)")
      case True
      let ?pn = "(p, Formula.nfv \<phi>)"
      let ?R = "(\<lambda>e' e. matches (snd e') \<phi> e \<and> fst e' = p \<and> length (snd e') = Formula.nfv \<phi>)\<^sup>*\<^sup>*"
      let ?Rs = "{w. ?R (p, v') (p, w) \<and> length w = Formula.nfv \<phi>}"
      let ?L = "letrec_sat (Formula.nfv \<phi>) (\<lambda>X u k. Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k ?\<beta>)"
      let ?L' = "letrec_sat (Formula.nfv \<phi>) (\<lambda>X u k. Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) (V'(?pn \<mapsto> X)) u k ?\<beta>)"
      have inter_matches_imp_R: "?R (p, v') (p, w) \<Longrightarrow> matches w \<phi> (p'', u) \<Longrightarrow> length w = Formula.nfv \<phi> \<Longrightarrow>
        ?R (p, v') (p'', u)" for w p'' u
        by (auto intro: rtranclp.rtrancl_into_rtrancl)
      have "?L w j = ?L' w j" if "w \<in> ?Rs" for w j
        using that
      proof (induction j arbitrary: w rule: less_induct)
        case (less j)
        let ?Z = "\<lambda>A u k. if k < j then ?L u k else u \<in> A"
        let ?Z' = "\<lambda>A u k. if k < j then ?L' u k else u \<in> A"
        let ?g = "\<lambda>A. {w. length w = Formula.nfv \<phi> \<and> Formula.sat \<sigma> (V(?pn \<mapsto> ?Z A)) w j ?\<beta>}"
        let ?g' = "\<lambda>A. {w. length w = Formula.nfv \<phi> \<and>
          Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) (V'(?pn \<mapsto> ?Z' A)) w j ?\<beta>}"
        have "lfp ?g \<inter> ?Rs = lfp ?g' \<inter> ?Rs"
        proof (rule lfp_cong_on)
          fix A A' x
          assume AA: "A \<inter> ?Rs = A' \<inter> ?Rs" and x: "x \<in> ?Rs"
          have "Formula.sat \<sigma> (V(?pn \<mapsto> ?Z A)) x j ?\<beta> =
            Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) (V'(?pn \<mapsto> ?Z' A')) x j ?\<beta>"
          proof (rule IH1[where S = ?Rs], goal_cases relevant R dom eq)
            case relevant
            have "e \<in> relevant_events (Formula.LetRec p \<phi> \<psi>) S - {e. (fst e, length (snd e)) \<in> dom V}"
              if e: "e \<in> relevant_events ?\<beta> ?Rs - {e. (fst e, length (snd e)) \<in> insert ?pn (dom V)}" for e
            proof -
              from e obtain w where w: "?R (p, v') (p, w)" "length w = Formula.nfv \<phi>"
                "matches w \<phi> e"
                by auto
              then have R: "?R (p, v') e"
                using inter_matches_imp_R[of w "fst e" "snd e"] by auto
              from V(2) True obtain x where "x \<in> S" "matches x \<psi> (p, v')"
                by auto
              with R e show ?thesis
                by auto
            qed
            then have "relevant_events ?\<beta> ?Rs - {e. (fst e, length (snd e)) \<in> insert ?pn (dom V)}
              \<subseteq> relevant_events (Formula.LetRec p \<phi> \<psi>) S - {e. (fst e, length (snd e)) \<in> dom V}"
              by blast
            also have "insert ?pn (dom V) = dom (V(?pn \<mapsto> ?Z A))"
              by simp
            finally show ?case
              using LetRec.prems(1) by (rule subset_trans)
          next
            case R
            show ?case
              by (rule x)
          next
            case dom
            then show ?case
              using LetRec.prems(3) by (auto simp add: dom_def)
          next
            case (eq p'' n' w' j')
            show ?case
            proof (cases "(p'', n') = ?pn")
              case True
              then have w': "w' \<in> ?Rs"
                using eq by (auto dest: inter_matches_imp_R)
              have "?Z A w' j' = ?Z' A' w' j'"
              proof (cases "j' < j")
                case True
                from less.IH[OF True w'] True show ?thesis
                  by (simp only: if_True)
              next
                case False
                have "w' \<in> A \<longleftrightarrow> w' \<in> A'"
                  using AA w' by blast
                with False show ?thesis
                  by (simp only: if_False)
              qed
              with True eq(3) show ?thesis
                by simp
            next
              case False
              then show ?thesis
                using eq V(2) LetRec.prems(4)[of p'' n' w' j'] True
                by (fastforce simp add: dom_def dest: inter_matches_imp_R)
            qed
          qed
          then show "x \<in> ?g A \<longleftrightarrow> x \<in> ?g' A'"
            by simp
        qed
        then show ?case
          using less.prems
          unfolding letrec_sat.simps[of _ "\<lambda>X u k. Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k ?\<beta>" w j]
            letrec_sat.simps[of _ "\<lambda>X u k. Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) (V'(?pn \<mapsto> X)) u k ?\<beta>" w j]
          by blast
      qed
      then show ?thesis
        using V(3) True by auto
    next
      case False
      then show ?thesis
        using V LetRec.prems(4)[of p' n v' i']
        by (fastforce simp: dom_def)
    qed
  qed (use LetRec.prems in \<open>auto simp: dom_def\<close>)
next
  case (Or \<phi> \<psi>)
  show ?case using Or.IH[of S V v V'] Or.prems
    by (auto simp: Collect_disj_eq Int_Un_distrib subset_iff)
next
  case (And \<phi> \<psi>)
  show ?case using And.IH[of S V v V'] And.prems
    by (auto simp: Collect_disj_eq Int_Un_distrib subset_iff)
next
  case (Ands l)
  obtain "relevant_events (\<And>\<^sub>F l) S - {e. (fst e, length (snd e)) \<in> dom V} \<subseteq> E" "v \<in> S"
    using Ands.prems(1) Ands.prems(2) by blast
  then have "{e. S \<inter> {v. matches v (\<And>\<^sub>F l) e} \<noteq> {}} - {e. (fst e, length (snd e)) \<in> dom V} \<subseteq> E" by simp
  have "\<And>\<phi>. \<phi> \<in> set l \<Longrightarrow> Formula.sat \<sigma> V v i \<phi> \<longleftrightarrow> Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) V' v i \<phi>"
  proof -
    fix \<phi> assume "\<phi> \<in> set l"
    have "relevant_events \<phi> S = {e. S \<inter> {v. matches v \<phi> e} \<noteq> {}}" by simp
    have "{e. S \<inter> {v. matches v \<phi> e} \<noteq> {}} \<subseteq> {e. S \<inter> {v. matches v (\<And>\<^sub>F l) e} \<noteq> {}}" (is "?A \<subseteq> ?B")
    proof (rule subsetI)
      fix e assume "e \<in> ?A"
      then have "S \<inter> {v. matches v \<phi> e} \<noteq> {}" by blast
      moreover have "S \<inter> {v. matches v (\<And>\<^sub>F l) e} \<noteq> {}"
      proof -
        obtain v where "v \<in> S" "matches v \<phi> e" using calculation by blast
        then show ?thesis using \<open>\<phi> \<in> set l\<close> by auto
      qed
      then show "e \<in> ?B" by blast
    qed
    then have "relevant_events \<phi> S - {e. (fst e, length (snd e)) \<in> dom V} \<subseteq> E"
      using Ands.prems(1) by auto
    then show "Formula.sat \<sigma> V v i \<phi> \<longleftrightarrow> Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) V' v i \<phi>"
      using Ands.prems(2,3) \<open>\<phi> \<in> set l\<close>
      by (intro Ands.IH[of \<phi> S V v V' i] Ands.prems(4)) auto
  qed
  show ?case using \<open>\<And>\<phi>. \<phi> \<in> set l \<Longrightarrow> Formula.sat \<sigma> V v i \<phi> = Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) V' v i \<phi>\<close> Formula.sat.simps(11) by blast
next
  case (Exists t \<phi>)
  have "Formula.sat \<sigma> V (z # v) i \<phi> = Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) V' (z # v) i \<phi>" for z
    using Exists.prems(1-3) by (intro Exists.IH[where S="{z # v | v. v \<in> S}"] Exists.prems(4)) auto
  then show ?case by simp
next
  case (Agg y \<omega> tys f \<phi>)
  have "Formula.sat \<sigma> V (zs @ v) i \<phi> = Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) V' (zs @ v) i \<phi>" if "length zs = length tys" for zs
    using that Agg.prems(1-3) by (intro Agg.IH[where S="{zs @ v | v. v \<in> S}"] Agg.prems(4)) auto
  then show ?case by (simp cong: conj_cong)
next
  case (Prev I \<phi>)
  then show ?case by (auto cong: nat.case_cong)
next
  case (Next I \<phi>)
  then show ?case by simp
next
  case (Since \<phi> I \<psi>)
  show ?case using Since.IH[of S V] Since.prems
   by (auto simp: Collect_disj_eq Int_Un_distrib subset_iff)
next
  case (Until \<phi> I \<psi>)
  show ?case using Until.IH[of S V] Until.prems
    by (auto simp: Collect_disj_eq Int_Un_distrib subset_iff)
next
  case (Trigger \<phi> I \<psi>)
  show ?case using Trigger.IH[of S V] Trigger.prems
    by (auto simp: Collect_disj_eq Int_Un_distrib subset_iff)
next
  case (Release \<phi> I \<psi>)
  show ?case using Release.IH[of S V] Release.prems
    by (auto simp: Collect_disj_eq Int_Un_distrib subset_iff)
next
  case (MatchP I r)
  from MatchP.prems(1-3) have "Regex.match (Formula.sat \<sigma> V v) r = Regex.match (Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) V' v) r"
    by (intro Regex.match_fv_cong MatchP(1)[of _ S V v] MatchP.prems(4)) auto
  then show ?case
    by auto
next
  case (MatchF I r)
  from MatchF.prems(1-3) have "Regex.match (Formula.sat \<sigma> V v) r = Regex.match (Formula.sat (map_\<Gamma> (\<lambda>D. D \<inter> E) \<sigma>) V' v) r"
    by (intro Regex.match_fv_cong MatchF(1)[of _ S V v] MatchF.prems(4)) auto
  then show ?case
    by auto
qed simp_all

end

unbundle MFODL_no_notation


(*<*)
end
(*>*)
