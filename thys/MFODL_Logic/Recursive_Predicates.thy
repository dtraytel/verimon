(*<*)
theory Recursive_Predicates
  imports Formula Lexicographic_Fixpoint
begin
(*>*)

section \<open>Recursively defined predicates\<close>

text \<open>@{term "Formula.LetRec p \<gamma> \<phi> \<psi>"} defines the predicate @{term p} by the conjunction of the
  guard @{term \<gamma>} and the body @{term \<phi>}, which may refer to @{term p} itself, as the least
  fixpoint of that conjunction taken one time point after the other (@{const letrec_sat}).  If
  the conjunction refers to @{term p} positively at the current time point and arbitrarily at
  earlier ones, which the analysis @{text safe_letrec} of this theory checks, this is the least
  fixpoint in the lexicographic order on time, and @{term p} satisfies its definition.
  @{const Formula.LetPast} is the case of a reference to earlier time points only.  The guard
  is there for monitoring: a guard that does not refer to @{term p} bounds the defined relation
  at each time point, whatever the body is.
  The lexicographic fixpoints and the analysis follow J. Schneider's development for MonPoly
  (branch @{text letrec2}).\<close>

subsection \<open>Least fixpoints, one time point after the other\<close>

text \<open>The lexicographic least fixpoint of a function that is monotone in the current time point and
  does not depend on later ones is, at each time point, the least fixpoint of the function with the
  earlier time points fixed.\<close>

lemma llfp_pointwise:
  fixes f :: "(nat \<Rightarrow> 'a :: complete_lattice) \<Rightarrow> nat \<Rightarrow> 'a"
  assumes "stratified_mono (\<le>) (<) f"
  shows "llfp f i = lfp (\<lambda>S. f (\<lambda>k. if k < i then llfp f k else S) i)"
proof -
  interpret stratified_mono "(\<le>)" "(<)" f
    by fact
  let ?L = "llfp_stepwise f"
  let ?x = "lfp (llfp_step i)"
  define g where "g S = f (\<lambda>k. if k < i then ?L k else S) i" for S
  have cong: "f x j = f y j" if "\<And>k. k \<le> j \<Longrightarrow> x k = y k" for x y j
    by (rule antisym; rule stratified_mono_f) (use that in auto)
  have mono_g: "mono g"
    unfolding g_def by (intro monoI stratified_mono_f) auto
  have fx: "llfp_step i ?x = ?x"
    by (rule lfp_unfold[OF mono_llfp_step, symmetric])
  have "?x i = llfp_step i ?x i"
    by (simp add: fx)
  also have "\<dots> = f (\<lambda>k. if k < i then ?L k else ?x k) i"
    by (simp add: llfp_step_def)
  also have "\<dots> = g (?x i)"
    by (subst g_def, rule cong) auto
  finally have "lfp g \<le> ?x i"
    by (intro lfp_lowerbound) simp
  moreover have "?x i \<le> lfp g"
  proof -
    define x' where "x' = ?x(i := lfp g)"
    have "llfp_step i x' j \<le> x' j" for j
    proof -
      consider "j < i" | "j = i" | "i < j"
        by linarith
      then show ?thesis
      proof cases
        case 1
        have "llfp_step i x' j = f (\<lambda>k. if k < i then ?L k else x' k) j"
          using 1 by (simp add: llfp_step_def)
        also have "\<dots> = f (\<lambda>k. if k < i then ?L k else ?x k) j"
          by (rule cong) (use 1 in auto)
        also have "\<dots> = llfp_step i ?x j"
          using 1 by (simp add: llfp_step_def)
        finally show ?thesis
          using 1 by (simp add: fx x'_def)
      next
        case 2
        have "llfp_step i x' i = f (\<lambda>k. if k < i then ?L k else x' k) i"
          by (simp add: llfp_step_def)
        also have "\<dots> = g (lfp g)"
          by (subst g_def, rule cong) (auto simp: x'_def)
        also have "\<dots> = lfp g"
          by (rule lfp_unfold[OF mono_g, symmetric])
        finally show ?thesis
          using 2 by (simp add: x'_def)
      next
        case 3
        then show ?thesis
          by (simp add: llfp_step_def)
      qed
    qed
    then have "?x \<le> x'"
      by (intro lfp_lowerbound le_funI)
    then show ?thesis
      by (auto simp: le_fun_def x'_def dest: spec[of _ i])
  qed
  ultimately have "?x i = lfp g"
    by (rule antisym[rotated])
  moreover have "?L i = ?x i"
    by (rule llfp_stepwise_alt)
  ultimately have "?L i = lfp (\<lambda>S. f (\<lambda>k. if k < i then ?L k else S) i)"
    by (simp add: g_def[abs_def])
  then show ?thesis
    unfolding llfp_eq_stepwise .
qed

subsection \<open>Modes of reference\<close>

text \<open>How a formula refers to a predicate: not at all; only at earlier time points; at earlier
  time points and positively, or negatively, at the current one; at no later time point; or
  arbitrarily.\<close>

datatype rec_mode = RUnused | RPast | RPos | RNeg | RNonFutu | RAny

instantiation rec_mode :: "{finite, bounded_semilattice_sup_bot, monoid_mult, mult_zero}"
begin

fun sup_rec_mode where
  "RAny \<squnion> _ = RAny"
| "_ \<squnion> RAny = RAny"
| "RNonFutu \<squnion> _ = RNonFutu"
| "_ \<squnion> RNonFutu = RNonFutu"
| "RPos \<squnion> RNeg = RNonFutu"
| "RNeg \<squnion> RPos = RNonFutu"
| "RPos \<squnion> _ = RPos"
| "_ \<squnion> RPos = RPos"
| "RNeg \<squnion> _ = RNeg"
| "_ \<squnion> RNeg = RNeg"
| "RPast \<squnion> _ = RPast"
| "_ \<squnion> RPast = RPast"
| "RUnused \<squnion> RUnused = RUnused"

definition "\<bottom> = RUnused"

definition less_eq_rec_mode :: "rec_mode \<Rightarrow> rec_mode \<Rightarrow> bool" where
  "less_eq_rec_mode x y \<longleftrightarrow> x \<squnion> y = y"

definition less_rec_mode :: "rec_mode \<Rightarrow> rec_mode \<Rightarrow> bool" where
  "less_rec_mode x y \<longleftrightarrow> x \<le> y \<and> x \<noteq> y"

text \<open>The mode of a reference through another: of a predicate in a formula that is used with the
  first mode where the second is.\<close>

fun times_rec_mode where
  "RUnused * _ = RUnused"
| "_ * RUnused = RUnused"
| "RAny * _ = RAny"
| "_ * RAny = RAny"
| "RPast * _ = RPast"
| "_ * RPast = RPast"
| "RPos * RPos = RPos"
| "RPos * RNeg = RNeg"
| "RNeg * RPos = RNeg"
| "RNeg * RNeg = RPos"
| "RNonFutu * _ = RNonFutu"
| "_ * RNonFutu = RNonFutu"

definition "0 = RUnused"
definition "1 = RPos"

instance proof
  fix x y z :: rec_mode
  have "x \<in> {RUnused, RPast, RPos, RNeg, RNonFutu, RAny}" for x
    by (cases x) simp_all
  then have UNIV_alt: "UNIV = \<dots>"
    by blast
  show "finite (UNIV :: rec_mode set)"
    unfolding UNIV_alt by blast
  show "(x < y) = (x \<le> y \<and> \<not> y \<le> x)"
    by (cases x; cases y) (simp_all add: less_rec_mode_def less_eq_rec_mode_def)
  show "x \<le> x"
    by (cases x) (simp_all add: less_eq_rec_mode_def)
  show "x \<le> y \<Longrightarrow> y \<le> z \<Longrightarrow> x \<le> z"
    by (cases x; cases y; cases z) (simp_all add: less_eq_rec_mode_def)
  show "x \<le> y \<Longrightarrow> y \<le> x \<Longrightarrow> x = y"
    by (cases x; cases y) (simp_all add: less_eq_rec_mode_def)
  show "x \<le> x \<squnion> y"
    by (cases x; cases y) (simp_all add: less_eq_rec_mode_def)
  show "y \<le> x \<squnion> y"
    by (cases x; cases y) (simp_all add: less_eq_rec_mode_def)
  show "y \<le> x \<Longrightarrow> z \<le> x \<Longrightarrow> y \<squnion> z \<le> x"
    by (cases x; cases y; cases z) (simp_all add: less_eq_rec_mode_def)
  show "\<bottom> \<le> x"
    by (cases x) (simp_all add: bot_rec_mode_def less_eq_rec_mode_def)
  show "(x * y) * z = x * (y * z)"
    by (cases x; cases y; cases z) simp_all
  show "1 * x = x"
    unfolding one_rec_mode_def by (cases x) simp_all
  show "x * 1 = x"
    unfolding one_rec_mode_def by (cases x) simp_all
  show "0 * x = 0"
    unfolding zero_rec_mode_def by simp
  show "x * 0 = 0"
    unfolding zero_rec_mode_def by (cases x) simp_all
qed

end

instantiation rec_mode :: Sup
begin

definition "\<Squnion> A = Finite_Set.fold (\<squnion>) RUnused A"

instance ..

end

lemma Sup_rec_mode_empty[simp]: "\<Squnion> {} = RUnused"
  by (simp add: Sup_rec_mode_def)

lemma Sup_rec_mode_insert[simp]: "\<Squnion>(insert (x::rec_mode) A) = x \<squnion> \<Squnion>A"
  by (simp add: Sup_rec_mode_def comp_fun_idem_on.fold_insert_idem[OF comp_fun_idem_sup[unfolded comp_fun_idem_def']])

lemma Sup_rec_mode_upper: "x \<in> A \<Longrightarrow> (x::rec_mode) \<le> \<Squnion>A"
  using finite[of A] by (induction A rule: finite_induct) (auto intro: le_supI2)

lemma rec_mode_le_simps[simp]:
  "RUnused \<le> x" "x \<le> RAny"
  "x \<le> RUnused \<longleftrightarrow> x = RUnused"
  "x \<le> RPast \<longleftrightarrow> x = RUnused \<or> x = RPast"
  "x \<le> RPos \<longleftrightarrow> x = RUnused \<or> x = RPast \<or> x = RPos"
  "x \<le> RNeg \<longleftrightarrow> x = RUnused \<or> x = RPast \<or> x = RNeg"
  "x \<le> RNonFutu \<longleftrightarrow> x \<noteq> RAny"
  by (cases x; simp add: less_eq_rec_mode_def)+

lemma sup_RUnused[simp]: "x \<squnion> RUnused = x" "RUnused \<squnion> x = x"
  by (simp_all flip: bot_rec_mode_def)

lemma mult_RUnused[simp]: "x * RUnused = RUnused"
  by (simp flip: zero_rec_mode_def)

lemma RPos_mult[simp]: "RPos * x = x" "x * RPos = x"
  by (simp_all flip: one_rec_mode_def)

lemma le_RNonFutu_mult: "x \<le> RNonFutu * x"
  by (cases x) simp_all

lemma le_RAny_mult: "x \<le> RAny * x"
  by (cases x) simp_all

subsection \<open>Meaning of the modes\<close>

text \<open>A mode relates two interpretations of the predicate, on the tuples @{term D}, at a time
  point: its premise says where they agree, or where one is included in the other, and its
  conclusion how the formula's satisfaction then differs.\<close>

type_synonym rpred = "Formula.env \<Rightarrow> nat \<Rightarrow> bool"

fun rec_pre :: "(Formula.env \<Rightarrow> bool) \<Rightarrow> rec_mode \<Rightarrow> nat \<Rightarrow> rpred \<Rightarrow> rpred \<Rightarrow> bool" where
  "rec_pre D RUnused i X Y = True"
| "rec_pre D RPast i X Y = (\<forall>u j. D u \<longrightarrow> j < i \<longrightarrow> X u j = Y u j)"
| "rec_pre D RPos i X Y = ((\<forall>u j. D u \<longrightarrow> j < i \<longrightarrow> X u j = Y u j) \<and> (\<forall>u. D u \<longrightarrow> X u i \<longrightarrow> Y u i))"
| "rec_pre D RNeg i X Y = ((\<forall>u j. D u \<longrightarrow> j < i \<longrightarrow> X u j = Y u j) \<and> (\<forall>u. D u \<longrightarrow> X u i \<longrightarrow> Y u i))"
| "rec_pre D RNonFutu i X Y = (\<forall>u j. D u \<longrightarrow> j \<le> i \<longrightarrow> X u j = Y u j)"
| "rec_pre D RAny i X Y = (\<forall>u j. D u \<longrightarrow> X u j = Y u j)"

fun rec_concl :: "rec_mode \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "rec_concl RPos a b = (a \<longrightarrow> b)"
| "rec_concl RNeg a b = (b \<longrightarrow> a)"
| "rec_concl _ a b = (a = b)"

definition rec_rel :: "(Formula.env \<Rightarrow> bool) \<Rightarrow> rec_mode \<Rightarrow> (rpred \<Rightarrow> rpred) \<Rightarrow> bool" where
  "rec_rel D a F \<longleftrightarrow> (\<forall>X Y v i. rec_pre D a i X Y \<longrightarrow> rec_concl a (F X v i) (F Y v i))"

lemma rec_relD: "rec_rel D a F \<Longrightarrow> rec_pre D a i X Y \<Longrightarrow> rec_concl a (F X v i) (F Y v i)"
  by (simp add: rec_rel_def)

lemma rec_relI: "(\<And>X Y v i. rec_pre D a i X Y \<Longrightarrow> rec_concl a (F X v i) (F Y v i)) \<Longrightarrow> rec_rel D a F"
  by (simp add: rec_rel_def)

text \<open>The modes other than the two polarities are symmetric.\<close>

definition rec_sym :: "rec_mode \<Rightarrow> bool" where
  "rec_sym a \<longleftrightarrow> a \<noteq> RPos \<and> a \<noteq> RNeg"

lemma rec_sym_simps[simp]: "rec_sym RUnused" "rec_sym RPast" "\<not> rec_sym RPos" "\<not> rec_sym RNeg"
  "rec_sym RNonFutu" "rec_sym RAny" "rec_sym (RNonFutu * a)" "rec_sym (RAny * a)" "rec_sym (RPast * a)"
  by (cases a; simp add: rec_sym_def)+

lemma rec_concl_sym[simp]: "rec_sym a \<Longrightarrow> rec_concl a p q \<longleftrightarrow> p = q"
  by (cases a) (simp_all add: rec_sym_def)

lemma rec_concl_refl[simp]: "rec_concl a p p"
  by (cases a) simp_all

lemma rec_concl_trans: "rec_concl a p q \<Longrightarrow> rec_concl a q r \<Longrightarrow> rec_concl a p r"
  by (cases a) simp_all

lemma rec_concl_antisym: "rec_concl a p q \<Longrightarrow> rec_concl a q p \<Longrightarrow> p = q"
  by (cases a) auto

lemma rec_pre_refl[simp]: "rec_pre D a i X X"
  by (cases a) simp_all

lemma rec_pre_sym: "rec_sym a \<Longrightarrow> rec_pre D a i X Y \<Longrightarrow> rec_pre D a i Y X"
  by (cases a) (simp_all add: rec_sym_def)

lemma rec_pre_mono: "a \<le> b \<Longrightarrow> rec_pre D b i X Y \<Longrightarrow> rec_pre D a i X Y"
  by (cases a; cases b) (auto simp: less_eq_rec_mode_def)

lemma rec_pre_earlier: "rec_pre D a i X Y \<Longrightarrow> j < i \<Longrightarrow> rec_pre D a j X Y \<and> rec_pre D a j Y X"
  by (cases a) auto

lemma rec_pre_sym_earlier: "rec_sym a \<Longrightarrow> rec_pre D a i X Y \<Longrightarrow> j \<le> i \<Longrightarrow> rec_pre D a j X Y"
  by (cases a) (auto simp: rec_sym_def)

lemma rec_pre_RAny_mult: "rec_pre D (RAny * a) i X Y \<Longrightarrow> rec_pre D (RAny * a) j X Y"
  by (cases a) auto

lemma rec_concl_mono: "a \<le> b \<Longrightarrow> \<not> rec_sym b \<Longrightarrow> rec_concl a p q \<Longrightarrow> rec_concl b p q"
  by (cases a; cases b) (auto simp: less_eq_rec_mode_def)

lemma rec_rel_mono:
  assumes "a \<le> b" and F: "rec_rel D a F"
  shows "rec_rel D b F"
proof (rule rec_relI)
  fix X Y v i
  assume pre: "rec_pre D b i X Y"
  show "rec_concl b (F X v i) (F Y v i)"
  proof (cases "rec_sym b")
    case True
    have "rec_concl a (F X v i) (F Y v i)" "rec_concl a (F Y v i) (F X v i)"
      using rec_relD[OF F rec_pre_mono[OF assms(1) pre]]
        rec_relD[OF F rec_pre_mono[OF assms(1) rec_pre_sym[OF True pre]]] by simp_all
    then show ?thesis
      using True by (simp add: rec_concl_antisym)
  next
    case False
    then show ?thesis
      using rec_relD[OF F rec_pre_mono[OF assms(1) pre]] assms(1) by (rule rec_concl_mono[rotated])
  qed
qed

lemma rec_rel_symD: "rec_rel D a F \<Longrightarrow> a \<le> b \<Longrightarrow> rec_sym b \<Longrightarrow> rec_pre D b i X Y \<Longrightarrow> F X v i = F Y v i"
  using rec_relD[OF rec_rel_mono, of a b D F i X Y v] by simp

lemma rec_rel_const[simp]: "rec_rel D a (\<lambda>X. c)"
  by (simp add: rec_rel_def)

text \<open>Every function is of mode @{const RAny} in an interpretation on all tuples.\<close>

lemma rec_rel_RAny: "rec_rel (\<lambda>_. True) RAny F"
proof (rule rec_relI)
  fix X Y :: rpred and v i
  assume "rec_pre (\<lambda>_. True) RAny i X Y"
  then have "X = Y"
    by (auto intro!: ext)
  then show "rec_concl RAny (F X v i) (F Y v i)"
    by simp
qed

text \<open>Composition multiplies the modes.\<close>

lemma rec_rel_mult:
  assumes F: "rec_rel D' a F" and G: "rec_rel D b G"
  shows "rec_rel D (a * b) (\<lambda>X. F (G X))"
proof (rule rec_relI)
  fix X Y v i
  assume pre: "rec_pre D (a * b) i X Y"
  note G_un = rec_rel_symD[OF G, of RUnused]
  note G_past = rec_rel_symD[OF G, of RPast]
  note G_nf = rec_rel_symD[OF G, of RNonFutu]
  note G_any = rec_rel_symD[OF G, of RAny]
  note G_D = rec_relD[OF G]
  show "rec_concl (a * b) (F (G X) v i) (F (G Y) v i)"
  proof (cases "a = RUnused \<or> b = RUnused")
    case True
    then show ?thesis
    proof
      assume "a = RUnused"
      then show ?thesis
        using rec_relD[OF F, of i "G X" "G Y" v] by simp
    next
      assume b: "b = RUnused"
      then have "G X = G Y"
        using G_un[of _ X Y] by (auto intro!: ext)
      then show ?thesis
        by simp
    qed
  next
    case False
    consider (any) "a = RAny \<or> b = RAny" | (past) "a \<noteq> RAny" "b \<noteq> RAny" "a = RPast \<or> b = RPast"
      | (nf) "a = RNonFutu \<or> b = RNonFutu" "a \<noteq> RAny" "b \<noteq> RAny" "a \<noteq> RPast" "b \<noteq> RPast"
      | (pol) "a = RPos \<or> a = RNeg" "b = RPos \<or> b = RNeg"
      using False by (cases a; cases b) auto
    then show ?thesis
    proof cases
      case any
      then have ab: "a * b = RAny"
        using False by (cases a; cases b) auto
      have "G X u j = G Y u j" for u j
        using pre G_any[of j X Y u] unfolding ab by auto
      then have "G X = G Y"
        by (auto intro!: ext)
      then show ?thesis
        by simp
    next
      case past
      then have ab: "a * b = RPast"
        using False by (cases a; cases b) auto
      have eq: "G X u j = G Y u j" if "j < i" for u j
        using pre G_nf[of j X Y u] past(2) that unfolding ab by auto
      show ?thesis
      proof (cases "a = RPast")
        case True
        then show ?thesis
          using rec_relD[OF F, of i "G X" "G Y" v] eq unfolding ab by simp
      next
        case False
        with past have b: "b = RPast"
          by simp
        have pre': "rec_pre D RPast i X Y"
          using pre unfolding ab .
        have "G X u j = G Y u j" if "j \<le> i" for u j
          using pre' G_past[of j X Y u] that unfolding b by auto
        then have P: "rec_pre D' RNonFutu i (G X) (G Y)"
          by simp
        show ?thesis
          using rec_rel_symD[OF F _ _ P, of v] past(1) unfolding ab by simp
      qed
    next
      case nf
      with False have ab: "a * b = RNonFutu"
        by (cases a; cases b) auto
      have "G X u j = G Y u j" if "j \<le> i" for u j
        using pre G_nf[of j X Y u] nf(3) that unfolding ab by auto
      then have P: "rec_pre D' RNonFutu i (G X) (G Y)"
        by simp
      show ?thesis
        using rec_rel_symD[OF F _ _ P, of v] nf(2) unfolding ab by simp
    next
      case pol
      have "rec_pre D RPast i X Y"
        using pol pre by (elim disjE) auto
      moreover have "b \<le> RNonFutu"
        using pol(2) by auto
      ultimately have eq: "G X u j = G Y u j" if "j < i" for u j
        using G_nf[of j X Y u] that by auto
      from pol(2) show ?thesis
      proof
        assume b: "b = RPos"
        have "G X u i \<longrightarrow> G Y u i" for u
          using pre G_D[of i X Y u] pol(1) unfolding b by auto
        with eq have "rec_pre D' a i (G X) (G Y)"
          using pol(1) by auto
        then show ?thesis
          using rec_relD[OF F] by (simp add: b)
      next
        assume b: "b = RNeg"
        have pre': "rec_pre D RNeg i X Y"
          using pre pol(1) unfolding b by auto
        have "G Y u i \<longrightarrow> G X u i" for u
          using G_D[of i X Y u] pre' unfolding b by auto
        with eq have "rec_pre D' a i (G Y) (G X)"
          using pol(1) by auto
        then show ?thesis
          using rec_relD[OF F, of i "G Y" "G X" v] pol(1) by (auto simp: b)
      qed
    qed
  qed
qed

text \<open>A function of two interpretations, applied to the same one.\<close>

lemma rec_rel_comb:
  assumes "\<And>Y. rec_rel D a (\<lambda>X. H X Y)" and "\<And>X. rec_rel D a (\<lambda>Y. H X Y)"
  shows "rec_rel D a (\<lambda>X. H X X)"
proof (rule rec_relI)
  fix X Y v i
  assume "rec_pre D a i X Y"
  then show "rec_concl a (H X X v i) (H Y Y v i)"
    using rec_relD[OF assms(1), of i X Y X v] rec_relD[OF assms(2), of i X Y Y v]
    by (blast intro: rec_concl_trans)
qed

lemma rec_rel_mult2:
  assumes T1: "\<And>B. rec_rel D1 a (\<lambda>A. T A B)" and T2: "\<And>A. rec_rel D2 b (\<lambda>B. T A B)"
    and F: "rec_rel D c F" and G: "rec_rel D d G"
  shows "rec_rel D (a * c \<squnion> b * d) (\<lambda>X. T (F X) (G X))"
proof (rule rec_rel_comb[where H = "\<lambda>X Y. T (F X) (G Y)"])
  show "rec_rel D (a * c \<squnion> b * d) (\<lambda>X. T (F X) (G Y))" for Y
    by (rule rec_rel_mono[OF _ rec_rel_mult[OF T1 F]]) simp
  show "rec_rel D (a * c \<squnion> b * d) (\<lambda>Y. T (F X) (G Y))" for X
    by (rule rec_rel_mono[OF _ rec_rel_mult[OF T2 G]]) simp
qed

lemma rec_rel_Ball:
  assumes "\<And>k. k \<in> K \<Longrightarrow> rec_rel D a (F k)"
  shows "rec_rel D a (\<lambda>X v i. \<forall>k\<in>K. F k X v i)"
proof (rule rec_relI)
  fix X Y v i
  assume "rec_pre D a i X Y"
  then have "rec_concl a (F k X v i) (F k Y v i)" if "k \<in> K" for k
    using rec_relD[OF assms[OF that]] by blast
  then show "rec_concl a (\<forall>k\<in>K. F k X v i) (\<forall>k\<in>K. F k Y v i)"
    by (cases a) auto
qed

lemma rec_rel_conj:
  assumes "rec_rel D a F" and "rec_rel D b G"
  shows "rec_rel D (a \<squnion> b) (\<lambda>X v i. F X v i \<and> G X v i)"
proof -
  have "rec_rel (\<lambda>_. True) RPos (\<lambda>A v i. A v i \<and> B v i)" "rec_rel (\<lambda>_. True) RPos (\<lambda>B v i. A v i \<and> B v i)"
    for A B :: rpred
    by (auto simp: rec_rel_def)
  from rec_rel_mult2[where T = "\<lambda>A B v i. A v i \<and> B v i", OF this assms] show ?thesis
    by simp
qed

subsection \<open>Recursive definitions\<close>

text \<open>A definition by recursion on the earlier time points depends on another predicate as its
  body does.\<close>

lemma rec_rel_letpast:
  assumes B: "\<And>Z. rec_rel D a (\<lambda>X. B X Z)"
  shows "rec_rel D a (\<lambda>X. letpast_sat (B X))"
proof -
  have "rec_concl a (letpast_sat (B X) v i) (letpast_sat (B Y) v i)" if "rec_pre D a i X Y" for X Y v i
    using that
  proof (induction i arbitrary: X Y v rule: less_induct)
    case (less i)
    have "letpast_sat (B X) w j = letpast_sat (B Y) w j" if "j < i" for w j
    proof -
      have pre: "rec_pre D a j X Y" "rec_pre D a j Y X"
        using rec_pre_earlier[OF less.prems that] by simp_all
      show ?thesis
        by (rule rec_concl_antisym[OF less.IH[OF that pre(1)] less.IH[OF that pre(2)]])
    qed
    then have "(\<lambda>w j. j < i \<and> letpast_sat (B X) w j) = (\<lambda>w j. j < i \<and> letpast_sat (B Y) w j)"
      by (auto intro!: ext)
    then show ?case
      using rec_relD[OF B less.prems, of "\<lambda>w j. j < i \<and> letpast_sat (B Y) w j" v]
      by (subst (1 2) letpast_sat.simps) simp
  qed
  then show ?thesis
    by (rule rec_relI)
qed

text \<open>A recursive definition depends on another predicate as its body does.\<close>

lemma rec_rel_letrec:
  assumes B: "\<And>Z. rec_rel D a (\<lambda>X. B X Z)"
  shows "rec_rel D a (\<lambda>X. letrec_sat n (B X))"
proof -
  let ?g = "\<lambda>X i S. {w. length w = n \<and> B X (\<lambda>u k. if k < i then letrec_sat n (B X) u k else u \<in> S) w i}"
  have "rec_concl a (letrec_sat n (B X) v i) (letrec_sat n (B Y) v i)" if "rec_pre D a i X Y" for X Y v i
    using that
  proof (induction i arbitrary: X Y v rule: less_induct)
    case (less i)
    have "letrec_sat n (B X) w j = letrec_sat n (B Y) w j" if "j < i" for w j
    proof -
      have pre: "rec_pre D a j X Y" "rec_pre D a j Y X"
        using rec_pre_earlier[OF less.prems that] by simp_all
      show ?thesis
        by (rule rec_concl_antisym[OF less.IH[OF that pre(1)] less.IH[OF that pre(2)]])
    qed
    then have Z: "(\<lambda>u k. if k < i then letrec_sat n (B X) u k else u \<in> S) =
        (\<lambda>u k. if k < i then letrec_sat n (B Y) u k else u \<in> S)" for S
      by (auto intro!: ext)
    have step: "rec_concl a (w \<in> ?g X i S) (w \<in> ?g Y i S)" for w S
      using rec_relD[OF B less.prems, of "\<lambda>u k. if k < i then letrec_sat n (B Y) u k else u \<in> S" w]
      unfolding Z[of S] by (cases a) auto
    show ?case
    proof (cases "rec_sym a")
      case True
      then have "?g X i = ?g Y i"
        using step by (auto intro!: ext)
      then show ?thesis
        using True unfolding letrec_sat.simps[of n "B X" v i] letrec_sat.simps[of n "B Y" v i]
        by simp
    next
      case False
      then consider "a = RPos" | "a = RNeg"
        by (auto simp: rec_sym_def)
      then show ?thesis
      proof cases
        case 1
        have "?g X i S \<subseteq> ?g Y i S" for S
          using step[of _ S] unfolding 1 rec_concl.simps by blast
        then have "lfp (?g X i) \<subseteq> lfp (?g Y i)"
          by (rule lfp_mono)
        then show ?thesis
          unfolding 1 letrec_sat.simps[of n "B X" v i] letrec_sat.simps[of n "B Y" v i]
            rec_concl.simps by blast
      next
        case 2
        have "?g Y i S \<subseteq> ?g X i S" for S
          using step[of _ S] unfolding 2 rec_concl.simps by blast
        then have "lfp (?g Y i) \<subseteq> lfp (?g X i)"
          by (rule lfp_mono)
        then show ?thesis
          unfolding 2 letrec_sat.simps[of n "B X" v i] letrec_sat.simps[of n "B Y" v i]
            rec_concl.simps by blast
      qed
    qed
  qed
  then show ?thesis
    by (rule rec_relI)
qed

text \<open>It depends on the definition up to the current time point only, and its tuples have the
  predicate's arity.\<close>

lemma V_subst_letrec_sat:
  assumes eq: "\<And>X v j. j \<le> i \<Longrightarrow> f X v j = g X v j"
  shows "letrec_sat n f v i = letrec_sat n g v i"
proof -
  have "letrec_sat n f w j = letrec_sat n g w j" if "j \<le> i" for w j
    using that
  proof (induction j arbitrary: w rule: less_induct)
    case (less j)
    have Z: "(\<lambda>u k. if k < j then letrec_sat n f u k else u \<in> S) =
        (\<lambda>u k. if k < j then letrec_sat n g u k else u \<in> S)" for S
      using less by (auto intro!: ext)
    show ?case
      unfolding letrec_sat.simps[of n f w j] letrec_sat.simps[of n g w j] Z
      by (simp add: eq[OF less.prems])
  qed
  then show ?thesis
    by simp
qed

lemma letrec_sat_length: "letrec_sat n F v i \<Longrightarrow> length v = n"
proof -
  let ?g = "\<lambda>S. {w. length w = n \<and> F (\<lambda>u k. if k < i then letrec_sat n F u k else u \<in> S) w i}"
  have "lfp ?g \<subseteq> {w. length w = n}"
    by (rule lfp_lowerbound) auto
  then show "letrec_sat n F v i \<Longrightarrow> length v = n"
    unfolding letrec_sat.simps[of n F v i] by auto
qed

text \<open>Least fixpoints of functions that agree on a set agree on it.\<close>

lemma lfp_cong_on:
  fixes g g' :: "'a set \<Rightarrow> 'a set"
  assumes K: "\<And>A A' x. A \<inter> R = A' \<inter> R \<Longrightarrow> x \<in> R \<Longrightarrow> x \<in> g A \<longleftrightarrow> x \<in> g' A'"
  shows "lfp g \<inter> R = lfp g' \<inter> R"
proof -
  have "lfp g \<inter> R \<subseteq> lfp g'"
    if K: "\<And>A A' x. A \<inter> R = A' \<inter> R \<Longrightarrow> x \<in> R \<Longrightarrow> x \<in> g A \<longleftrightarrow> x \<in> g' A'" for g g' :: "'a set \<Rightarrow> 'a set"
  proof (rule subsetI)
    fix w
    assume w: "w \<in> lfp g \<inter> R"
    have "w \<in> u'" if u': "g' u' \<subseteq> u'" for u'
    proof -
      let ?u = "(u' \<inter> R) \<union> (- R)"
      have "g ?u \<subseteq> ?u"
        using K[of ?u u'] u' by auto
      then have "lfp g \<subseteq> ?u"
        by (rule lfp_lowerbound)
      with w show ?thesis
        by auto
    qed
    then show "w \<in> lfp g'"
      unfolding lfp_def by auto
  qed
  from this[of g g', OF K] this[of g' g, OF K[symmetric]] show ?thesis
    by auto
qed

text \<open>If the body is of mode @{const RPos} in the defined predicate, the definition is the least
  fixpoint of the body in the lexicographic order on time, which then exists.\<close>

lemma stratified_mono_letrec:
  assumes "rec_rel (\<lambda>u. length u = n) RPos F"
  shows "stratified_mono (\<le>) (<) (\<lambda>x j. {w. length w = n \<and> F (\<lambda>u k. u \<in> x k) w j})"
proof (rule stratified_mono_weakestI, rule subsetI)
  fix x y :: "nat \<Rightarrow> Formula.env set" and i w
  assume eq: "\<And>j. j < i \<Longrightarrow> x j = y j" and le: "x i \<le> y i"
    and w: "w \<in> {w. length w = n \<and> F (\<lambda>u k. u \<in> x k) w i}"
  have "rec_pre (\<lambda>u. length u = n) RPos i (\<lambda>u k. u \<in> x k) (\<lambda>u k. u \<in> y k)"
    using eq le by auto
  from rec_relD[OF assms this, of w] w show "w \<in> {w. length w = n \<and> F (\<lambda>u k. u \<in> y k) w i}"
    by simp
qed

theorem letrec_sat_llfp:
  assumes "rec_rel (\<lambda>u. length u = n) RPos F"
  shows "letrec_sat n F v i \<longleftrightarrow> v \<in> llfp (\<lambda>x j. {w. length w = n \<and> F (\<lambda>u k. u \<in> x k) w j}) i"
proof (induction i arbitrary: v rule: less_induct)
  case (less i)
  let ?f = "\<lambda>x j. {w. length w = n \<and> F (\<lambda>u k. u \<in> x k) w j}"
  have "(\<lambda>u k. u \<in> (if k < i then llfp ?f k else S)) =
    (\<lambda>u k. if k < i then letrec_sat n F u k else u \<in> S)" for S
    using less by (auto intro!: ext)
  then have "?f (\<lambda>k. if k < i then llfp ?f k else S) i =
    {w. length w = n \<and> F (\<lambda>u k. if k < i then letrec_sat n F u k else u \<in> S) w i}" for S
    by (simp only:)
  then have "lfp (\<lambda>S. ?f (\<lambda>k. if k < i then llfp ?f k else S) i) =
    lfp (\<lambda>S. {w. length w = n \<and> F (\<lambda>u k. if k < i then letrec_sat n F u k else u \<in> S) w i})"
    by (simp only:)
  then show ?case
    unfolding letrec_sat.simps[of n F v i] llfp_pointwise[OF stratified_mono_letrec[OF assms], of i]
    by (simp only:)
qed

text \<open>The fixpoint equation.\<close>

theorem letrec_sat_unfold:
  assumes "rec_rel (\<lambda>u. length u = n) RPos F"
  shows "letrec_sat n F v i \<longleftrightarrow> length v = n \<and> F (letrec_sat n F) v i"
proof -
  let ?f = "\<lambda>x j. {w. length w = n \<and> F (\<lambda>u k. u \<in> x k) w j}"
  interpret stratified_mono "(\<le>)" "(<)" ?f
    by (rule stratified_mono_letrec[OF assms])
  have "llfp ?f i = ?f (llfp ?f) i"
    by (subst weakest_lex_structure.llfp_fixpoint[OF f_has_least_fixpoint, symmetric]) (rule refl)
  moreover have "(\<lambda>u k. u \<in> llfp ?f k) = letrec_sat n F"
    by (auto intro!: ext simp: letrec_sat_llfp[OF assms])
  ultimately show ?thesis
    unfolding letrec_sat_llfp[OF assms, of v i] by simp
qed

text \<open>It is the least such predicate.\<close>

theorem letrec_sat_least:
  assumes F: "rec_rel (\<lambda>u. length u = n) RPos F"
    and Q: "\<And>v i. length v = n \<Longrightarrow> F Q v i \<Longrightarrow> Q v i"
    and earlier: "\<And>v j. j < i \<Longrightarrow> length v = n \<Longrightarrow> Q v j = letrec_sat n F v j"
    and sat: "letrec_sat n F v i"
  shows "Q v i"
proof -
  let ?g = "\<lambda>S. {w. length w = n \<and> F (\<lambda>u k. if k < i then letrec_sat n F u k else u \<in> S) w i}"
  have "?g {w. length w = n \<and> Q w i} \<subseteq> {w. length w = n \<and> Q w i}"
  proof (rule subsetI)
    fix w
    let ?Z = "\<lambda>u k. if k < i then letrec_sat n F u k else u \<in> {w. length w = n \<and> Q w i}"
    assume "w \<in> ?g {w. length w = n \<and> Q w i}"
    then have w: "length w = n" "F ?Z w i"
      by simp_all
    have "rec_pre (\<lambda>u. length u = n) RPos i ?Z Q"
      using earlier by auto
    from rec_relD[OF F this, of w] w(2) have "F Q w i"
      by simp
    then show "w \<in> {w. length w = n \<and> Q w i}"
      using w(1) by (simp add: Q)
  qed
  then have "lfp ?g \<subseteq> {w. length w = n \<and> Q w i}"
    by (rule lfp_lowerbound)
  then show ?thesis
    using sat[unfolded letrec_sat.simps[of n F v i]] by auto
qed

text \<open>If the body refers to the defined predicate at earlier time points only, the definition is
  the one by recursion on the earlier time points.\<close>

theorem letrec_sat_letpast_sat:
  assumes F: "rec_rel (\<lambda>u. length u = n) RPast F"
  shows "letrec_sat n F v i \<longleftrightarrow> length v = n \<and> letpast_sat F v i"
proof (induction i arbitrary: v rule: less_induct)
  case (less i)
  have P: "rec_rel (\<lambda>u. length u = n) RPos F"
    by (rule rec_rel_mono[OF _ F]) simp
  have "rec_pre (\<lambda>u. length u = n) RPast i (letrec_sat n F) (\<lambda>w j. j < i \<and> letpast_sat F w j)"
    using less.IH by auto
  from rec_relD[OF F this, of v] show ?case
    by (subst letrec_sat_unfold[OF P], subst letpast_sat.simps) simp
qed

subsection \<open>Analysis of formulas\<close>

text \<open>The mode in which a formula refers to a predicate.  A bound predicate's definition counts
  with the mode in which the body uses it.  The references through aggregations, the freeze
  operator and regular expressions lose their polarity.\<close>

fun safe_letrec :: "Formula.name \<times> nat \<Rightarrow> 't Formula.formula \<Rightarrow> rec_mode" where
  "safe_letrec p (Formula.Pred e ts) = (if p = (e, length ts) then RPos else RUnused)"
| "safe_letrec p (Formula.Let e \<phi> \<psi>) =
    (safe_letrec (e, Formula.nfv \<phi>) \<psi> * safe_letrec p \<phi>) \<squnion>
    (if p = (e, Formula.nfv \<phi>) then RUnused else safe_letrec p \<psi>)"
| "safe_letrec p (Formula.Frz e \<phi> \<psi>) =
    (if safe_letrec (e, Formula.nfv \<phi>) \<psi> = RUnused then RUnused else RNonFutu * safe_letrec p \<phi>) \<squnion>
    (if p = (e, Formula.nfv \<phi>) then RUnused else safe_letrec p \<psi>)"
| "safe_letrec p (Formula.LetPast e \<phi> \<psi>) =
    (if p = (e, Formula.nfv \<phi>) then RUnused else
      (safe_letrec (e, Formula.nfv \<phi>) \<psi> * safe_letrec p \<phi>) \<squnion> safe_letrec p \<psi>)"
| "safe_letrec p (Formula.LetRec e \<gamma> \<phi> \<psi>) =
    (if p = (e, Formula.nfv \<gamma>) then RUnused else
      (safe_letrec (e, Formula.nfv \<gamma>) \<psi> * (safe_letrec p \<gamma> \<squnion> safe_letrec p \<phi>)) \<squnion> safe_letrec p \<psi>)"
| "safe_letrec p (Formula.Eq t1 t2) = RUnused"
| "safe_letrec p (Formula.Less t1 t2) = RUnused"
| "safe_letrec p (Formula.LessEq t1 t2) = RUnused"
| "safe_letrec p (Formula.Neg \<phi>) = RNeg * safe_letrec p \<phi>"
| "safe_letrec p (Formula.Or \<phi> \<psi>) = safe_letrec p \<phi> \<squnion> safe_letrec p \<psi>"
| "safe_letrec p (Formula.And \<phi> \<psi>) = safe_letrec p \<phi> \<squnion> safe_letrec p \<psi>"
| "safe_letrec p (Formula.Ands l) = \<Squnion>(safe_letrec p ` set l)"
| "safe_letrec p (Formula.Exists t \<phi>) = safe_letrec p \<phi>"
| "safe_letrec p (Formula.Agg y \<omega> tys f \<phi>) = RNonFutu * safe_letrec p \<phi>"
| "safe_letrec p (Formula.Prev I \<phi>) = RPast * safe_letrec p \<phi>"
| "safe_letrec p (Formula.Next I \<phi>) = RAny * safe_letrec p \<phi>"
| "safe_letrec p (Formula.Since \<phi> I \<psi>) = safe_letrec p \<phi> \<squnion>
    (if memL I 0 then RPos else RPast) * safe_letrec p \<psi>"
| "safe_letrec p (Formula.Until \<phi> I \<psi>) = RAny * safe_letrec p \<phi> \<squnion> RAny * safe_letrec p \<psi>"
| "safe_letrec p (Formula.Trigger \<phi> I \<psi>) = safe_letrec p \<phi> \<squnion> safe_letrec p \<psi>"
| "safe_letrec p (Formula.Release \<phi> I \<psi>) = RAny * safe_letrec p \<phi> \<squnion> RAny * safe_letrec p \<psi>"
| "safe_letrec p (Formula.MatchP I r) = RNonFutu * \<Squnion>(safe_letrec p ` Regex.atms r)"
| "safe_letrec p (Formula.MatchF I r) = RAny * \<Squnion>(safe_letrec p ` Regex.atms r)"
| "safe_letrec p (Formula.TP t) = RUnused"
| "safe_letrec p (Formula.TS t) = RUnused"

text \<open>A formula refers to the predicates that occur in it.\<close>

lemma sup_eq_RUnused_iff: "(x::rec_mode) \<squnion> y = RUnused \<longleftrightarrow> x = RUnused \<and> y = RUnused"
  by (cases x; cases y) simp_all

lemma mult_eq_RUnused_iff: "(x::rec_mode) * y = RUnused \<longleftrightarrow> x = RUnused \<or> y = RUnused"
  by (cases x; cases y) simp_all

lemma Sup_eq_RUnused_iff: "\<Squnion>A = RUnused \<longleftrightarrow> (\<forall>x \<in> A. x = (RUnused :: rec_mode))"
  using finite[of A] by (induction A rule: finite_induct) (auto simp: sup_eq_RUnused_iff)

lemma Sup_rec_mode_union: "\<Squnion>((A::rec_mode set) \<union> B) = \<Squnion>A \<squnion> \<Squnion>B"
  using finite[of A] by (induction A rule: finite_induct) (simp_all add: sup_assoc)

lemma Sup_rec_mode_least: "(\<And>x. x \<in> A \<Longrightarrow> x \<le> (z::rec_mode)) \<Longrightarrow> \<Squnion>A \<le> z"
  using finite[of A] by (induction A rule: finite_induct) simp_all

lemma mult_rec_mode_mono: "(a::rec_mode) \<le> b \<Longrightarrow> c \<le> d \<Longrightarrow> a * c \<le> b * d"
  by (cases a; cases b; cases c; cases d) (simp_all add: less_eq_rec_mode_def)

lemma safe_letrec_RUnused_iff: "safe_letrec p \<phi> = RUnused \<longleftrightarrow> \<not> Formula.contains_pred p \<phi>"
  by (induction p \<phi> rule: Formula.contains_pred.induct)
    (auto simp: sup_eq_RUnused_iff mult_eq_RUnused_iff Sup_eq_RUnused_iff split: if_splits)

text \<open>A formula with a bound predicate refers to another predicate through the bound one's
  definition and directly.\<close>

lemma rec_rel_bind:
  assumes L: "rec_rel D b L" and T1: "\<And>X'. rec_rel Dq m (\<lambda>A. T A X')" and T2: "\<And>A. rec_rel D c (\<lambda>X'. T A X')"
  shows "rec_rel D (m * b \<squnion> c) (\<lambda>X. T (L X) X)"
proof (rule rec_rel_comb[where H = "\<lambda>X X'. T (L X) X'"])
  show "rec_rel D (m * b \<squnion> c) (\<lambda>X. T (L X) X')" for X'
    by (rule rec_rel_mono[OF _ rec_rel_mult[OF T1 L]]) simp
  show "rec_rel D (m * b \<squnion> c) (\<lambda>X'. T (L X) X')" for X
    by (rule rec_rel_mono[OF _ T2]) simp
qed

context
  fixes \<sigma> :: Formula.trace and \<psi> :: "ty Formula.formula"
  assumes IH: "\<And>p V. rec_rel (\<lambda>u. length u = snd p) (safe_letrec p \<psi>) (\<lambda>X v i. Formula.sat \<sigma> (V(p \<mapsto> X)) v i \<psi>)"
begin

lemma rec_rel_body_bound:
  "rec_rel (\<lambda>u. length u = snd q) (safe_letrec q \<psi>) (\<lambda>A v i. Formula.sat \<sigma> (V(p \<mapsto> X', q \<mapsto> A)) v i \<psi>)"
  by (rule IH)

lemma rec_rel_body_free:
  "rec_rel (\<lambda>u. length u = snd p) (if p = q then RUnused else safe_letrec p \<psi>)
    (\<lambda>X' v i. Formula.sat \<sigma> (V(p \<mapsto> X', q \<mapsto> A)) v i \<psi>)"
proof (cases "p = q")
  case False
  then show ?thesis
    using IH[of p "V(q \<mapsto> A)"] by (simp add: fun_upd_twist[of p q] del: fun_upd_apply)
qed (simp del: fun_upd_apply)

lemma rec_rel_binder:
  assumes "rec_rel (\<lambda>u. length u = snd p) b L"
  shows "rec_rel (\<lambda>u. length u = snd p) (safe_letrec q \<psi> * b \<squnion> (if p = q then RUnused else safe_letrec p \<psi>))
    (\<lambda>X v i. Formula.sat \<sigma> (V(p \<mapsto> X, q \<mapsto> L X)) v i \<psi>)"
  by (rule rec_rel_bind[where T = "\<lambda>A X' v i. Formula.sat \<sigma> (V(p \<mapsto> X', q \<mapsto> A)) v i \<psi>",
        OF assms rec_rel_body_bound rec_rel_body_free])

end

text \<open>The analysis is sound: a formula's satisfaction depends on the interpretation of a
  predicate, on the tuples of its arity, as its mode says.\<close>

theorem safe_letrec_rel:
  "rec_rel (\<lambda>u. length u = snd p) (safe_letrec p \<phi>) (\<lambda>X v i. Formula.sat \<sigma> (V(p \<mapsto> X)) v i \<phi>)"
  supply fun_upd_apply[simp del]
proof (induction \<phi> arbitrary: p V)
  case (Pred e ts)
  show ?case
    by (auto simp: rec_rel_def fun_upd_apply)
next
  case (Let e \<phi> \<psi>)
  show ?case
    using rec_rel_binder[OF Let.IH(2) Let.IH(1), where q = "(e, Formula.nfv \<phi>)" and V = V] by simp
next
  case (Frz e \<phi> \<psi>)
  let ?q = "(e, Formula.nfv \<phi>)" and ?D = "\<lambda>u. length u = snd p"
  let ?c1 = "if safe_letrec ?q \<psi> = RUnused then RUnused else RNonFutu * safe_letrec p \<phi>"
  let ?c2 = "if p = ?q then RUnused else safe_letrec p \<psi>"
  let ?H = "\<lambda>X X' v i. Formula.sat \<sigma> (V(p \<mapsto> X', ?q \<mapsto> \<lambda>w j. Formula.sat \<sigma> (V(p \<mapsto> X)) w i \<phi>)) v i \<psi>"
  have 1: "rec_rel ?D ?c1 (\<lambda>X. ?H X X')" for X'
  proof (cases "safe_letrec ?q \<psi> = RUnused")
    case True
    have "Formula.sat \<sigma> (V(p \<mapsto> X', ?q \<mapsto> A)) v i \<psi> = Formula.sat \<sigma> (V(p \<mapsto> X', ?q \<mapsto> A')) v i \<psi>" for A A' v i
      using rec_relD[OF rec_rel_body_bound[OF Frz.IH(2), where q = ?q and V = V and p = p and X' = X'], of i A A' v] True
      by simp
    then show ?thesis
      by (auto simp: rec_rel_def True)
  next
    case False
    show ?thesis
    proof (rule rec_relI)
      fix X Y v i
      assume pre: "rec_pre ?D ?c1 i X Y"
      have "Formula.sat \<sigma> (V(p \<mapsto> X)) w i \<phi> = Formula.sat \<sigma> (V(p \<mapsto> Y)) w i \<phi>" for w
        using rec_rel_symD[OF Frz.IH(1) le_RNonFutu_mult, of p i X Y V w] pre False by simp
      then show "rec_concl ?c1 (?H X X' v i) (?H Y X' v i)"
        by simp
    qed
  qed
  have 2: "rec_rel ?D ?c2 (\<lambda>X'. ?H X X')" for X
  proof (rule rec_relI)
    fix X' Y' v i
    assume "rec_pre ?D ?c2 i X' Y'"
    then show "rec_concl ?c2 (?H X X' v i) (?H X Y' v i)"
      by (rule rec_relD[OF rec_rel_body_free[OF Frz.IH(2)]])
  qed
  have "rec_rel ?D (?c1 \<squnion> ?c2) (\<lambda>X. ?H X X)"
    by (rule rec_rel_comb[where H = ?H]; rule rec_rel_mono[OF _ 1] rec_rel_mono[OF _ 2]) simp_all
  then show ?case
    by simp
next
  case (LetPast e \<phi> \<psi>)
  let ?q = "(e, Formula.nfv \<phi>)" and ?D = "\<lambda>u. length u = snd p"
  show ?case
  proof (cases "p = ?q")
    case False
    let ?B = "\<lambda>X Z u k. Formula.sat \<sigma> (V(p \<mapsto> X, ?q \<mapsto> Z)) u k \<phi>"
    have "rec_rel ?D (safe_letrec p \<phi>) (\<lambda>X. ?B X Z)" for Z
      using LetPast.IH(1)[of p "V(?q \<mapsto> Z)"] False by (simp add: fun_upd_twist[of p ?q])
    then have "rec_rel ?D (safe_letrec p \<phi>) (\<lambda>X. letpast_sat (?B X))"
      by (rule rec_rel_letpast)
    from rec_rel_binder[OF LetPast.IH(2) this, where q = ?q and V = V] False show ?thesis
      by (simp add: Let_def)
  qed (simp add: Let_def)
next
  case (LetRec e \<gamma> \<phi> \<psi>)
  let ?q = "(e, Formula.nfv \<gamma>)" and ?D = "\<lambda>u. length u = snd p"
  show ?case
  proof (cases "p = ?q")
    case False
    let ?B = "\<lambda>X Z u k. Formula.sat \<sigma> (V(p \<mapsto> X, ?q \<mapsto> Z)) u k \<gamma> \<and> Formula.sat \<sigma> (V(p \<mapsto> X, ?q \<mapsto> Z)) u k \<phi>"
    have "rec_rel ?D (safe_letrec p \<gamma> \<squnion> safe_letrec p \<phi>) (\<lambda>X. ?B X Z)" for Z
      using rec_rel_conj[OF LetRec.IH(1)[of p "V(?q \<mapsto> Z)"] LetRec.IH(2)[of p "V(?q \<mapsto> Z)"]] False
      by (simp add: fun_upd_twist[of p ?q])
    then have "rec_rel ?D (safe_letrec p \<gamma> \<squnion> safe_letrec p \<phi>) (\<lambda>X. letrec_sat (Formula.nfv \<gamma>) (?B X))"
      by (rule rec_rel_letrec)
    from rec_rel_binder[OF LetRec.IH(3) this, where q = ?q and V = V] False show ?thesis
      by (simp add: Let_def)
  qed (simp add: Let_def)
next
  case (Neg \<phi>)
  have "rec_rel (\<lambda>_. True) RNeg (\<lambda>A v i. \<not> A v i)"
    by (auto simp: rec_rel_def)
  from rec_rel_mult[OF this Neg.IH] show ?case
    by simp
next
  case (Or \<phi> \<psi>)
  have "rec_rel (\<lambda>_. True) RPos (\<lambda>A v i. A v i \<or> B v i)" "rec_rel (\<lambda>_. True) RPos (\<lambda>B v i. A v i \<or> B v i)" for A B
    by (auto simp: rec_rel_def)
  from rec_rel_mult2[where T = "\<lambda>A B v i. A v i \<or> B v i", OF this Or.IH] show ?case
    by simp
next
  case (And \<phi> \<psi>)
  have "rec_rel (\<lambda>_. True) RPos (\<lambda>A v i. A v i \<and> B v i)" "rec_rel (\<lambda>_. True) RPos (\<lambda>B v i. A v i \<and> B v i)" for A B
    by (auto simp: rec_rel_def)
  from rec_rel_mult2[where T = "\<lambda>A B v i. A v i \<and> B v i", OF this And.IH] show ?case
    by simp
next
  case (Ands l)
  have "rec_rel (\<lambda>u. length u = snd p) (\<Squnion>(safe_letrec p ` set l)) (\<lambda>X v i. Formula.sat \<sigma> (V(p \<mapsto> X)) v i \<phi>)"
    if "\<phi> \<in> set l" for \<phi>
    using that by (intro rec_rel_mono[OF Sup_rec_mode_upper Ands.IH]) simp_all
  from rec_rel_Ball[of "set l", OF this] show ?case
    by simp
next
  case (Exists t \<phi>)
  have "rec_rel (\<lambda>_. True) RPos (\<lambda>A v i. \<exists>z. A (z # v) i)"
    by (auto simp: rec_rel_def)
  from rec_rel_mult[OF this Exists.IH] show ?case
    by simp
next
  case (Agg y \<omega> tys f \<phi>)
  let ?T = "\<lambda>A v i. let M = {(x, ecard Zs) | x Zs. Zs = {zs. length zs = length tys \<and> A (zs @ v) i \<and>
      Formula.eval_trm (zs @ v) f = x} \<and> Zs \<noteq> {}}
    in (M = {} \<longrightarrow> Formula.fv \<phi> \<subseteq> {0..<length tys}) \<and> v ! y = eval_agg_op \<omega> M"
  have "rec_rel (\<lambda>_. True) RNonFutu ?T"
  proof (rule rec_relI)
    fix A A' :: rpred and v i
    assume "rec_pre (\<lambda>_. True) RNonFutu i A A'"
    then have "A u i = A' u i" for u
      by simp
    then show "rec_concl RNonFutu (?T A v i) (?T A' v i)"
      by simp
  qed
  from rec_rel_mult[OF this Agg.IH] show ?case
    by simp
next
  case (Prev I \<phi>)
  have "rec_rel (\<lambda>_. True) RPast (\<lambda>A v i. case i of 0 \<Rightarrow> False | Suc j \<Rightarrow> mem I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<and> A v j)"
    by (auto simp: rec_rel_def split: nat.splits)
  from rec_rel_mult[OF this Prev.IH] show ?case
    by simp
next
  case (Next I \<phi>)
  from rec_rel_mult[OF rec_rel_RAny[of "\<lambda>A v i. mem I (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) \<and> A v (Suc i)"] Next.IH] show ?case
    by simp
next
  case (Since \<phi> I \<psi>)
  let ?T = "\<lambda>A B v i. \<exists>j\<le>i. mem I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<and> B v j \<and> (\<forall>k \<in> {j <.. i}. A v k)"
  have 1: "rec_rel (\<lambda>_. True) RPos (\<lambda>A. ?T A B)" for B
  proof (rule rec_relI)
    fix A A' :: rpred and v i
    assume "rec_pre (\<lambda>_. True) RPos i A A'"
    then have le: "A u k \<longrightarrow> A' u k" if "k \<le> i" for u k
      using that by (cases "k = i") auto
    show "rec_concl RPos (?T A B v i) (?T A' B v i)"
      unfolding rec_concl.simps
    proof (rule impI)
      assume "?T A B v i"
      then obtain j where "j \<le> i" "mem I (\<tau> \<sigma> i - \<tau> \<sigma> j)" "B v j" "\<forall>k \<in> {j <.. i}. A v k"
        by blast
      then show "?T A' B v i"
        using le by (intro exI[of _ j]) auto
    qed
  qed
  have 2: "rec_rel (\<lambda>_. True) (if memL I 0 then RPos else RPast) (\<lambda>B. ?T A B)" for A
  proof (rule rec_relI)
    fix B B' :: rpred and v i
    assume pre: "rec_pre (\<lambda>_. True) (if memL I 0 then RPos else RPast) i B B'"
    show "rec_concl (if memL I 0 then RPos else RPast) (?T A B v i) (?T A B' v i)"
    proof (cases "memL I 0")
      case True
      with pre have le: "B u k \<longrightarrow> B' u k" if "k \<le> i" for u k
        using that by (cases "k = i") auto
      have "?T A B' v i" if "?T A B v i"
      proof -
        from that obtain j where "j \<le> i" "mem I (\<tau> \<sigma> i - \<tau> \<sigma> j)" "B v j" "\<forall>k \<in> {j <.. i}. A v k"
          by blast
        then show ?thesis
          using le by (intro exI[of _ j]) auto
      qed
      with True show ?thesis
        by simp
    next
      case False
      with pre have "B u k = B' u k" if "k < i" for u k
        using that by auto
      moreover have "j < i" if "j \<le> i" "mem I (\<tau> \<sigma> i - \<tau> \<sigma> j)" for j
        using that False by (cases "j = i") auto
      ultimately show ?thesis
        using False by auto
    qed
  qed
  from rec_rel_mult2[where T = ?T, OF 1 2 Since.IH] show ?case
    by simp
next
  case (Until \<phi> I \<psi>)
  from rec_rel_mult2[where T = "\<lambda>A B v i. \<exists>j\<ge>i. mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) \<and> B v j \<and> (\<forall>k \<in> {i ..< j}. A v k)",
      OF rec_rel_RAny rec_rel_RAny Until.IH] show ?case
    by simp
next
  case (Trigger \<phi> I \<psi>)
  let ?T = "\<lambda>A B v i. \<forall>j\<le>i. mem I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<longrightarrow> (B v j \<or> (\<exists>k \<in> {j <.. i}. A v k))"
  have "rec_rel (\<lambda>_. True) RPos (\<lambda>A. ?T A B)" "rec_rel (\<lambda>_. True) RPos (\<lambda>B. ?T A B)" for A B
  proof -
    show "rec_rel (\<lambda>_. True) RPos (\<lambda>A. ?T A B)"
    proof (rule rec_relI)
      fix A A' :: rpred and v i
      assume "rec_pre (\<lambda>_. True) RPos i A A'"
      then have le: "A u k \<longrightarrow> A' u k" if "k \<le> i" for u k
        using that by (cases "k = i") auto
      show "rec_concl RPos (?T A B v i) (?T A' B v i)"
        unfolding rec_concl.simps by (meson le greaterThanAtMost_iff)
    qed
    show "rec_rel (\<lambda>_. True) RPos (\<lambda>B. ?T A B)"
    proof (rule rec_relI)
      fix B B' :: rpred and v i
      assume "rec_pre (\<lambda>_. True) RPos i B B'"
      then have le: "B u k \<longrightarrow> B' u k" if "k \<le> i" for u k
        using that by (cases "k = i") auto
      show "rec_concl RPos (?T A B v i) (?T A B' v i)"
        unfolding rec_concl.simps by (meson le)
    qed
  qed
  from rec_rel_mult2[where T = ?T, OF this Trigger.IH] show ?case
    by simp
next
  case (Release \<phi> I \<psi>)
  from rec_rel_mult2[where T = "\<lambda>A B v i. \<forall>j\<ge>i. mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) \<longrightarrow> (B v j \<or> (\<exists>k \<in> {i ..< j}. A v k))",
      OF rec_rel_RAny rec_rel_RAny Release.IH] show ?case
    by simp
next
  case (MatchP I r)
  let ?c = "RNonFutu * \<Squnion>(safe_letrec p ` Regex.atms r)"
  show ?case
  proof (rule rec_relI)
    fix X Y v i
    assume "rec_pre (\<lambda>u. length u = snd p) (safe_letrec p (Formula.MatchP I r)) i X Y"
    then have pre: "rec_pre (\<lambda>u. length u = snd p) ?c i X Y"
      by simp
    have "Formula.sat \<sigma> (V(p \<mapsto> X)) v k z = Formula.sat \<sigma> (V(p \<mapsto> Y)) v k z"
      if "z \<in> Regex.atms r" "k \<le> i" for z k
      by (rule rec_rel_symD[OF MatchP.IH[OF that(1)] order_trans[OF Sup_rec_mode_upper le_RNonFutu_mult]
            _ rec_pre_sym_earlier[OF _ pre that(2)]]) (use that in simp_all)
    then have "Regex.match (Formula.sat \<sigma> (V(p \<mapsto> X)) v) r j i = Regex.match (Formula.sat \<sigma> (V(p \<mapsto> Y)) v) r j i" for j
      by (intro Regex.match_cong_strong) simp
    then show "rec_concl (safe_letrec p (Formula.MatchP I r))
      (Formula.sat \<sigma> (V(p \<mapsto> X)) v i (Formula.MatchP I r)) (Formula.sat \<sigma> (V(p \<mapsto> Y)) v i (Formula.MatchP I r))"
      by simp
  qed
next
  case (MatchF I r)
  let ?c = "RAny * \<Squnion>(safe_letrec p ` Regex.atms r)"
  show ?case
  proof (rule rec_relI)
    fix X Y v i
    assume "rec_pre (\<lambda>u. length u = snd p) (safe_letrec p (Formula.MatchF I r)) i X Y"
    then have pre: "rec_pre (\<lambda>u. length u = snd p) ?c k X Y" for k
      using rec_pre_RAny_mult[of _ _ i X Y k] by simp
    have "Formula.sat \<sigma> (V(p \<mapsto> X)) v k z = Formula.sat \<sigma> (V(p \<mapsto> Y)) v k z"
      if "z \<in> Regex.atms r" for z k
      by (rule rec_rel_symD[OF MatchF.IH[OF that] order_trans[OF Sup_rec_mode_upper le_RAny_mult] _ pre])
        (use that in simp_all)
    then have "Regex.match (Formula.sat \<sigma> (V(p \<mapsto> X)) v) r = Regex.match (Formula.sat \<sigma> (V(p \<mapsto> Y)) v) r"
      by (intro Regex.match_cong) simp_all
    then show "rec_concl (safe_letrec p (Formula.MatchF I r))
      (Formula.sat \<sigma> (V(p \<mapsto> X)) v i (Formula.MatchF I r)) (Formula.sat \<sigma> (V(p \<mapsto> Y)) v i (Formula.MatchF I r))"
      by simp
  qed
qed simp_all

subsection \<open>Meaning of recursive definitions\<close>

text \<open>If the guard and the body of @{term "Formula.LetRec p \<gamma> \<phi> \<psi>"} are of mode @{const RPos} in
  @{term p}, then @{term p} is interpreted in @{term \<psi>} by a predicate that satisfies its
  definition.\<close>

theorem letrec_sat_formula_unfold:
  fixes \<sigma> V p and \<gamma> \<phi> :: "ty Formula.formula"
  defines "q \<equiv> (p, Formula.nfv \<gamma>)"
  defines "P \<equiv> letrec_sat (Formula.nfv \<gamma>)
    (\<lambda>X u k. Formula.sat \<sigma> (V(q \<mapsto> X)) u k \<gamma> \<and> Formula.sat \<sigma> (V(q \<mapsto> X)) u k \<phi>)"
  assumes "safe_letrec q \<gamma> \<le> RPos" "safe_letrec q \<phi> \<le> RPos"
  shows "P v i \<longleftrightarrow> length v = Formula.nfv \<gamma> \<and>
    Formula.sat \<sigma> (V(q \<mapsto> P)) v i \<gamma> \<and> Formula.sat \<sigma> (V(q \<mapsto> P)) v i \<phi>"
proof -
  have "safe_letrec q (Formula.And \<gamma> \<phi>) \<le> RPos"
    using assms(3,4) by (simp del: rec_mode_le_simps)
  from letrec_sat_unfold[OF rec_rel_mono[OF this safe_letrec_rel[of q "Formula.And \<gamma> \<phi>" \<sigma> V]], of v i]
  show ?thesis
    by (simp add: P_def q_def)
qed

text \<open>A recursive definition that refers to the defined predicate at earlier time points only
  is the one of @{const Formula.LetPast}.\<close>

theorem sat_LetRec_LetPast:
  assumes "safe_letrec (p, Formula.nfv \<gamma>) \<gamma> \<le> RPast" "safe_letrec (p, Formula.nfv \<gamma>) \<phi> \<le> RPast"
    and "fv \<phi> \<subseteq> fv \<gamma>"
  shows "Formula.sat \<sigma> V v i (Formula.LetRec p \<gamma> \<phi> \<psi>) =
    Formula.sat \<sigma> V v i (Formula.LetPast p (Formula.And \<gamma> \<phi>) \<psi>)"
proof -
  let ?q = "(p, Formula.nfv \<gamma>)"
  let ?F = "\<lambda>X u k. Formula.sat \<sigma> (V(?q \<mapsto> X)) u k (Formula.And \<gamma> \<phi>)"
  have "Formula.nfv (Formula.And \<gamma> \<phi>) = Formula.nfv \<gamma>"
    using assms(3) by (simp add: Formula.nfv_def Un_absorb2)
  then have nfv: "max (Formula.nfv \<gamma>) (Formula.nfv \<phi>) = Formula.nfv \<gamma>"
    by simp
  have "safe_letrec ?q (Formula.And \<gamma> \<phi>) \<le> RPast"
    using assms(1,2) by (simp del: rec_mode_le_simps)
  from rec_rel_mono[OF this safe_letrec_rel[of ?q "Formula.And \<gamma> \<phi>" \<sigma> V]]
  have "rec_rel (\<lambda>u. length u = Formula.nfv \<gamma>) RPast ?F"
    by simp
  then have "letrec_sat (Formula.nfv \<gamma>) ?F u k = letpast_sat ?F u k" if "length u = Formula.nfv \<gamma>" for u k
    using that by (simp add: letrec_sat_letpast_sat)
  then have "rec_pre (\<lambda>u. length u = snd ?q) RAny i (letrec_sat (Formula.nfv \<gamma>) ?F) (letpast_sat ?F)"
    by simp
  from rec_rel_symD[OF safe_letrec_rel[of ?q \<psi> \<sigma> V] _ _ this, of v] show ?thesis
    by (simp add: Let_def nfv)
qed

subsection \<open>Finiteness\<close>

text \<open>A recursive definition whose body is bounded by a finite set, whatever the defined
  predicate is, defines a finite relation.\<close>

lemma finite_letrec_sat:
  assumes "\<And>Z. {v. length v = n \<and> F Z v i} \<subseteq> G" and "finite G"
  shows "finite {v. letrec_sat n F v i}"
proof -
  let ?g = "\<lambda>S. {w. length w = n \<and> F (\<lambda>u k. if k < i then letrec_sat n F u k else u \<in> S) w i}"
  have "lfp ?g \<subseteq> G"
    by (rule lfp_lowerbound) (rule assms(1))
  moreover have "{v. letrec_sat n F v i} = lfp ?g"
    by (auto simp: letrec_sat.simps[of n F _ i])
  ultimately show ?thesis
    using assms(2) by (simp add: finite_subset)
qed

subsection \<open>Example: transitive closure\<close>

text \<open>The transitive closure of a binary predicate, at each time point:
  @{text "tc(x, y) = e(x, y) \<or> (\<exists>z. tc(x, z) \<and> e(z, y))"}, guarded by
  @{text "(\<exists>z. e(x, z)) \<and> (\<exists>z. e(z, y))"}.\<close>

definition tc_guard :: "Formula.name \<Rightarrow> ty Formula.formula" where
  "tc_guard e = Formula.And (Formula.Exists TInt (Formula.Pred e [Formula.Var 1, Formula.Var 0]))
     (Formula.Exists TInt (Formula.Pred e [Formula.Var 0, Formula.Var 2]))"

definition tc_body :: "Formula.name \<Rightarrow> Formula.name \<Rightarrow> ty Formula.formula" where
  "tc_body tc e = Formula.Or (Formula.Pred e [Formula.Var 0, Formula.Var 1])
     (Formula.Exists TInt (Formula.And (Formula.Pred tc [Formula.Var 1, Formula.Var 0])
       (Formula.Pred e [Formula.Var 0, Formula.Var 2])))"

lemma nfv_tc_guard[simp]: "Formula.nfv (tc_guard e) = 2"
  by (simp add: tc_guard_def Formula.nfv_def fvi_Suc insert_commute)

lemma nfv_tc_body[simp]: "Formula.nfv (tc_body tc e) = 2"
  by (simp add: tc_body_def Formula.nfv_def fvi_Suc insert_commute)

lemma safe_letrec_tc_guard: "tc \<noteq> e \<Longrightarrow> safe_letrec (tc, 2) (tc_guard e) = RUnused"
  by (simp add: tc_guard_def)

lemma safe_letrec_tc_body: "tc \<noteq> e \<Longrightarrow> safe_letrec (tc, 2) (tc_body tc e) = RPos"
  by (simp add: tc_body_def)

theorem letrec_sat_tc:
  assumes ne: "tc \<noteq> e" and V: "V (e, 2) = None"
  shows "letrec_sat 2 (\<lambda>X u k. Formula.sat \<sigma> (V((tc, 2) \<mapsto> X)) u k (tc_guard e) \<and>
      Formula.sat \<sigma> (V((tc, 2) \<mapsto> X)) u k (tc_body tc e)) [a, b] i \<longleftrightarrow>
    (\<lambda>a b. (e, [a, b]) \<in> \<Gamma> \<sigma> i)\<^sup>+\<^sup>+ a b"
proof -
  define F where "F = (\<lambda>X u k. Formula.sat \<sigma> (V((tc, 2) \<mapsto> X)) u k (tc_guard e) \<and>
    Formula.sat \<sigma> (V((tc, 2) \<mapsto> X)) u k (tc_body tc e))"
  let ?E = "\<lambda>i a b. (e, [a, b]) \<in> \<Gamma> \<sigma> i"
  have F: "F X [a, b] k \<longleftrightarrow> (\<exists>z. ?E k a z) \<and> (\<exists>z. ?E k z b) \<and> (?E k a b \<or> (\<exists>z. X [a, z] k \<and> ?E k z b))"
    for X a b k
    using ne V by (auto simp: F_def tc_guard_def tc_body_def numeral_2_eq_2)
  have "safe_letrec (tc, 2) (Formula.And (tc_guard e) (tc_body tc e)) = RPos"
    using ne by (simp add: safe_letrec_tc_guard safe_letrec_tc_body)
  then have pos: "rec_rel (\<lambda>u. length u = 2) RPos F"
    using safe_letrec_rel[of "(tc, 2)" "Formula.And (tc_guard e) (tc_body tc e)" \<sigma> V] by (simp add: F_def)
  note unfold = letrec_sat_unfold[OF pos]
  have len2: "length v = 2 \<longleftrightarrow> (\<exists>a b. v = [a, b])" for v :: "event_data list"
    by (cases v; cases "tl v") auto
  have "letrec_sat 2 F [a, b] i \<longleftrightarrow> (?E i)\<^sup>+\<^sup>+ a b" for a b
  proof (induction i arbitrary: a b rule: less_induct)
    case (less i)
    show ?case
    proof
      assume "(?E i)\<^sup>+\<^sup>+ a b"
      then show "letrec_sat 2 F [a, b] i"
      proof (induction rule: tranclp_induct)
        case (base y)
        then show ?case
          by (subst unfold) (auto simp: F)
      next
        case (step y z)
        from step.hyps(1) obtain w where "?E i a w"
          by (auto dest: tranclpD)
        with step show ?case
          by (subst unfold) (auto simp: F)
      qed
    next
      let ?Q = "\<lambda>v k. length v = 2 \<and> (?E k)\<^sup>+\<^sup>+ (v ! 0) (v ! 1)"
      assume "letrec_sat 2 F [a, b] i"
      then have "?Q [a, b] i"
      proof (rule letrec_sat_least[OF pos, rotated 2])
        fix v :: "event_data list" and k
        assume "length v = 2" "F ?Q v k"
        then show "?Q v k"
          by (auto simp: len2 F intro: tranclp.intros)
      next
        fix v :: "event_data list" and j
        assume "j < i" "length v = 2"
        then show "?Q v j = letrec_sat 2 F v j"
          using less.IH[of j] by (auto simp: len2)
      qed
      then show "(?E i)\<^sup>+\<^sup>+ a b"
        by simp
    qed
  qed
  then show ?thesis
    unfolding F_def .
qed

declare rec_mode_le_simps(3-7)[simp del]

(*<*)
end
(*>*)
