(*<*)
theory Freeze_Floating_Correctness
  imports "Monitor_Exec.Freeze_Floating" "Monitor_Algorithm_Proof.Progress"
begin
(*>*)

section \<open>Correctness of freeze floating\<close>

subsection \<open>Renumbering of free variables\<close>

lemma fvi_eq_fv: "Formula.fvi k \<phi> = {x. x + k \<in> Formula.fv \<phi>}"
  "Formula.fvi_trm k t = {x. x + k \<in> Formula.fv_trm t}"
  using Formula.fvi_iff_fv[of _ k \<phi>] Formula.fvi_trm_iff_fv_trm[of _ k t] by auto

lemma lift_var_image: "{x. x + k \<in> lift_var k f ` A} = f ` {x. x + k \<in> A}"
proof (intro set_eqI iffI)
  fix x
  assume "x \<in> {x. x + k \<in> lift_var k f ` A}"
  then obtain y where "y \<in> A" "x + k = lift_var k f y"
    by auto
  then have "y - k \<in> {x. x + k \<in> A}" "x = f (y - k)"
    by (auto simp: lift_var_def split: if_splits)
  then show "x \<in> f ` {x. x + k \<in> A}"
    by blast
next
  fix x
  assume "x \<in> f ` {x. x + k \<in> A}"
  then obtain y where "y + k \<in> A" "x = f y"
    by auto
  then show "x \<in> {x. x + k \<in> lift_var k f ` A}"
    by (auto simp: lift_var_def intro!: image_eqI[of _ _ "y + k"])
qed

lemma fv_map_trm[simp]: "Formula.fv_trm (map_trm f t) = f ` Formula.fv_trm t"
  by (induct t) auto

lemma fv_map_vars[simp]: "Formula.fv (map_vars f \<phi>) = f ` Formula.fv \<phi>"
proof (induct \<phi> arbitrary: f)
  case (Exists t \<phi>)
  then show ?case
    by (simp add: fvi_eq_fv(1)[of "Suc 0"] lift_var_image[of "Suc 0", simplified])
next
  case (Agg y \<omega> tys t \<phi>)
  then show ?case
    by (simp add: fvi_eq_fv[of "length tys"] lift_var_image image_Un)
next
  case (MatchF I r)
  then show ?case
    by (induct r) auto
next
  case (MatchP I r)
  then show ?case
    by (induct r) auto
qed auto

lemma eval_map_trm:
  "\<forall>x\<in>Formula.fv_trm t. v ! f x = v' ! x \<Longrightarrow> Formula.eval_trm v (map_trm f t) = Formula.eval_trm v' t"
  by (induct t) auto

lemma nth_lift_var:
  assumes "\<forall>x. x + length zs \<in> A \<longrightarrow> v ! f x = v' ! x" "x \<in> A"
  shows "(zs @ v) ! lift_var (length zs) f x = (zs @ v') ! x"
  using assms by (cases "x < length zs") (auto simp: lift_var_def nth_append)

lemma sat_map_vars:
  "\<forall>x\<in>Formula.fv \<phi>. v ! f x = v' ! x \<Longrightarrow>
    Formula.sat \<sigma> V v i (map_vars f \<phi>) = Formula.sat \<sigma> V v' i \<phi>"
proof (induct \<phi> arbitrary: f v v' i V)
  case (Pred e ts)
  then have "map (Formula.eval_trm v \<circ> map_trm f) ts = map (Formula.eval_trm v') ts"
    by (auto intro!: eval_map_trm)
  then show ?case
    by (simp del: map_eq_conv split: option.splits)
next
  case (Exists t \<phi>)
  have "\<forall>x\<in>Formula.fv \<phi>. ([z] @ v) ! lift_var (length [z]) f x = ([z] @ v') ! x" for z
    using Exists(2) by (intro ballI nth_lift_var) (auto simp: fvi_eq_fv(1)[of "Suc 0"])
  then show ?case
    using Exists(1)[of "z # v" "lift_var 1 f" "z # v'" for z] by simp
next
  case (Agg y \<omega> tys t \<phi>)
  have "\<forall>x\<in>Formula.fv \<phi> \<union> Formula.fv_trm t. (zs @ v) ! lift_var (length tys) f x = (zs @ v') ! x"
    if "length zs = length tys" for zs
    unfolding that[symmetric] using Agg(2) that
    by (intro ballI nth_lift_var[where A="Formula.fv \<phi> \<union> Formula.fv_trm t"]) (auto simp: fvi_eq_fv[of "length tys"])
  then have "length zs = length tys \<and> Formula.sat \<sigma> V (zs @ v) i (map_vars (lift_var (length tys) f) \<phi>) \<and>
      Formula.eval_trm (zs @ v) (map_trm (lift_var (length tys) f) t) = x \<longleftrightarrow>
    length zs = length tys \<and> Formula.sat \<sigma> V (zs @ v') i \<phi> \<and> Formula.eval_trm (zs @ v') t = x" for zs x
    using Agg(1)[of "zs @ v" "lift_var (length tys) f" "zs @ v'" V i]
      eval_map_trm[of t "zs @ v" "lift_var (length tys) f" "zs @ v'"] by auto
  moreover have "lift_var (length tys) f ` Formula.fv \<phi> \<subseteq> {0..<length tys} \<longleftrightarrow> Formula.fv \<phi> \<subseteq> {0..<length tys}"
    unfolding image_subset_iff by (simp add: subset_eq lift_var_def)
  ultimately show ?case
    using Agg(2) by simp
next
  case (MatchF I r)
  have "Regex.match (\<lambda>k a. Formula.sat \<sigma> V v k (map_vars f a)) r = Regex.match (Formula.sat \<sigma> V v') r"
    using MatchF by (intro match_cong refl) (auto simp: fv_regex_alt)
  then show ?case
    by (simp add: match_map_regex)
next
  case (MatchP I r)
  have "Regex.match (\<lambda>k a. Formula.sat \<sigma> V v k (map_vars f a)) r = Regex.match (Formula.sat \<sigma> V v') r"
    using MatchP by (intro match_cong refl) (auto simp: fv_regex_alt)
  then show ?case
    by (simp add: match_map_regex)
next
  case (Eq t1 t2)
  then show ?case
    using eval_map_trm[of t1 v f v'] eval_map_trm[of t2 v f v'] by simp
next
  case (Less t1 t2)
  then show ?case
    using eval_map_trm[of t1 v f v'] eval_map_trm[of t2 v f v'] by simp
next
  case (LessEq t1 t2)
  then show ?case
    using eval_map_trm[of t1 v f v'] eval_map_trm[of t2 v f v'] by simp
next
  case (TP t)
  then show ?case
    using eval_map_trm[of t v f v'] by simp
next
  case (TS t)
  then show ?case
    using eval_map_trm[of t v f v'] by simp
next
  case (Let p \<phi> \<psi>)
  then show ?case
    using Let(2)[of v f v'] by (simp add: Let_def)
next
  case (Frz p \<phi> \<psi>)
  then show ?case
    using Frz(2)[of v f v'] by (simp add: Let_def)
next
  case (LetPast p \<phi> \<psi>)
  then show ?case
    using LetPast(2)[of v f v'] by (simp add: Let_def)
next
  case (LetRec p \<phi> \<psi>)
  then show ?case
    using LetRec(2)[of v f v'] by (simp add: Let_def)
next
  case (Or \<phi> \<psi>)
  show ?case
    using Or(1,2)[of v f v'] Or(3) by (simp add: ball_Un)
next
  case (And \<phi> \<psi>)
  show ?case
    using And(1,2)[of v f v'] And(3) by (simp add: ball_Un)
next
  case (Since \<phi> I \<psi>)
  show ?case
    using Since(1,2)[of v f v'] Since(3) by (simp add: ball_Un)
next
  case (Until \<phi> I \<psi>)
  show ?case
    using Until(1,2)[of v f v'] Until(3) by (simp add: ball_Un)
next
  case (Trigger \<phi> I \<psi>)
  show ?case
    using Trigger(1,2)[of v f v'] Trigger(3) by (simp add: ball_Un)
next
  case (Release \<phi> I \<psi>)
  show ?case
    using Release(1,2)[of v f v'] Release(3) by (simp add: ball_Un)
next
  case (Neg \<phi>)
  then show ?case
    using Neg(1)[of v f v'] by simp
next
  case (Prev I \<phi>)
  show ?case
    using Prev(1)[of v f v'] Prev(2) by (simp split: nat.splits)
next
  case (Next I \<phi>)
  show ?case
    using Next(1)[of v f v'] Next(2) by simp
next
  case (Ands l)
  then have "\<forall>\<phi>\<in>set l. Formula.sat \<sigma> V v i (map_vars f \<phi>) = Formula.sat \<sigma> V v' i \<phi>"
    by simp
  then show ?case
    by simp
qed

lemma preds_map_vars[simp]: "preds (map_vars f \<phi>) = preds \<phi>"
  by (induct \<phi> arbitrary: f) (auto simp: fv_regex_alt regex.set_map)

lemma pred_names_map_vars[simp]: "set (pred_names (map_vars f \<phi>)) = set (pred_names \<phi>)"
  by (induct \<phi> arbitrary: f) (auto simp: regex.set_map)

lemma progress_map_vars[simp]: "progress \<sigma> P (map_vars f \<phi>) j = progress \<sigma> P \<phi> j"
proof (induct \<phi> arbitrary: f P)
  case (Release \<phi> I \<psi>)
  then show ?case
    unfolding map_vars.simps by (intro progress_Release_cong) simp_all
next
  case (Ands l)
  then show ?case
    by (simp add: o_def cong: image_cong)
next
  case (MatchF I r)
  then show ?case
    by (simp add: progress_regex_def regex.set_map image_image cong: image_cong)
next
  case (MatchP I r)
  then show ?case
    by (simp add: progress_regex_def regex.set_map image_image cong: image_cong)
qed (simp_all add: letpast_progress_def frz_progress_def letrec_progress_def)

lemma wty_map_trm: "E' \<turnstile> t :: ty \<Longrightarrow> \<forall>x\<in>Formula.fv_trm t. E (f x) = E' x \<Longrightarrow> E \<turnstile> map_trm f t :: ty"
  by (induct rule: wty_trm.induct) (auto intro: wty_trm.intros simp: wty_trm.Var)

lemma wty_map_vars: "S, E' \<turnstile> \<phi> \<Longrightarrow> \<forall>x\<in>Formula.fv \<phi>. E (f x) = E' x \<Longrightarrow> S, E \<turnstile> map_vars f \<phi>"
proof (induct arbitrary: E f rule: wty_formula.induct)
  case (Pred S p tms tys E')
  then show ?case
    by (auto simp: list.rel_map intro!: wty_formula.Pred wty_map_trm[where E'=E'] elim!: list.rel_mono_strong)
next
  case (Exists S t E' \<phi>)
  have "\<forall>x\<in>Formula.fv \<phi>. case_nat t E (lift_var 1 f x) = case_nat t E' x"
    using Exists(3) by (auto simp: lift_var_def fvi_eq_fv(1)[of "Suc 0"] split: nat.splits)
  then show ?case
    using Exists(2) by (auto intro: wty_formula.Exists)
next
  case (Agg E' y agg_type t tys f' S \<phi> d)
  have *: "\<forall>x\<in>Formula.fv \<phi> \<union> Formula.fv_trm f'.
      agg_env E tys (lift_var (length tys) f x) = agg_env E' tys x"
    using Agg(7) by (auto simp: lift_var_def agg_env_def fvi_eq_fv[of "length tys"])
  show ?case
    unfolding map_vars.simps
  proof (rule wty_formula.Agg)
    show "E (f y) = t_res agg_type t"
      using Agg(1,7) by simp
    show "agg_env E tys \<turnstile> map_trm (lift_var (length tys) f) f' :: t"
      using * by (intro wty_map_trm[OF Agg(2)]) blast
    show "S, agg_env E tys \<turnstile> map_vars (lift_var (length tys) f) \<phi>"
      using * by (intro Agg(4)) blast
  qed (use Agg(5,6) in auto)
next
  case (MatchP S E' r I)
  then show ?case
    by (auto simp: regex.pred_set regex.set_map fv_regex_alt intro!: wty_formula.MatchP)
next
  case (MatchF S E' r I)
  then show ?case
    by (auto simp: regex.pred_set regex.set_map fv_regex_alt intro!: wty_formula.MatchF)
qed (auto intro!: wty_formula.intros intro: wty_map_trm)

lemma var_pos:
  assumes "x \<in> set vs"
  shows "var_pos vs x < length vs" "vs ! var_pos vs x = x"
proof -
  show "var_pos vs x < length vs"
    unfolding var_pos_def using assms by (metis (mono_tags) length_takeWhile_le nat_less_le set_takeWhileD takeWhile_eq_take take_all_iff)
  then show "vs ! var_pos vs x = x"
    unfolding var_pos_def using nth_length_takeWhile[of "(\<noteq>) x" vs] by simp
qed

lemma
  assumes "vs = sort (Formula.fv_list \<phi>)"
  shows fv_renumber: "Formula.fv (map_vars (var_pos vs) \<phi>) = {0..<length vs}"
    and nfv_renumber: "Formula.nfv (map_vars (var_pos vs) \<phi>) = length vs"
proof -
  have vs: "distinct vs" "set vs = Formula.fv \<phi>"
    using assms by (simp_all)
  have "var_pos vs (vs ! i) = i" if "i < length vs" for i
    using var_pos[of "vs ! i" vs] vs(1) that by (simp add: nth_eq_iff_index_eq)
  then show fv: "Formula.fv (map_vars (var_pos vs) \<phi>) = {0..<length vs}"
    using var_pos(1)[of _ vs] vs(2) by (auto simp: image_iff) (metis nth_mem)
  then show "Formula.nfv (map_vars (var_pos vs) \<phi>) = length vs"
    by (cases vs) (auto simp: Formula.nfv_def intro!: Max_eqI)
qed

subsection \<open>Names\<close>

lemma digits_neq_Nil[simp]: "digits n \<noteq> []"
  by (subst digits.simps) simp

lemma digits_ascii: "c \<in> set (digits n) \<Longrightarrow> String.ascii_of c = c"
proof (induct n rule: digits.induct)
  case (1 n)
  have a: "String.ascii_of (char_of (48 + m)) = (char_of (48 + m) :: char)" if "m < 10" for m :: nat
  proof -
    have "m \<in> {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}"
      using that by auto
    then show ?thesis
      by (elim insertE) (simp_all add: String.ascii_of_def char_of_def)
  qed
  show ?case
  proof (cases "n < 10")
    case True
    then show ?thesis
      using 1(2) a by (simp add: digits.simps[of n])
  next
    case False
    then show ?thesis
      using 1(1)[OF False] 1(2) a[of "n mod 10"] by (auto simp: digits.simps[of n])
  qed
qed

lemma char_of_digit: "m < 10 \<Longrightarrow> m' < 10 \<Longrightarrow> char_of (48 + m) = (char_of (48 + m') :: char) \<Longrightarrow> m = (m' :: nat)"
  by (drule arg_cong[where f="of_char :: char \<Rightarrow> nat"]) simp

lemma digits_inj: "digits n = digits m \<Longrightarrow> n = m"
proof (induct n arbitrary: m rule: digits.induct)
  case (1 n)
  show ?case
  proof (cases "n < 10")
    case n: True
    then have "\<not> \<not> m < 10"
      using 1(2) by (auto simp: digits.simps[of n] digits.simps[of m] dest: sym split: if_splits)
    with n show ?thesis
      using 1(2) by (simp add: digits.simps[of n] digits.simps[of m] char_of_digit)
  next
    case n: False
    then have m: "\<not> m < 10"
      using 1(2) by (auto simp: digits.simps[of n] digits.simps[of m])
    with n have "digits (n div 10) = digits (m div 10)"
      "char_of (48 + n mod 10) = (char_of (48 + m mod 10) :: char)"
      using 1(2) by (simp_all add: digits.simps[of n] digits.simps[of m])
    then have "n div 10 = m div 10" "n mod 10 = m mod 10"
      using 1(1)[OF n] char_of_digit[of "n mod 10" "m mod 10"] by simp_all
    then show ?thesis
      by (metis div_mult_mod_eq)
  qed
qed

lemma Rep_float_name: "Rep_string8 (float_name L k) = replicate L CHR ''_'' @ digits k"
proof -
  have "map String.ascii_of (digits k) = digits k"
    by (simp add: map_idI digits_ascii)
  then show ?thesis
    by (simp add: float_name_def string8_literal.rep_eq String.ascii_of_def)
qed

lemma float_name_inj[simp]: "float_name L k = float_name L k' \<longleftrightarrow> k = k'"
proof
  assume "float_name L k = float_name L k'"
  then have "Rep_string8 (float_name L k) = Rep_string8 (float_name L k')"
    by simp
  then show "k = k'"
    by (simp add: Rep_float_name digits_inj)
qed simp

lemma name_len_float_name: "L < name_len (float_name L k)"
  by (simp add: float_name_def name_len_implode)

subsection \<open>Compositional meanings\<close>

text \<open>Satisfaction, progress and typing are all relations between an environment for the predicates,
  a formula and a result: @{text "ev V \<phi> x"} says that @{text x} is the satisfaction of @{text \<phi>}, its
  progress, or a typing environment for it.  The laws below hold for all three, so that one proof
  covers the preservation of the three by a rewriting.  The first two say that a unary or binary
  operator depends only on the results of its operands.  A result fixes those of the operands, which
  matters for typing, where a formula has several.\<close>

definition unary where
  "unary ev F \<longleftrightarrow> (\<forall>V \<phi> x. ev V (F \<phi>) x \<longrightarrow> (\<exists>y. ev V \<phi> y \<and>
     (\<forall>V' \<phi>'. Formula.fv \<phi>' = Formula.fv \<phi> \<longrightarrow> ev V' \<phi>' y \<longrightarrow> ev V' (F \<phi>') x)))"

definition binary where
  "binary ev F \<longleftrightarrow> (\<forall>V \<phi> \<psi> x. ev V (F \<phi> \<psi>) x \<longrightarrow> (\<exists>y z. ev V \<phi> y \<and> ev V \<psi> z \<and>
     (\<forall>V' \<phi>' \<psi>'. ev V' \<phi>' y \<longrightarrow> ev V' \<psi>' z \<longrightarrow> ev V' (F \<phi>' \<psi>') x)))"

text \<open>The operators @{const Formula.Let}, @{const Formula.Frz}, @{const Formula.LetPast} and
  @{const Formula.LetRec} bind a predicate in their second operand and, if @{text r} holds, also in the
  first one.  Their meaning may depend on that of the operands for several values of the predicate.
  A definition that does not mention the bound predicate moves out of both operands.\<close>

definition scope :: "bool \<Rightarrow> ('k \<rightharpoonup> 'd) \<Rightarrow> 'k \<Rightarrow> 'd \<Rightarrow> 'k \<rightharpoonup> 'd" where
  "scope r V pn u = (if r then V(pn \<mapsto> u) else V)"

definition binding where
  "binding ev r F \<longleftrightarrow> (\<forall>p V V' \<phi> \<phi>' \<psi> \<psi>' x. Formula.nfv \<phi>' = Formula.nfv \<phi> \<longrightarrow>
     (\<forall>u y. ev (scope r V (p, Formula.nfv \<phi>) u) \<phi> y \<longrightarrow> ev (scope r V' (p, Formula.nfv \<phi>) u) \<phi>' y) \<longrightarrow>
     (\<forall>u y. ev (V((p, Formula.nfv \<phi>) \<mapsto> u)) \<psi> y \<longrightarrow> ev (V'((p, Formula.nfv \<phi>) \<mapsto> u)) \<psi>' y) \<longrightarrow>
     ev V (F p \<phi> \<psi>) x \<longrightarrow> ev V' (F p \<phi>' \<psi>') x)"

definition movable where
  "movable ev r F \<longleftrightarrow> (\<forall>p s V \<phi> \<psi> \<chi> x. (s, Formula.nfv \<chi>) \<noteq> (p, Formula.nfv \<phi>) \<longrightarrow>
     ((s, Formula.nfv \<chi>) \<notin> preds \<psi> \<longrightarrow> (r \<longrightarrow> (p, Formula.nfv \<phi>) \<notin> preds \<chi>) \<longrightarrow>
       ev V (F p (Formula.Let s \<chi> \<phi>) \<psi>) x \<longrightarrow> ev V (Formula.Let s \<chi> (F p \<phi> \<psi>)) x) \<and>
     ((s, Formula.nfv \<chi>) \<notin> preds \<phi> \<longrightarrow> (p, Formula.nfv \<phi>) \<notin> preds \<chi> \<longrightarrow>
       ev V (F p \<phi> (Formula.Let s \<chi> \<psi>)) x \<longrightarrow> ev V (Formula.Let s \<chi> (F p \<phi> \<psi>)) x))"

text \<open>The value of a definition with @{text k} columns in the environment is @{text "tab k y"}, where
  @{text y} is a result of its formula.\<close>

locale congruence =
  fixes ev :: "(Formula.name \<times> nat \<rightharpoonup> 'd) \<Rightarrow> 't Formula.formula \<Rightarrow> 'x \<Rightarrow> bool" and tab :: "nat \<Rightarrow> 'x \<Rightarrow> 'd"
  assumes ev_leaf: "ev V (Formula.Eq t1 t2) x \<Longrightarrow> ev V' (Formula.Eq t1 t2) x"
      "ev V (Formula.Less t1 t2) x \<Longrightarrow> ev V' (Formula.Less t1 t2) x"
      "ev V (Formula.LessEq t1 t2) x \<Longrightarrow> ev V' (Formula.LessEq t1 t2) x"
      "ev V (Formula.TP t) x \<Longrightarrow> ev V' (Formula.TP t) x" "ev V (Formula.TS t) x \<Longrightarrow> ev V' (Formula.TS t) x"
    and ev_Pred: "V' (p, length ts) = V (e, length ts) \<Longrightarrow> p \<noteq> e \<longrightarrow> V (e, length ts) \<noteq> None \<Longrightarrow>
      ev V (Formula.Pred e ts) x \<Longrightarrow> ev V' (Formula.Pred p ts) x"
    and ev_Let: "ev V (Formula.Let p \<phi> \<psi>) x \<longleftrightarrow>
      (\<exists>y. ev V \<phi> y \<and> ev (V((p, Formula.nfv \<phi>) \<mapsto> tab (Formula.nfv \<phi>) y)) \<psi> x)"
    and unary: "unary ev Formula.Neg" "unary ev (Formula.Exists ty)" "unary ev (Formula.Agg y \<omega> tys f)"
      "unary ev (Formula.Prev I)" "unary ev (Formula.Next I)"
    and binary: "binary ev Formula.Or" "binary ev Formula.And" "binary ev (\<lambda>\<phi>. Formula.Since \<phi> I)"
      "binary ev (\<lambda>\<phi>. Formula.Until \<phi> I)" "binary ev (\<lambda>\<phi>. Formula.Trigger \<phi> I)" "binary ev (\<lambda>\<phi>. Formula.Release \<phi> I)"
    and binding: "binding ev False Formula.Frz" "binding ev True Formula.LetPast" "binding ev True Formula.LetRec"
    and ev_Ands: "ev V (Formula.Ands l) x \<Longrightarrow> \<exists>ys. list_all2 (ev V) l ys \<and>
      (\<forall>V' l'. list_all2 (ev V') l' ys \<longrightarrow> ev V' (Formula.Ands l') x)"
    and ev_MatchF: "ev V (Formula.MatchF I r) x \<Longrightarrow> \<exists>s. Regex.rel_regex (ev V) r s \<and>
      (\<forall>V' r'. Regex.rel_regex (ev V') r' s \<longrightarrow> ev V' (Formula.MatchF I r') x)"
    and ev_MatchP: "ev V (Formula.MatchP I r) x \<Longrightarrow> \<exists>s. Regex.rel_regex (ev V) r s \<and>
      (\<forall>V' r'. Regex.rel_regex (ev V') r' s \<longrightarrow> ev V' (Formula.MatchP I r') x)"
begin

lemma binding_Let: "binding ev False Formula.Let"
  unfolding binding_def scope_def by (auto simp: ev_Let)

lemmas unaryE = unary[unfolded unary_def, rule_format, elim_format]
lemmas binaryE = binary[unfolded binary_def, rule_format, elim_format]
lemmas bindingI = binding[unfolded binding_def, rule_format] binding_Let[unfolded binding_def, rule_format]

lemma ev_preds: "\<forall>pn\<in>preds \<phi>. V pn = V' pn \<Longrightarrow> ev V \<phi> x \<Longrightarrow> ev V' \<phi> x"
proof (induct \<phi> arbitrary: V V' x)
  case (Pred e ts)
  then show ?case
    using ev_Pred[of V' e ts V e] by simp
next
  case (Let p \<phi> \<psi>)
  show ?case
    by (rule bindingI(4)[OF refl _ _ Let(4)]) (use Let(3) in \<open>auto simp: scope_def elim!: Let(1,2)[rotated]\<close>)
next
  case (Frz p \<phi> \<psi>)
  show ?case
    by (rule bindingI(1)[OF refl _ _ Frz(4)]) (use Frz(3) in \<open>auto simp: scope_def elim!: Frz(1,2)[rotated]\<close>)
next
  case (LetPast p \<phi> \<psi>)
  show ?case
    by (rule bindingI(2)[OF refl _ _ LetPast(4)])
      (use LetPast(3) in \<open>auto simp: scope_def elim!: LetPast(1,2)[rotated]\<close>)
next
  case (LetRec p \<phi> \<psi>)
  show ?case
    by (rule bindingI(3)[OF refl _ _ LetRec(4)])
      (use LetRec(3) in \<open>auto simp: scope_def elim!: LetRec(1,2)[rotated]\<close>)
next
  case (Ands l)
  from ev_Ands[OF Ands(3)] obtain ys where ys: "list_all2 (ev V) l ys"
    "\<And>V' l'. list_all2 (ev V') l' ys \<Longrightarrow> ev V' (Formula.Ands l') x"
    by blast
  show ?case
    by (rule ys(2), rule list.rel_mono_strong[OF ys(1)]) (use Ands(2) in \<open>auto elim!: Ands(1)[rotated 2]\<close>)
next
  case (MatchF I r)
  from ev_MatchF[OF MatchF(3)] obtain s where s: "Regex.rel_regex (ev V) r s"
    "\<And>V' r'. Regex.rel_regex (ev V') r' s \<Longrightarrow> ev V' (Formula.MatchF I r') x"
    by blast
  show ?case
    by (rule s(2), rule regex.rel_mono_strong[OF s(1)])
      (use MatchF(2) in \<open>auto simp: fv_regex_alt elim!: MatchF(1)[rotated 2]\<close>)
next
  case (MatchP I r)
  from ev_MatchP[OF MatchP(3)] obtain s where s: "Regex.rel_regex (ev V) r s"
    "\<And>V' r'. Regex.rel_regex (ev V') r' s \<Longrightarrow> ev V' (Formula.MatchP I r') x"
    by blast
  show ?case
    by (rule s(2), rule regex.rel_mono_strong[OF s(1)])
      (use MatchP(2) in \<open>auto simp: fv_regex_alt elim!: MatchP(1)[rotated 2]\<close>)
qed ((rule ev_leaf, assumption) | (fastforce simp: ball_Un elim: unaryE binaryE))+

lemma movable_Let: "movable ev False Formula.Let"
  unfolding movable_def
proof (intro allI impI conjI)
  fix p s :: Formula.name and V x and \<phi> \<psi> \<chi> :: "'t Formula.formula"
  assume ne: "(s, Formula.nfv \<chi>) \<noteq> (p, Formula.nfv \<phi>)"
  {
    assume "(s, Formula.nfv \<chi>) \<notin> preds \<psi>" "ev V (Formula.Let p (Formula.Let s \<chi> \<phi>) \<psi>) x"
    then show "ev V (Formula.Let s \<chi> (Formula.Let p \<phi> \<psi>)) x"
      by (fastforce simp: ev_Let elim: ev_preds[rotated])
  next
    assume "(s, Formula.nfv \<chi>) \<notin> preds \<phi>" "(p, Formula.nfv \<phi>) \<notin> preds \<chi>" "ev V (Formula.Let p \<phi> (Formula.Let s \<chi> \<psi>)) x"
    then obtain y z where y: "ev V \<phi> y" and z: "ev (V((p, Formula.nfv \<phi>) \<mapsto> tab (Formula.nfv \<phi>) y)) \<chi> z"
      and x: "ev (V((s, Formula.nfv \<chi>) \<mapsto> tab (Formula.nfv \<chi>) z, (p, Formula.nfv \<phi>) \<mapsto> tab (Formula.nfv \<phi>) y)) \<psi> x"
      by (auto simp: ev_Let fun_upd_twist[OF ne])
    have "ev V \<chi> z"
      by (rule ev_preds[OF _ z]) (use \<open>(p, Formula.nfv \<phi>) \<notin> preds \<chi>\<close> in auto)
    moreover have "ev (V((s, Formula.nfv \<chi>) \<mapsto> tab (Formula.nfv \<chi>) z)) \<phi> y"
      by (rule ev_preds[OF _ y]) (use \<open>(s, Formula.nfv \<chi>) \<notin> preds \<phi>\<close> in auto)
    ultimately show "ev V (Formula.Let s \<chi> (Formula.Let p \<phi> \<psi>)) x"
      using x by (auto simp: ev_Let)
  }
qed

text \<open>If results are unique, definitions always move out: their value can be fixed beforehand.\<close>

lemma movable_functional:
  assumes "\<And>V \<phi> x y. ev V \<phi> x \<Longrightarrow> ev V \<phi> y \<Longrightarrow> x = y" "\<And>V \<phi>. \<exists>x. ev V \<phi> x" "binding ev r F"
  shows "movable ev r F"
  unfolding movable_def
proof (intro allI impI conjI)
  fix p s :: Formula.name and V x and \<phi> \<psi> \<chi> :: "'t Formula.formula"
  let ?s = "(s, Formula.nfv \<chi>)" and ?p = "(p, Formula.nfv \<phi>)"
  assume ne: "?s \<noteq> ?p"
  obtain y where y: "ev V \<chi> y"
    using assms(2) by blast
  let ?V = "V(?s \<mapsto> tab (Formula.nfv \<chi>) y)"
  have \<chi>: "z = y" if "ev V' \<chi> z" "\<forall>pn\<in>preds \<chi>. V' pn = V pn" for z V'
    using assms(1)[OF y ev_preds[OF that(2,1)]] by simp
  note F = assms(3)[unfolded binding_def, rule_format, where V=V and V'="?V"]
  {
    assume "?s \<notin> preds \<psi>" "r \<longrightarrow> ?p \<notin> preds \<chi>" "ev V (F p (Formula.Let s \<chi> \<phi>) \<psi>) x"
    then have "ev ?V (F p \<phi> \<psi>) x"
      using ne by (intro F[of \<phi> "Formula.Let s \<chi> \<phi>"])
        (auto simp: scope_def ev_Let fun_upd_twist dest!: \<chi> elim: ev_preds[rotated] split: if_splits)
    with y show "ev V (Formula.Let s \<chi> (F p \<phi> \<psi>)) x"
      by (auto simp: ev_Let)
  next
    assume "?s \<notin> preds \<phi>" "?p \<notin> preds \<chi>" "ev V (F p \<phi> (Formula.Let s \<chi> \<psi>)) x"
    then have "ev ?V (F p \<phi> \<psi>) x"
      using ne by (intro F[of \<phi> \<phi>])
        (auto simp: scope_def ev_Let fun_upd_twist dest!: \<chi> elim: ev_preds[rotated])
    with y show "ev V (Formula.Let s \<chi> (F p \<phi> \<psi>)) x"
      by (auto simp: ev_Let)
  }
qed

end

locale compositional = congruence ev tab
  for ev :: "(Formula.name \<times> nat \<rightharpoonup> 'd) \<Rightarrow> 't Formula.formula \<Rightarrow> 'x \<Rightarrow> bool" and tab :: "nat \<Rightarrow> 'x \<Rightarrow> 'd" +
  assumes movable: "movable ev False Formula.Frz" "movable ev True Formula.LetPast" "movable ev True Formula.LetRec"
    and ev_vars: "set vs = Formula.fv \<phi> \<Longrightarrow> ev V \<phi> x \<Longrightarrow> \<exists>y. ev V (map_vars (var_pos vs) \<phi>) y \<and>
      (\<forall>V' p. V' (p, length vs) = Some (tab (length vs) y) \<longrightarrow> ev V' (Formula.Pred p (map Formula.Var vs)) x)"
    and ev_inst: "Formula.fv \<phi> = {0..<n} \<Longrightarrow> ev V \<phi> y \<Longrightarrow> V (p, n) = Some (tab n y) \<Longrightarrow>
      ev V (Formula.Pred p (map (\<lambda>i. Formula.Var (g i)) [0..<n])) x \<Longrightarrow> ev V (map_vars g \<phi>) x"

subsection \<open>Levels in the new formula\<close>

lemma look_simps[simp]:
  "look [] pn = (fst pn, 0)"
  "look ((qn, x) # \<rho>) pn = (if pn = qn then x else look \<rho> pn)"
  by (simp_all add: look_def)

lemma foldr_max_le_iff: "foldr max xs 0 \<le> (m :: nat) \<longleftrightarrow> (\<forall>x\<in>set xs. x \<le> m)"
  by (induct xs) auto

lemma level_le_iff: "level \<rho> \<phi> \<le> m \<longleftrightarrow> (\<forall>pn\<in>preds \<phi>. snd (look \<rho> pn) \<le> m)"
  by (induct \<rho> \<phi> rule: level.induct)
    (simp_all add: foldr_max_le_iff fv_regex_alt Let_def ball_Un del: foldr.simps, blast+)

declare flt.simps[simp del]

abbreviation new_name :: "lenv \<Rightarrow> Formula.name \<times> nat \<Rightarrow> Formula.name \<times> nat" where
  "new_name \<rho> pn \<equiv> (fst (look \<rho> pn), snd pn)"

context
  fixes L :: nat
  notes split_paired_All[simp del] split_paired_Ex[simp del]
begin

lemma lets_simps[simp]:
  "lets L [] \<phi> = \<phi>"
  "lets L ((l, k, \<chi>) # bs) \<phi> = Formula.Let (float_name L k) \<chi> (lets L bs \<phi>)"
  by (simp_all add: lets_def)

lemma lets_append[simp]: "lets L (b1 @ b2) \<phi> = lets L b1 (lets L b2 \<phi>)"
  by (simp add: lets_def)

lemma fvi_lets[simp]: "Formula.fvi b (lets L bs \<phi>) = Formula.fvi b \<phi>"
proof (induct bs)
  case (Cons b bs)
  then show ?case
    by (cases b) simp
qed simp

lemma nfv_lets[simp]: "Formula.nfv (lets L bs \<phi>) = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)

text \<open>@{text \<Lambda>} gives the levels of the predicates that are defined in the new formula.  A definition of
  level @{text l} mentions only predicates of level at most @{text l}.  The indices increase from
  @{text n} on and stay below @{text n'}.\<close>

primrec exts :: "'t bnd list \<Rightarrow> (Formula.name \<times> nat \<rightharpoonup> nat) \<Rightarrow> Formula.name \<times> nat \<rightharpoonup> nat" where
  "exts [] \<Lambda> = \<Lambda>"
| "exts (b # bs) \<Lambda> = (case b of (l, k, \<chi>) \<Rightarrow> exts bs (\<Lambda>((float_name L k, Formula.nfv \<chi>) \<mapsto> l)))"

primrec bnds_ok :: "(Formula.name \<times> nat \<rightharpoonup> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 't bnd list \<Rightarrow> nat \<Rightarrow> bool" where
  "bnds_ok \<Lambda> n D [] n' \<longleftrightarrow> n \<le> n'"
| "bnds_ok \<Lambda> n D (b # bs) n' \<longleftrightarrow> (case b of (l, k, \<chi>) \<Rightarrow> n \<le> k \<and> l < D \<and>
     (\<forall>pn\<in>preds \<chi>. \<exists>m\<le>l. \<Lambda> pn = Some m) \<and> bnds_ok (\<Lambda>((float_name L k, Formula.nfv \<chi>) \<mapsto> l)) (Suc k) D bs n')"

text \<open>The name of a definition with index @{text n} or greater.\<close>

definition later :: "nat \<Rightarrow> Formula.name \<times> nat \<Rightarrow> bool" where
  "later n pn \<longleftrightarrow> (\<exists>k\<ge>n. fst pn = float_name L k)"

lemma later_float_name[simp]: "later n (float_name L k, a) \<longleftrightarrow> n \<le> k"
  by (auto simp: later_def)

lemma later_mono: "later n' pn \<Longrightarrow> n \<le> n' \<Longrightarrow> later n pn"
  by (auto simp: later_def)

lemma not_later: "name_len p \<le> L \<Longrightarrow> \<not> later n (p, a)"
  using name_len_float_name[of L] by (auto simp: later_def simp flip: not_less)

lemma bnds_ok_le: "bnds_ok \<Lambda> n D bs n' \<Longrightarrow> n \<le> n'"
  by (induct bs arbitrary: \<Lambda> n) (auto dest: Suc_leD order_trans)

lemma bnds_ok_bnd: "bnds_ok \<Lambda> n D bs n' \<Longrightarrow> (l, k, \<chi>) \<in> set bs \<Longrightarrow> n \<le> k \<and> l < D"
  by (induct bs arbitrary: \<Lambda> n) fastforce+

lemma bnds_ok_mono: "bnds_ok \<Lambda> n D bs n' \<Longrightarrow> \<Lambda> \<subseteq>\<^sub>m \<Lambda>' \<Longrightarrow> m \<le> n \<Longrightarrow> D \<le> D' \<Longrightarrow> bnds_ok \<Lambda>' m D' bs n'"
proof (induct bs arbitrary: \<Lambda> \<Lambda>' n m)
  case (Cons b bs)
  then show ?case
    by (cases b) (fastforce intro: Cons(1)[OF _ map_le_upd] simp: map_le_def dom_def)
qed simp

lemma exts_mono: "\<Lambda> \<subseteq>\<^sub>m \<Lambda>' \<Longrightarrow> exts bs \<Lambda> \<subseteq>\<^sub>m exts bs \<Lambda>'"
  by (induct bs arbitrary: \<Lambda> \<Lambda>') (auto intro: map_le_upd)

lemma exts_mono_Some: "\<Lambda> \<subseteq>\<^sub>m \<Lambda>' \<Longrightarrow> exts bs \<Lambda> pn = Some l \<Longrightarrow> exts bs \<Lambda>' pn = Some l"
  using exts_mono[of \<Lambda> \<Lambda>' bs] by (metis domI map_le_def)

lemma exts_append[simp]: "exts (b1 @ b2) \<Lambda> = exts b2 (exts b1 \<Lambda>)"
  by (induct b1 arbitrary: \<Lambda>) auto

lemma bnds_ok_append: "bnds_ok \<Lambda> n D b1 n1 \<Longrightarrow> bnds_ok (exts b1 \<Lambda>) n1 D b2 n2 \<Longrightarrow> bnds_ok \<Lambda> n D (b1 @ b2) n2"
  by (induct b1 arbitrary: \<Lambda> n) (auto intro: bnds_ok_mono)

lemma exts_old: "bnds_ok \<Lambda> n D bs n' \<Longrightarrow> \<not> later n pn \<Longrightarrow> exts bs \<Lambda> pn = \<Lambda> pn"
proof (induct bs arbitrary: \<Lambda> n)
  case (Cons b bs)
  obtain l k \<chi> where b: "b = (l, k, \<chi>)"
    by (cases b)
  have "pn \<noteq> (float_name L k, Formula.nfv \<chi>)" "\<not> later (Suc k) pn"
    using Cons(2,3) by (auto simp: b dest: later_mono[where n=n])
  then show ?case
    using Cons(1)[of "\<Lambda>((float_name L k, Formula.nfv \<chi>) \<mapsto> l)" "Suc k"] Cons(2)
    by (simp add: b del: fun_upd_apply) simp
qed simp

lemma map_le_exts: "bnds_ok \<Lambda> n D bs n' \<Longrightarrow> \<forall>pn. later n pn \<longrightarrow> \<Lambda> pn = None \<Longrightarrow> \<Lambda> \<subseteq>\<^sub>m exts bs \<Lambda>"
  unfolding map_le_def by (intro ballI exts_old[symmetric]) auto

lemma dom_exts: "dom \<Lambda> \<subseteq> dom (exts bs \<Lambda>)"
  by (induct bs arbitrary: \<Lambda>) (auto simp: subset_iff split: prod.splits)

lemma bnds_ok_preds:
  "bnds_ok \<Lambda> n D bs n' \<Longrightarrow> (l, k, \<chi>) \<in> set bs \<Longrightarrow> pn \<in> preds \<chi> \<Longrightarrow> \<not> later n pn \<Longrightarrow> \<exists>m\<le>l. \<Lambda> pn = Some m"
proof (induct bs arbitrary: \<Lambda> n)
  case (Cons b bs)
  obtain l' k' \<chi>' where b: "b = (l', k', \<chi>')"
    by (cases b)
  show ?case
  proof (cases "(l, k, \<chi>) \<in> set bs")
    case True
    have "\<not> later (Suc k') pn" "pn \<noteq> (float_name L k', Formula.nfv \<chi>')"
      using Cons(2,5) by (auto simp: b dest: later_mono[where n=n])
    then show ?thesis
      using Cons(1)[OF _ True Cons(4)] Cons(2) by (fastforce simp: b)
  qed (use Cons(2-4) in \<open>auto simp: b\<close>)
qed simp

lemma preds_lets: "bnds_ok \<Lambda> n D bs n' \<Longrightarrow> preds \<phi> \<subseteq> dom (exts bs \<Lambda>) \<Longrightarrow> preds (lets L bs \<phi>) \<subseteq> dom \<Lambda>"
  by (induct bs arbitrary: \<Lambda> n) fastforce+

text \<open>A predicate whose level is above those of the definitions occurs in none of them.\<close>

lemma bnds_ok_upd:
  "bnds_ok (\<Lambda>(pn \<mapsto> m)) n D bs n' \<Longrightarrow> \<forall>(l, k, \<chi>) \<in> set bs. l < m \<Longrightarrow> \<not> later n pn \<Longrightarrow>
    bnds_ok \<Lambda> n D bs n' \<and> exts bs (\<Lambda>(pn \<mapsto> m)) = (exts bs \<Lambda>)(pn \<mapsto> m)"
proof (induct bs arbitrary: \<Lambda> n)
  case (Cons b bs)
  obtain l k \<chi> where b: "b = (l, k, \<chi>)"
    by (cases b)
  have pn: "pn \<noteq> (float_name L k, Formula.nfv \<chi>)" "\<not> later (Suc k) pn"
    using Cons(2,4) by (auto simp: b dest: later_mono[where n=n])
  have \<chi>: "\<exists>m\<le>l. \<Lambda> qn = Some m" if "qn \<in> preds \<chi>" for qn
    using Cons(2,3) that by (fastforce simp: b split: if_splits)
  have "bnds_ok (\<Lambda>((float_name L k, Formula.nfv \<chi>) \<mapsto> l, pn \<mapsto> m)) (Suc k) D bs n'"
    using Cons(2) by (simp add: b fun_upd_twist[OF pn(1)] del: fun_upd_apply)
  from Cons(1)[OF this _ pn(2)] show ?case
    using Cons(2,3) \<chi> by (simp add: b fun_upd_twist[OF pn(1)] del: fun_upd_apply)
qed simp

text \<open>Below a freeze, the definitions of level @{text D} stay and the others move on.\<close>

lemma bnds_ok_split:
  "bnds_ok \<Lambda> n (Suc D) bs n' \<Longrightarrow> \<forall>pn. later n pn \<longrightarrow> \<Lambda> pn = None \<Longrightarrow>
    bnds_ok \<Lambda> n D (filter (\<lambda>(l, _). l < D) bs) n' \<and>
    bnds_ok (exts (filter (\<lambda>(l, _). l < D) bs) \<Lambda>) n (Suc D) (filter (\<lambda>(l, _). \<not> l < D) bs) n' \<and>
    exts (filter (\<lambda>(l, _). \<not> l < D) bs) (exts (filter (\<lambda>(l, _). l < D) bs) \<Lambda>) = exts bs \<Lambda>"
proof (induct bs arbitrary: \<Lambda> n)
  case (Cons b bs)
  obtain l k \<chi> where b: "b = (l, k, \<chi>)"
    by (cases b)
  let ?q = "(float_name L k, Formula.nfv \<chi>)"
  let ?up = "filter (\<lambda>(l, _). l < D) bs" and ?here = "filter (\<lambda>(l, _). \<not> l < D) bs"
  have k: "n \<le> k" "l \<le> D" and \<chi>: "\<forall>pn\<in>preds \<chi>. \<exists>m\<le>l. \<Lambda> pn = Some m"
    using Cons(2) by (auto simp: b)
  have "bnds_ok (\<Lambda>(?q \<mapsto> l)) (Suc k) (Suc D) bs n'" "\<forall>pn. later (Suc k) pn \<longrightarrow> (\<Lambda>(?q \<mapsto> l)) pn = None"
    using Cons(2,3) by (auto simp: b dest: later_mono[where n=n])
  note IH = Cons(1)[OF this, THEN conjunct1] Cons(1)[OF this, THEN conjunct2, THEN conjunct1]
    Cons(1)[OF this, THEN conjunct2, THEN conjunct2]
  show ?case
  proof (cases "l < D")
    case True
    then show ?thesis
      using IH k \<chi> by (auto simp: b simp del: fun_upd_apply intro: bnds_ok_mono)
  next
    case False
    with k have l: "l = D"
      by simp
    then have up: "bnds_ok \<Lambda> (Suc k) D ?up n'" "exts ?up (\<Lambda>(?q \<mapsto> D)) = (exts ?up \<Lambda>)(?q \<mapsto> D)"
      using bnds_ok_upd[of \<Lambda> ?q D "Suc k" D ?up n'] IH(1) by (auto simp del: fun_upd_apply)
    have "exts ?up \<Lambda> pn = \<Lambda> pn" if "pn \<in> preds \<chi>" for pn
      using exts_old[OF up(1), of pn] Cons(3) \<chi> that k(1) by (fastforce dest: later_mono[of "Suc k" _ n])
    then show ?thesis
      using IH up k \<chi> l by (auto simp: b simp del: fun_upd_apply intro: bnds_ok_mono)
  qed
qed simp

subsection \<open>Invariants\<close>

text \<open>The binders of the original formula have short names.  The environment @{text \<rho>} of the traversal
  maps its predicates to names in the new formula, with their levels.\<close>

definition env_ok :: "nat \<Rightarrow> nat \<Rightarrow> lenv \<Rightarrow> Formula.name set \<Rightarrow> (Formula.name \<times> nat) set \<Rightarrow>
    (Formula.name \<times> nat \<rightharpoonup> nat) \<Rightarrow> bool" where
  "env_ok n D \<rho> N A \<Lambda> \<longleftrightarrow> (\<forall>p\<in>N. name_len p \<le> L) \<and> (\<forall>pn. later n pn \<longrightarrow> \<Lambda> pn = None) \<and>
     (\<forall>pn m. \<Lambda> pn = Some m \<longrightarrow> m \<le> D) \<and>
     (\<forall>pn\<in>A. \<Lambda> (new_name \<rho> pn) = Some (snd (look \<rho> pn)) \<and>
       (fst (look \<rho> pn) = fst pn \<or> later 0 (look \<rho> pn)))"

lemma env_ok_mono: "env_ok n D \<rho> N A \<Lambda> \<Longrightarrow> N' \<subseteq> N \<Longrightarrow> A' \<subseteq> A \<Longrightarrow> env_ok n D \<rho> N' A' \<Lambda>"
  unfolding env_ok_def by blast

lemma env_ok_later: "env_ok n D \<rho> N A \<Lambda> \<Longrightarrow> pn \<in> dom \<Lambda> \<Longrightarrow> \<not> later n pn"
  unfolding env_ok_def by auto

lemma env_ok_exts: "env_ok n D \<rho> N A \<Lambda> \<Longrightarrow> bnds_ok \<Lambda> n D bs n' \<Longrightarrow> env_ok n' D \<rho> N A (exts bs \<Lambda>)"
proof (induct bs arbitrary: \<Lambda> n)
  case Nil
  then show ?case
    by (auto simp: env_ok_def dest: later_mono[where n=n])
next
  case (Cons b bs)
  obtain l k \<chi> where b: "b = (l, k, \<chi>)"
    by (cases b)
  have "env_ok (Suc k) D \<rho> N A (\<Lambda>((float_name L k, Formula.nfv \<chi>) \<mapsto> l))"
    using Cons(2,3) unfolding env_ok_def by (auto simp: b dest: later_mono[where n=n])
  then show ?case
    using Cons(1) Cons(3) by (simp add: b del: fun_upd_apply)
qed

lemma new_name_neq: "env_ok n D \<rho> N A \<Lambda> \<Longrightarrow> pn \<in> A \<Longrightarrow> pn \<noteq> (p, k) \<Longrightarrow> name_len p \<le> L \<Longrightarrow> new_name \<rho> pn \<noteq> (p, k)"
  using not_later[of p 0] by (cases pn) (auto simp: env_ok_def later_def)

lemma env_ok_bind:
  assumes "env_ok n D \<rho> N (A - {(p, k)}) \<Lambda>" "name_len p \<le> L" "D \<le> D'"
  shows "env_ok n D' (((p, k), (p, D')) # \<rho>) N A (\<Lambda>((p, k) \<mapsto> D'))"
  using assms new_name_neq[OF assms(1) _ _ assms(2)] not_later[OF assms(2)]
  by (fastforce simp: env_ok_def intro: order_trans)

lemma env_ok_let:
  assumes "env_ok n D \<rho> N (A - {(p, k)}) \<Lambda>" "\<Lambda> (float_name L k', k) = Some m"
  shows "env_ok n D (((p, k), (float_name L k', m)) # \<rho>) N A \<Lambda>"
  using assms by (simp add: env_ok_def)

text \<open>An environment for the original formula and one for the new formula.\<close>

definition link :: "lenv \<Rightarrow> (Formula.name \<times> nat) set \<Rightarrow> (Formula.name \<times> nat \<rightharpoonup> 'd) \<Rightarrow>
    (Formula.name \<times> nat \<rightharpoonup> 'd) \<Rightarrow> bool" where
  "link \<rho> A V W \<longleftrightarrow> (\<forall>pn\<in>A. W (new_name \<rho> pn) = V pn \<and> (fst (look \<rho> pn) \<noteq> fst pn \<longrightarrow> V pn \<noteq> None))"

lemma link_mono: "link \<rho> A V W \<Longrightarrow> A' \<subseteq> A \<Longrightarrow> link \<rho> A' V W"
  unfolding link_def by blast

lemma link_bind:
  assumes "link \<rho> (A - {(p, k)}) V W" "env_ok n D \<rho> N (A - {(p, k)}) \<Lambda>" "name_len p \<le> L"
  shows "link (((p, k), (p, D')) # \<rho>) A (V((p, k) \<mapsto> x)) (W((p, k) \<mapsto> x))"
  using assms(1) new_name_neq[OF assms(2) _ _ assms(3)] by (auto simp: link_def)

end

subsection \<open>Free variables\<close>

lemma cand_SomeD:
  assumes "cand D \<rho> \<phi> = Some (m, \<chi>, vs)"
  shows "m = level \<rho> \<phi>" "m < D" "\<chi> = map_vars (var_pos vs) \<phi>" "set vs = Formula.fv \<phi>"
    "safe_formula \<chi>" "Formula.nfv \<chi> = length vs" "{0..<length vs} \<subseteq> Formula.fv \<chi>"
  using assms by (auto simp: cand_def Let_def fv_renumber[OF refl] nfv_renumber[OF refl]
      simp del: fv_map_vars split: if_splits)

lemma fvi_cand:
  assumes "cand D \<rho> \<phi> = Some (m, \<chi>, vs)"
  shows "Formula.fvi b (Formula.Pred p (map Formula.Var vs)) = Formula.fvi b \<phi>"
  unfolding set_eq_iff Formula.fvi_iff_fv[of _ b] using cand_SomeD(4)[OF assms] by simp

lemma fvi_flt:
  fixes \<phi> :: "'t Formula.formula" and l :: "'t Formula.formula list" and r :: "'t Formula.formula Regex.regex"
  shows "case flt L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow> \<forall>b. Formula.fvi b \<phi>' = Formula.fvi b \<phi>"
  "case flt_in L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow> \<forall>b. Formula.fvi b \<phi>' = Formula.fvi b \<phi>"
  "case flt_list L n D \<rho> l of (n', bs, l') \<Rightarrow> \<forall>b. (\<Union>\<phi>\<in>set l'. Formula.fvi b \<phi>) = (\<Union>\<phi>\<in>set l. Formula.fvi b \<phi>)"
  "case flt_regex L n D \<rho> r of (n', bs, r') \<Rightarrow> \<forall>b. Regex.fv_regex (Formula.fvi b) r' = Regex.fv_regex (Formula.fvi b) r"
proof (induction n D \<rho> \<phi> and n D \<rho> \<phi> and n D \<rho> l and n D \<rho> r rule: flt_flt_in_flt_list_flt_regex.induct[where L=L])
  case (1 n D \<rho> \<phi>)
  show ?case
  proof (cases "cand D \<rho> \<phi>")
    case None
    then show ?thesis
      using 1(1) by (simp add: flt.simps)
  next
    case (Some x)
    then obtain m \<chi> vs where x: "cand D \<rho> \<phi> = Some (m, \<chi>, vs)"
      by (cases x) auto
    show ?thesis
      unfolding flt.simps[of _ _ _ _ \<phi>] x
      by (simp del: Formula.fvi.simps add: fvi_cand[OF x] split: prod.split)
  qed
next
  case (23 n D \<rho> \<phi> l)
  obtain n1 b1 \<phi>' where e1: "flt L n D \<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D \<rho> \<phi>")
  obtain n2 b2 l' where e2: "flt_list L n1 D \<rho> l = (n2, b2, l')"
    by (cases "flt_list L n1 D \<rho> l")
  show ?case
    using 23(1) 23(2)[OF e1[symmetric] refl refl] by (simp add: e1 e2)
qed (auto simp: Let_def split: prod.splits)

lemma nfv_eqI: "\<forall>b. Formula.fvi b \<phi>' = Formula.fvi b \<phi> \<Longrightarrow> Formula.nfv \<phi>' = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)


lemma flt_fvi:
  "flt L n D \<rho> \<phi> = (n', bs, \<phi>') \<Longrightarrow> Formula.fvi b \<phi>' = Formula.fvi b \<phi>"
  "flt L n D \<rho> \<phi> = (n', bs, \<phi>') \<Longrightarrow> Formula.nfv \<phi>' = Formula.nfv \<phi>"
  "flt_in L n D \<rho> \<phi> = (n', bs, \<phi>') \<Longrightarrow> Formula.nfv \<phi>' = Formula.nfv \<phi>"
  using fvi_flt(1)[of \<phi> L n D \<rho>] fvi_flt(2)[of \<phi> L n D \<rho>] by (auto intro: nfv_eqI)

lemma rel_regex_iffs:
  "Regex.rel_regex R (Regex.Skip k) x \<longleftrightarrow> x = Regex.Skip k"
  "Regex.rel_regex R (Regex.Test \<phi>) x \<longleftrightarrow> (\<exists>y. x = Regex.Test y \<and> R \<phi> y)"
  "Regex.rel_regex R (Regex.Plus r s) x \<longleftrightarrow> (\<exists>y z. x = Regex.Plus y z \<and> Regex.rel_regex R r y \<and> Regex.rel_regex R s z)"
  "Regex.rel_regex R (Regex.Times r s) x \<longleftrightarrow> (\<exists>y z. x = Regex.Times y z \<and> Regex.rel_regex R r y \<and> Regex.rel_regex R s z)"
  "Regex.rel_regex R (Regex.Star r) x \<longleftrightarrow> (\<exists>y. x = Regex.Star y \<and> Regex.rel_regex R r y)"
  by (cases x; auto)+

subsection \<open>Preservation of the meaning\<close>

context compositional
begin

context
  fixes L :: nat
  notes split_paired_All[simp del] split_paired_Ex[simp del]
begin

text \<open>Evaluation of the definitions @{text bs} turns the environment @{text V} into @{text W}.\<close>

primrec upd :: "(Formula.name \<times> nat \<rightharpoonup> 'd) \<Rightarrow> 't bnd list \<Rightarrow> (Formula.name \<times> nat \<rightharpoonup> 'd) \<Rightarrow> bool" where
  "upd V [] W \<longleftrightarrow> W = V"
| "upd V (b # bs) W \<longleftrightarrow> (case b of (l, k, \<chi>) \<Rightarrow>
     \<exists>y. ev V \<chi> y \<and> upd (V((float_name L k, Formula.nfv \<chi>) \<mapsto> tab (Formula.nfv \<chi>) y)) bs W)"

lemma ev_lets: "ev V (lets L bs \<phi>) x \<longleftrightarrow> (\<exists>W. upd V bs W \<and> ev W \<phi> x)"
proof (induct bs arbitrary: V)
  case (Cons b bs)
  then show ?case
    by (cases b) (auto simp: ev_Let simp del: fun_upd_apply)
qed simp

lemma upd_append: "upd V (b1 @ b2) W \<longleftrightarrow> (\<exists>V'. upd V b1 V' \<and> upd V' b2 W)"
  by (induct b1 arbitrary: V) (auto split: prod.splits)

lemma upd_old: "upd V bs W \<Longrightarrow> bnds_ok L \<Lambda> n D bs n' \<Longrightarrow> \<not> later L n pn \<Longrightarrow> W pn = V pn"
proof (induct bs arbitrary: V \<Lambda> n)
  case (Cons b bs)
  obtain l k \<chi> where b: "b = (l, k, \<chi>)"
    by (cases b)
  have "pn \<noteq> (float_name L k, Formula.nfv \<chi>)" "\<not> later L (Suc k) pn"
    using Cons(3,4) by (auto simp: b dest: later_mono[where n=n])
  then show ?case
    using Cons(1)[of _ _ "Suc k"] Cons(2,3) by (fastforce simp: b)
qed simp

lemma link_upd:
  assumes "link \<rho> A V W" "env_ok L n D \<rho> N A \<Lambda>" "bnds_ok L \<Lambda> n D bs n'" "upd W bs W'"
  shows "link \<rho> A V W'"
proof -
  have "W' (new_name \<rho> pn) = W (new_name \<rho> pn)" if "pn \<in> A" for pn
    using assms(2) that by (intro upd_old[OF assms(4,3)] env_ok_later[OF assms(2)]) (auto simp: env_ok_def)
  then show ?thesis
    using assms(1) by (simp add: link_def)
qed

text \<open>Definitions move out of a context @{text F} if each single one does.\<close>

lemma lets_out:
  assumes "\<And>V s \<chi> \<phi>. Formula.nfv \<phi> = c \<Longrightarrow> (s, Formula.nfv \<chi>) \<notin> A \<Longrightarrow> preds \<chi> \<inter> B = {} \<Longrightarrow>
      ev V (F (Formula.Let s \<chi> \<phi>)) x \<Longrightarrow> ev V (Formula.Let s \<chi> (F \<phi>)) x"
    and "Formula.nfv \<phi> = c"
  shows "\<forall>(l, k, \<chi>)\<in>set bs. (float_name L k, Formula.nfv \<chi>) \<notin> A \<and> preds \<chi> \<inter> B = {} \<Longrightarrow>
    ev V (F (lets L bs \<phi>)) x \<Longrightarrow> ev V (lets L bs (F \<phi>)) x"
proof (induct bs arbitrary: V)
  case (Cons b bs)
  obtain l k \<chi> where b: "b = (l, k, \<chi>)"
    by (cases b)
  have "ev V (Formula.Let (float_name L k) \<chi> (F (lets L bs \<phi>))) x"
    using Cons(2,3) assms(2) by (intro assms(1)) (auto simp: b)
  then show ?case
    using Cons(1,2) by (auto simp: b ev_Let)
qed simp

lemma ev_split:
  "bnds_ok L \<Lambda> n (Suc D) bs n' \<Longrightarrow> \<forall>pn. later L n pn \<longrightarrow> \<Lambda> pn = None \<Longrightarrow> ev V (lets L bs \<phi>) x \<Longrightarrow>
    ev V (lets L (filter (\<lambda>(l, _). l < D) bs) (lets L (filter (\<lambda>(l, _). \<not> l < D) bs) \<phi>)) x"
proof (induct bs arbitrary: \<Lambda> n V)
  case (Cons b bs)
  obtain l k \<chi> where b: "b = (l, k, \<chi>)"
    by (cases b)
  let ?q = "(float_name L k, Formula.nfv \<chi>)"
  let ?up = "filter (\<lambda>(l, _). l < D) bs" and ?here = "filter (\<lambda>(l, _). \<not> l < D) bs"
  have k: "n \<le> k" and \<chi>: "\<forall>pn\<in>preds \<chi>. pn \<in> dom \<Lambda>" and bs: "bnds_ok L (\<Lambda>(?q \<mapsto> l)) (Suc k) (Suc D) bs n'"
    and fresh: "\<forall>pn. later L (Suc k) pn \<longrightarrow> (\<Lambda>(?q \<mapsto> l)) pn = None"
    using Cons(2,3) by (auto simp: b dest: later_mono[where n=n])
  have let_up: "ev V (Formula.Let (float_name L k) \<chi> (lets L ?up (lets L ?here \<phi>))) x"
    using Cons(1)[OF bs fresh] Cons(4) by (auto simp: b ev_Let)
  show ?case
  proof (cases "l < D")
    case True
    then show ?thesis
      using let_up by (simp add: b)
  next
    case False
    have "?q \<notin> preds \<chi>'" "(float_name L k', Formula.nfv \<chi>') \<notin> insert ?q (preds \<chi>)" if "(l', k', \<chi>') \<in> set ?up" for l' k' \<chi>'
    proof -
      from that have b': "(l', k', \<chi>') \<in> set bs" "l' < l"
        using False by auto
      show "?q \<notin> preds \<chi>'"
        using bnds_ok_preds[OF bs b'(1), of ?q] b'(2) by auto
      show "(float_name L k', Formula.nfv \<chi>') \<notin> insert ?q (preds \<chi>)"
        using bnds_ok_bnd[OF bs b'(1)] \<chi> Cons(3) k by auto
    qed
    then have "ev V (lets L ?up (Formula.Let (float_name L k) \<chi> (lets L ?here \<phi>))) x"
      using movable_Let[unfolded movable_def] let_up
      by (intro lets_out[where F="Formula.Let (float_name L k) \<chi>" and A="insert ?q (preds \<chi>)" and B="{?q}", OF _ refl]) auto
    then show ?thesis
      using False by (simp add: b)
  qed
qed simp

text \<open>@{text sim} describes the result of the traversal of a formula, a list or a regular expression.
  It has the free predicates @{text A} and the binders @{text N}, and its meaning is @{text P}.  The
  result has the predicates @{text A'} and the meaning @{text P'}, after evaluation of the
  definitions @{text bs}.\<close>

definition sim where
  "sim n D \<rho> N A n' bs A' P P' \<longleftrightarrow>
     (\<forall>W W' x. (\<forall>pn\<in>A'. W pn = W' pn) \<longrightarrow> P' W x \<longrightarrow> P' W' x) \<and>
     (\<forall>\<Lambda>. env_ok L n D \<rho> N A \<Lambda> \<longrightarrow> bnds_ok L \<Lambda> n D bs n' \<and> A' \<subseteq> dom (exts L bs \<Lambda>) \<and>
       (\<forall>V W x. link \<rho> A V W \<longrightarrow> P V x \<longrightarrow> (\<exists>W'. upd W bs W' \<and> P' W' x)))"

lemma sim_local: "sim n D \<rho> N A n' bs A' P P' \<Longrightarrow> \<forall>pn\<in>A'. W pn = W' pn \<Longrightarrow> P' W x \<Longrightarrow> P' W' x"
  unfolding sim_def by blast

lemma sim_ok:
  assumes "sim n D \<rho> N A n' bs A' P P'" "env_ok L n D \<rho> N A \<Lambda>"
  shows "bnds_ok L \<Lambda> n D bs n'" "A' \<subseteq> dom (exts L bs \<Lambda>)" "env_ok L n' D \<rho> N A (exts L bs \<Lambda>)"
    "link \<rho> A V W \<Longrightarrow> P V x \<Longrightarrow> \<exists>W'. upd W bs W' \<and> P' W' x"
  using assms env_ok_exts[OF assms(2)] unfolding sim_def by blast+

lemma sim_unary:
  assumes "sim n D \<rho> N A n' bs A' P1 P1'"
    and "\<And>V x. P V x \<Longrightarrow> \<exists>y. P1 V y \<and> (\<forall>W. P1' W y \<longrightarrow> P' W x)"
    and "\<And>W W' x. \<forall>pn\<in>A''. W pn = W' pn \<Longrightarrow> P' W x \<Longrightarrow> P' W' x" "A'' \<subseteq> A'"
  shows "sim n D \<rho> N A n' bs A'' P P'"
  using assms unfolding sim_def by (meson order_trans)

lemma sim_binary:
  assumes 1: "sim n D \<rho> N1 A1 n1 b1 A1' P1 P1'" and 2: "sim n1 D \<rho> N2 A2 n2 b2 A2' P2 P2'"
    and P: "\<And>V x. P V x \<Longrightarrow> \<exists>y z. P1 V y \<and> P2 V z \<and> (\<forall>W. P1' W y \<longrightarrow> P2' W z \<longrightarrow> P' W x)"
    and "\<And>W W' x. \<forall>pn\<in>A1' \<union> A2'. W pn = W' pn \<Longrightarrow> P' W x \<Longrightarrow> P' W' x"
  shows "sim n D \<rho> (N1 \<union> N2) (A1 \<union> A2) n2 (b1 @ b2) (A1' \<union> A2') P P'"
  unfolding sim_def
proof (intro conjI allI impI)
  fix \<Lambda>
  assume env: "env_ok L n D \<rho> (N1 \<union> N2) (A1 \<union> A2) \<Lambda>"
  note ok1 = sim_ok[OF 1 env_ok_mono[OF env Un_upper1 Un_upper1]]
  have env2: "env_ok L n1 D \<rho> N2 A2 (exts L b1 \<Lambda>)"
    by (rule env_ok_mono[OF env_ok_exts[OF env ok1(1)] Un_upper2 Un_upper2])
  note ok2 = sim_ok[OF 2 env2]
  show "bnds_ok L \<Lambda> n D (b1 @ b2) n2"
    by (rule bnds_ok_append[OF ok1(1) ok2(1)])
  show "A1' \<union> A2' \<subseteq> dom (exts L (b1 @ b2) \<Lambda>)"
    using ok1(2) ok2(2) dom_exts[of "exts L b1 \<Lambda>" L b2] by auto
  fix V W x
  assume lnk: "link \<rho> (A1 \<union> A2) V W" and "P V x"
  then obtain y z where yz: "P1 V y" "P2 V z" "\<And>W. P1' W y \<Longrightarrow> P2' W z \<Longrightarrow> P' W x"
    using P by blast
  obtain W1 where W1: "upd W b1 W1" "P1' W1 y"
    using ok1(4)[OF link_mono[OF lnk Un_upper1] yz(1)] by blast
  have "link \<rho> A2 V W1"
    by (rule link_mono[OF link_upd[OF lnk env ok1(1) W1(1)] Un_upper2])
  then obtain W2 where W2: "upd W1 b2 W2" "P2' W2 z"
    using ok2(4)[OF _ yz(2)] by blast
  have "P1' W2 y"
    using ok1(2) by (intro sim_local[OF 1 _ W1(2)] ballI upd_old[OF W2(1) ok2(1), symmetric] env_ok_later[OF env2]) blast
  then show "\<exists>W'. upd W (b1 @ b2) W' \<and> P' W' x"
    using W1(1) W2 yz(3) by (auto simp: upd_append)
qed (rule assms(4))

text \<open>The traversal of a definition of level @{text m} continues at that level.\<close>

lemma sim_define:
  assumes 1: "sim n m \<rho> N A n1 b1 (preds \<phi>') P (\<lambda>V. ev V \<phi>')"
    and m: "\<forall>pn\<in>A. snd (look \<rho> pn) \<le> m" "m < D"
  shows "sim n D \<rho> N A (Suc n1) (b1 @ [(m, n1, \<phi>')]) {(float_name L n1, Formula.nfv \<phi>')} P
    (\<lambda>V y. V (float_name L n1, Formula.nfv \<phi>') = Some (tab (Formula.nfv \<phi>') y))"
  unfolding sim_def
proof (intro conjI allI impI)
  fix \<Lambda>
  assume env: "env_ok L n D \<rho> N A \<Lambda>"
  let ?\<Lambda> = "\<Lambda> |` {pn. \<exists>l\<le>m. \<Lambda> pn = Some l}"
  have env1: "env_ok L n m \<rho> N A ?\<Lambda>"
    using env m(1) by (auto simp: env_ok_def restrict_map_def)
  note ok = sim_ok[OF 1 env1]
  have le: "?\<Lambda> \<subseteq>\<^sub>m \<Lambda>"
    by (auto simp: map_le_def restrict_map_def split: if_splits)
  have b1: "bnds_ok L \<Lambda> n D b1 n1"
    by (rule bnds_ok_mono[OF ok(1) le]) (use m(2) in simp_all)
  have "\<exists>l\<le>m. exts L b1 \<Lambda> pn = Some l" if pn: "pn \<in> preds \<phi>'" for pn
  proof -
    obtain l where l: "exts L b1 ?\<Lambda> pn = Some l"
      using pn ok(2) by blast
    moreover have "exts L b1 \<Lambda> pn = Some l"
      by (rule exts_mono_Some[OF le l])
    moreover have "l \<le> m"
      using ok(3) l unfolding env_ok_def by blast
    ultimately show ?thesis
      by blast
  qed
  with b1 show "bnds_ok L \<Lambda> n D (b1 @ [(m, n1, \<phi>')]) (Suc n1)"
    using m(2) by (intro bnds_ok_append) auto
  show "{(float_name L n1, Formula.nfv \<phi>')} \<subseteq> dom (exts L (b1 @ [(m, n1, \<phi>')]) \<Lambda>)"
    by simp
  show "\<exists>W'. upd W (b1 @ [(m, n1, \<phi>')]) W' \<and> W' (float_name L n1, Formula.nfv \<phi>') = Some (tab (Formula.nfv \<phi>') y)"
    if "link \<rho> A V W" "P V y" for V W y
    using ok(4)[OF that] by (fastforce simp: upd_append)
qed simp

lemma sim_let:
  assumes 1: "sim n m \<rho> N1 (preds \<phi>) n1 b1 (preds \<phi>') (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V \<phi>')"
    and 2: "sim (Suc n1) D (((p, Formula.nfv \<phi>), (float_name L n1, m)) # \<rho>) N2 (preds \<psi>) n2 b2 (preds \<psi>') (\<lambda>V. ev V \<psi>) (\<lambda>V. ev V \<psi>')"
    and m: "\<forall>pn\<in>preds \<phi>. snd (look \<rho> pn) \<le> m" "m < D" and nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
  shows "sim n D \<rho> (insert p (N1 \<union> N2)) (preds (Formula.Let p \<phi> \<psi>)) n2 (b1 @ (m, n1, \<phi>') # b2) (preds \<psi>')
    (\<lambda>V. ev V (Formula.Let p \<phi> \<psi>)) (\<lambda>V. ev V \<psi>')"
  unfolding sim_def
proof (intro conjI allI impI)
  let ?b = "b1 @ [(m, n1, \<phi>')]" and ?\<rho> = "((p, Formula.nfv \<phi>), (float_name L n1, m)) # \<rho>"
  fix \<Lambda>
  assume env: "env_ok L n D \<rho> (insert p (N1 \<union> N2)) (preds (Formula.Let p \<phi> \<psi>)) \<Lambda>"
  note ok1 = sim_ok[OF sim_define[OF 1 m] env_ok_mono[OF env subset_insertI2[OF Un_upper1]]]
  have env': "env_ok L (Suc n1) D \<rho> (insert p (N1 \<union> N2)) (preds (Formula.Let p \<phi> \<psi>)) (exts L ?b \<Lambda>)"
    by (rule env_ok_exts[OF env ok1(1)]) auto
  have "env_ok L (Suc n1) D ?\<rho> N2 (preds \<psi>) (exts L ?b \<Lambda>)"
    using env_ok_let[OF env_ok_mono[OF env', of N2 "preds \<psi> - {(p, Formula.nfv \<phi>)}"], of n1 m] by (auto simp: nfv)
  note ok2 = sim_ok[OF 2 this]
  show "bnds_ok L \<Lambda> n D (b1 @ (m, n1, \<phi>') # b2) n2"
    using bnds_ok_append[OF ok1(1) ok2(1)] by simp
  show "preds \<psi>' \<subseteq> dom (exts L (b1 @ (m, n1, \<phi>') # b2) \<Lambda>)"
    using ok2(2) by simp
  fix V W x
  assume lnk: "link \<rho> (preds (Formula.Let p \<phi> \<psi>)) V W" and "ev V (Formula.Let p \<phi> \<psi>) x"
  then obtain y where y: "ev V \<phi> y" "ev (V((p, Formula.nfv \<phi>) \<mapsto> tab (Formula.nfv \<phi>) y)) \<psi> x"
    by (auto simp: ev_Let)
  obtain W1 where W1: "upd W ?b W1" "W1 (float_name L n1, Formula.nfv \<phi>') = Some (tab (Formula.nfv \<phi>') y)"
    using ok1(4)[OF _ link_mono[OF lnk] y(1)] by auto
  have "link \<rho> (preds (Formula.Let p \<phi> \<psi>)) V W1"
    by (rule link_upd[OF lnk env ok1(1) W1(1)]) auto
  then have "link ?\<rho> (preds \<psi>) (V((p, Formula.nfv \<phi>) \<mapsto> tab (Formula.nfv \<phi>) y)) W1"
    using W1(2) by (auto simp: link_def nfv)
  then obtain W2 where "upd W1 b2 W2" "ev W2 \<psi>' x"
    using ok2(4) y(2) by blast
  with W1(1) show "\<exists>W'. upd W (b1 @ (m, n1, \<phi>') # b2) W' \<and> ev W' \<psi>' x"
    using upd_append[of W ?b b2 W2] by auto
qed (rule ev_preds)

text \<open>The binders.  The second operand is traversed below @{text D'} freezes, which is one more than
  @{text D} for a freeze.  Its definitions of level @{text D} stay in front of the operator.\<close>

lemma sim_binder:
  assumes 1: "sim n D (if r then ((p, k), (p, D)) # \<rho> else \<rho>) N1 (preds \<phi>) n1 b1 (preds \<phi>') (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V \<phi>')"
    and 2: "sim n1 D' (((p, k), (p, D')) # \<rho>) N2 (preds \<psi>) n2 b2 (preds \<psi>') (\<lambda>V. ev V \<psi>) (\<lambda>V. ev V \<psi>')"
    and D': "D' = D \<or> D' = Suc D \<and> \<not> r" and k: "Formula.nfv \<phi> = k" "Formula.nfv \<phi>' = k"
    and F: "binding ev r F" "movable ev r F"
      "\<And>\<phi> \<psi>. preds (F p \<phi> \<psi>) = (if r then preds \<phi> \<union> preds \<psi> - {(p, Formula.nfv \<phi>)} else preds \<phi> \<union> (preds \<psi> - {(p, Formula.nfv \<phi>)}))"
    and up: "\<And>\<Lambda>. bnds_ok L \<Lambda> n1 D' b2 n2 \<Longrightarrow> up = filter (\<lambda>(l, _). l < D) b2 \<and> here = filter (\<lambda>(l, _). \<not> l < D) b2"
  shows "sim n D \<rho> (insert p (N1 \<union> N2)) (preds (F p \<phi> \<psi>)) n2 (b1 @ up) (preds (lets L here (F p \<phi>' \<psi>')))
    (\<lambda>V. ev V (F p \<phi> \<psi>)) (\<lambda>V. ev V (lets L here (F p \<phi>' \<psi>')))"
  unfolding sim_def
proof (intro conjI allI impI)
  let ?p = "(p, k)" and ?N = "insert p (N1 \<union> N2)" and ?A = "preds (F p \<phi> \<psi>)"
  fix \<Lambda>
  assume env: "env_ok L n D \<rho> ?N ?A \<Lambda>"
  have p: "name_len p \<le> L" and fresh: "\<forall>pn. later L n pn \<longrightarrow> \<Lambda> pn = None"
    using env by (auto simp: env_ok_def)
  have sub: "N1 \<subseteq> ?N" "N2 \<subseteq> ?N" "preds \<phi> - {?p} \<subseteq> ?A" "preds \<psi> - {?p} \<subseteq> ?A" "\<not> r \<Longrightarrow> preds \<phi> \<subseteq> ?A"
    by (auto simp: F(3) k)
  note np = not_later[OF p, of _ k]
  have env1: "env_ok L n D (if r then ((p, k), (p, D)) # \<rho> else \<rho>) N1 (preds \<phi>) (scope r \<Lambda> ?p D)"
    using env_ok_bind[OF env_ok_mono[OF env sub(1,3)] p order_refl] env_ok_mono[OF env sub(1,5)]
    by (auto simp: scope_def)
  note ok1 = sim_ok[OF 1 env1]
  have less1: "\<forall>(l, k, \<chi>)\<in>set b1. l < D"
    using bnds_ok_bnd[OF ok1(1)] by auto
  have b1: "bnds_ok L \<Lambda> n D b1 n1" and e1: "exts L b1 (scope r \<Lambda> ?p D) = scope r (exts L b1 \<Lambda>) ?p D"
    using ok1(1) bnds_ok_upd[OF _ less1 np] by (auto simp: scope_def simp del: fun_upd_apply split: if_splits)
  note env' = env_ok_exts[OF env b1]
  have n1: "n \<le> n1"
    by (rule bnds_ok_le[OF b1])
  have "env_ok L n1 D \<rho> N2 (preds \<psi> - {?p}) \<Lambda>"
    using env n1 by (auto simp: env_ok_def F(3) k dest: later_mono[where n=n])
  then have env2: "env_ok L n1 D' (((p, k), (p, D')) # \<rho>) N2 (preds \<psi>) (\<Lambda>(?p \<mapsto> D'))"
    by (rule env_ok_bind[OF _ p]) (use D' in auto)
  note ok2 = sim_ok[OF 2 env2] and le = map_le_exts[OF b1 fresh]
  have b2: "bnds_ok L \<Lambda> n1 D' b2 n2" and e2: "exts L b2 (\<Lambda>(?p \<mapsto> D')) = (exts L b2 \<Lambda>)(?p \<mapsto> D')"
    using bnds_ok_upd[OF ok2(1)] bnds_ok_bnd[OF ok2(1)] np by auto
  have b2': "bnds_ok L (exts L b1 \<Lambda>) n1 (Suc D) b2 n2"
    by (rule bnds_ok_mono[OF b2 le]) (use D' in auto)
  have fresh': "\<forall>pn. later L n1 pn \<longrightarrow> exts L b1 \<Lambda> pn = None"
    using env' by (simp add: env_ok_def)
  note split = bnds_ok_split[OF b2' fresh', folded conjunct1[OF up[OF b2]] conjunct2[OF up[OF b2]]]
  show "bnds_ok L \<Lambda> n D (b1 @ up) n2"
    using bnds_ok_append[OF b1] split by blast
  have \<phi>': "preds \<phi>' \<subseteq> (if r then {?p} else {}) \<union> dom (exts L b1 \<Lambda>)" and \<psi>': "preds \<psi>' \<subseteq> insert ?p (dom (exts L b2 \<Lambda>))"
    using ok1(2) ok2(2) unfolding e1 e2 by (auto simp: scope_def split: if_splits)
  then have "preds (F p \<phi>' \<psi>') \<subseteq> dom (exts L b1 \<Lambda>) \<union> dom (exts L b2 \<Lambda>)"
    by (simp add: F(3) k split: if_splits) blast+
  also have "\<dots> \<subseteq> dom (exts L b2 (exts L b1 \<Lambda>))"
    using dom_exts[of "exts L b1 \<Lambda>" L b2] map_le_implies_dom_le[OF exts_mono[OF le, of L b2]] by blast
  finally have "preds (F p \<phi>' \<psi>') \<subseteq> dom (exts L here (exts L up (exts L b1 \<Lambda>)))"
    using split by simp
  then show "preds (lets L here (F p \<phi>' \<psi>')) \<subseteq> dom (exts L (b1 @ up) \<Lambda>)"
    using preds_lets[of L "exts L up (exts L b1 \<Lambda>)" n1 "Suc D" here n2 "F p \<phi>' \<psi>'"] split by simp
  fix V W x
  assume lnk: "link \<rho> ?A V W" and x: "ev V (F p \<phi> \<psi>) x"
  have "ev W (F p (lets L b1 \<phi>') (lets L b2 \<psi>')) x"
  proof (rule F(1)[unfolded binding_def, rule_format, OF _ _ _ x])
    fix u y
    assume y: "ev (scope r V (p, Formula.nfv \<phi>) u) \<phi> y"
    have "link (if r then ((p, k), (p, D)) # \<rho> else \<rho>) (preds \<phi>) (scope r V ?p u) (scope r W ?p u)"
      using link_bind[OF link_mono[OF lnk sub(3)] env_ok_mono[OF env sub(1,3)] p] link_mono[OF lnk sub(5)]
      by (auto simp: scope_def simp del: fun_upd_apply)
    then show "ev (scope r W (p, Formula.nfv \<phi>) u) (lets L b1 \<phi>') y"
      using ok1(4) y unfolding ev_lets k by blast
  next
    fix u y
    assume y: "ev (V((p, Formula.nfv \<phi>) \<mapsto> u)) \<psi> y"
    have "link (((p, k), (p, D')) # \<rho>) (preds \<psi>) (V(?p \<mapsto> u)) (W(?p \<mapsto> u))"
      by (rule link_bind[OF link_mono[OF lnk sub(4)] env_ok_mono[OF env sub(1,4)] p])
    then show "ev (W((p, Formula.nfv \<phi>) \<mapsto> u)) (lets L b2 \<psi>') y"
      using ok2(4) y unfolding ev_lets k by blast
  qed (simp add: k)
  moreover have "(float_name L i, Formula.nfv \<chi>) \<notin> insert ?p (preds (lets L b2 \<psi>')) \<and> preds \<chi> \<inter> (if r then {?p} else {}) = {}"
    if "(l, i, \<chi>) \<in> set b1" for l i \<chi>
  proof
    have "\<Lambda> (float_name L i, Formula.nfv \<chi>) = None" "(float_name L i, Formula.nfv \<chi>) \<noteq> ?p"
      using bnds_ok_bnd[OF b1 that] fresh np by auto
    then show "(float_name L i, Formula.nfv \<chi>) \<notin> insert ?p (preds (lets L b2 \<psi>'))"
      using preds_lets[OF ok2(1,2)] by auto
    show "preds \<chi> \<inter> (if r then {?p} else {}) = {}"
      using bnds_ok_bnd[OF b1 that] np bnds_ok_preds[OF ok1(1) that, of ?p] by (auto simp: scope_def)
  qed
  ultimately have "ev W (lets L b1 (F p \<phi>' (lets L b2 \<psi>'))) x"
    using F(2)[unfolded movable_def] k
    by (intro lets_out[where F="\<lambda>\<phi>. F p \<phi> (lets L b2 \<psi>')" and c=k and A="insert ?p (preds (lets L b2 \<psi>'))"
          and B="if r then {?p} else {}"]) (auto split: if_splits)
  then obtain W1 where W1: "upd W b1 W1" "ev W1 (F p \<phi>' (lets L b2 \<psi>')) x"
    by (auto simp: ev_lets)
  moreover have "(float_name L i, Formula.nfv \<chi>) \<notin> insert ?p (preds \<phi>') \<and> preds \<chi> \<inter> {?p} = {}"
    if "(l, i, \<chi>) \<in> set b2" for l i \<chi>
  proof
    have "exts L b1 \<Lambda> (float_name L i, Formula.nfv \<chi>) = None" "(float_name L i, Formula.nfv \<chi>) \<noteq> ?p"
      using bnds_ok_bnd[OF b2 that] fresh' np by auto
    then show "(float_name L i, Formula.nfv \<chi>) \<notin> insert ?p (preds \<phi>')"
      using \<phi>' by (auto split: if_splits)
    show "preds \<chi> \<inter> {?p} = {}"
      using bnds_ok_bnd[OF b2 that] np bnds_ok_preds[OF ok2(1) that, of ?p] by auto
  qed
  ultimately have "ev W1 (lets L b2 (F p \<phi>' \<psi>')) x"
    using F(2)[unfolded movable_def] k
    by (intro lets_out[where F="F p \<phi>'" and c="Formula.nfv \<psi>'" and A="insert ?p (preds \<phi>')" and B="{?p}"]) auto
  from ev_split[OF b2' fresh' this] have "ev W1 (lets L up (lets L here (F p \<phi>' \<psi>'))) x"
    using up[OF b2] by simp
  then show "\<exists>W'. upd W (b1 @ up) W' \<and> ev W' (lets L here (F p \<phi>' \<psi>')) x"
    using W1(1) unfolding ev_lets[of W1 up] upd_append by blast
qed (rule ev_preds)

lemma sim_leaf:
  assumes "\<And>V W x. link \<rho> A V W \<Longrightarrow> P V x \<Longrightarrow> P' W x" "\<And>W W' x. \<forall>pn\<in>A'. W pn = W' pn \<Longrightarrow> P' W x \<Longrightarrow> P' W' x"
    and "A' \<subseteq> new_name \<rho> ` A"
  shows "sim n D \<rho> N A n [] A' P P'"
  using assms unfolding sim_def env_ok_def by (auto simp: subset_iff) blast

lemma sim_const:
  "(\<And>V V' x. P V x \<Longrightarrow> P' V' x) \<Longrightarrow> (\<And>V V' x. P' V x \<Longrightarrow> P' V' x) \<Longrightarrow> sim n D \<rho> N {} n [] {} P P'"
  by (rule sim_leaf) auto

text \<open>The operators without binders.\<close>

lemma sim_op:
  assumes "sim n D \<rho> N A n' bs (preds \<phi>') P P'"
    and "\<And>V x. ev V \<phi> x \<Longrightarrow> \<exists>y. P V y \<and> (\<forall>W. P' W y \<longrightarrow> ev W \<phi>' x)"
  shows "sim n D \<rho> N A n' bs (preds \<phi>') (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V \<phi>')"
  by (rule sim_unary[OF assms(1)]) (use assms(2) ev_preds in blast)+

lemma sim_op1:
  assumes "sim n D \<rho> N A n' bs (preds \<phi>') (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V \<phi>')" "flt L n D \<rho> \<phi> = (n', bs, \<phi>')"
    and "unary ev F" "preds (F \<phi>') = preds \<phi>'"
  shows "sim n D \<rho> N A n' bs (preds \<phi>') (\<lambda>V. ev V (F \<phi>)) (\<lambda>V. ev V (F \<phi>'))"
proof (rule sim_op[where \<phi>="F \<phi>" and \<phi>'="F \<phi>'", unfolded assms(4), OF assms(1)])
  show "\<exists>y. ev V \<phi> y \<and> (\<forall>W. ev W \<phi>' y \<longrightarrow> ev W (F \<phi>') x)" if "ev V (F \<phi>) x" for V x
    using flt_fvi(1)[OF assms(2)] assms(3) that unfolding unary_def by blast
qed

lemma sim_ops:
  assumes "sim n D \<rho> N A n' bs (preds (F z')) (\<lambda>V. R (ev V) z) (\<lambda>V. R (ev V) z')"
    and "\<And>V z x. ev V (F z) x \<Longrightarrow> \<exists>y. R (ev V) z y \<and> (\<forall>V' z'. R (ev V') z' y \<longrightarrow> ev V' (F z') x)"
  shows "sim n D \<rho> N A n' bs (preds (F z')) (\<lambda>V. ev V (F z)) (\<lambda>V. ev V (F z'))"
  by (rule sim_op[OF assms(1)]) (use assms(2) in blast)

lemma sim_op2:
  assumes "sim n D \<rho> N1 A1 n1 b1 (preds \<phi>') (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V \<phi>')"
    and "sim n1 D \<rho> N2 A2 n2 b2 (preds \<psi>') (\<lambda>V. ev V \<psi>) (\<lambda>V. ev V \<psi>')"
    and "binary ev F" "preds (F \<phi>' \<psi>') = preds \<phi>' \<union> preds \<psi>'"
  shows "sim n D \<rho> (N1 \<union> N2) (A1 \<union> A2) n2 (b1 @ b2) (preds \<phi>' \<union> preds \<psi>') (\<lambda>V. ev V (F \<phi> \<psi>)) (\<lambda>V. ev V (F \<phi>' \<psi>'))"
proof (rule sim_binary[OF assms(1,2)])
  show "\<exists>y z. ev V \<phi> y \<and> ev V \<psi> z \<and> (\<forall>W. ev W \<phi>' y \<longrightarrow> ev W \<psi>' z \<longrightarrow> ev W (F \<phi>' \<psi>') x)" if "ev V (F \<phi> \<psi>) x" for V x
    using assms(3) that unfolding binary_def by blast
qed (use assms(4) ev_preds in auto)

lemma sim_cand:
  assumes "cand D \<rho> \<phi> = Some (m, \<chi>, vs)" "Formula.nfv \<chi>' = Formula.nfv \<chi>"
    and "sim n m \<rho> (set (pred_names \<chi>)) (preds \<chi>) n1 b1 (preds \<chi>') (\<lambda>V. ev V \<chi>) (\<lambda>V. ev V \<chi>')"
  shows "sim n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) (Suc n1) (b1 @ [(m, n1, \<chi>')]) {(float_name L n1, length vs)}
    (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V (Formula.Pred (float_name L n1) (map Formula.Var vs)))"
proof -
  note c = cand_SomeD[OF assms(1)]
  have "\<forall>pn\<in>preds \<phi>. snd (look \<rho> pn) \<le> m"
    using c(1) by (simp flip: level_le_iff)
  then have "sim n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) (Suc n1) (b1 @ [(m, n1, \<chi>')]) {(float_name L n1, length vs)}
      (\<lambda>V. ev V \<chi>) (\<lambda>V y. V (float_name L n1, length vs) = Some (tab (length vs) y))"
    using sim_define[OF assms(3) _ c(2)] assms(2) c(3,6) by simp
  then show ?thesis
  proof (rule sim_unary)
    show "\<exists>y. ev V \<chi> y \<and> (\<forall>W. W (float_name L n1, length vs) = Some (tab (length vs) y) \<longrightarrow>
        ev W (Formula.Pred (float_name L n1) (map Formula.Var vs)) x)" if "ev V \<phi> x" for V x
      using ev_vars[OF c(4) that] c(3) by blast
  qed (auto elim: ev_preds[rotated])
qed

lemma filter_level:
  "bnds_ok L \<Lambda> n D bs n' \<Longrightarrow> bs = filter (\<lambda>(l, _). l < D) bs \<and> [] = filter (\<lambda>(l, _). \<not> l < D) bs"
proof -
  assume "bnds_ok L \<Lambda> n D bs n'"
  then have "\<forall>b\<in>set bs. case b of (l, _) \<Rightarrow> l < D"
    by (auto dest: bnds_ok_bnd)
  then show ?thesis
    by (auto simp: case_prod_beta filter_empty_conv intro!: filter_True[symmetric])
qed

lemma sim_binder_id:
  assumes "sim n D (if r then ((p, k), (p, D)) # \<rho> else \<rho>) N1 (preds \<phi>) n1 b1 (preds \<phi>') (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V \<phi>')"
    and "sim n1 D (((p, k), (p, D)) # \<rho>) N2 (preds \<psi>) n2 b2 (preds \<psi>') (\<lambda>V. ev V \<psi>) (\<lambda>V. ev V \<psi>')"
    and "Formula.nfv \<phi> = k" "Formula.nfv \<phi>' = k" "binding ev r F" "movable ev r F"
    and "\<And>\<phi> \<psi>. preds (F p \<phi> \<psi>) = (if r then preds \<phi> \<union> preds \<psi> - {(p, Formula.nfv \<phi>)} else preds \<phi> \<union> (preds \<psi> - {(p, Formula.nfv \<phi>)}))"
  shows "sim n D \<rho> (insert p (N1 \<union> N2)) (preds (F p \<phi> \<psi>)) n2 (b1 @ b2) (preds (F p \<phi>' \<psi>'))
    (\<lambda>V. ev V (F p \<phi> \<psi>)) (\<lambda>V. ev V (F p \<phi>' \<psi>'))"
  using sim_binder[OF assms(1,2) disjI1[OF refl] assms(3-7) filter_level] by simp

lemma list_preds: "\<forall>pn\<in>\<Union> (preds ` set l). V pn = V' pn \<Longrightarrow> list_all2 (ev V) l ys \<Longrightarrow> list_all2 (ev V') l ys"
  by (erule list.rel_mono_strong) (auto elim: ev_preds[rotated])

lemma regex_preds: "\<forall>pn\<in>\<Union> (preds ` Regex.atms r). V pn = V' pn \<Longrightarrow> Regex.rel_regex (ev V) r s \<Longrightarrow> Regex.rel_regex (ev V') r s"
  by (erule regex.rel_mono_strong) (auto elim: ev_preds[rotated])

lemma sim_Cons:
  assumes "sim n D \<rho> N1 A1 n1 b1 (preds \<phi>') (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V \<phi>')"
    and "sim n1 D \<rho> N2 A2 n2 b2 (\<Union>\<phi>\<in>set l'. preds \<phi>) (\<lambda>V. list_all2 (ev V) l) (\<lambda>V. list_all2 (ev V) l')"
  shows "sim n D \<rho> (N1 \<union> N2) (A1 \<union> A2) n2 (b1 @ b2) (preds \<phi>' \<union> (\<Union>\<phi>\<in>set l'. preds \<phi>))
    (\<lambda>V. list_all2 (ev V) (\<phi> # l)) (\<lambda>V. list_all2 (ev V) (\<phi>' # l'))"
  by (rule sim_binary[OF assms]) (use list_preds[of "\<phi>' # l'"] in \<open>auto simp: list_all2_Cons1\<close>)

lemma sim_regex2:
  assumes "sim n D \<rho> N1 A1 n1 b1 (\<Union>\<phi>\<in>Regex.atms r'. preds \<phi>) (\<lambda>V. Regex.rel_regex (ev V) r) (\<lambda>V. Regex.rel_regex (ev V) r')"
    and "sim n1 D \<rho> N2 A2 n2 b2 (\<Union>\<phi>\<in>Regex.atms s'. preds \<phi>) (\<lambda>V. Regex.rel_regex (ev V) s) (\<lambda>V. Regex.rel_regex (ev V) s')"
    and "F = Regex.Plus \<or> F = Regex.Times"
  shows "sim n D \<rho> (N1 \<union> N2) (A1 \<union> A2) n2 (b1 @ b2) ((\<Union>\<phi>\<in>Regex.atms r'. preds \<phi>) \<union> (\<Union>\<phi>\<in>Regex.atms s'. preds \<phi>))
    (\<lambda>V. Regex.rel_regex (ev V) (F r s)) (\<lambda>V. Regex.rel_regex (ev V) (F r' s'))"
  by (rule sim_binary[OF assms(1,2)]) (use assms(3) in \<open>auto simp: rel_regex_iffs\<close>, (blast intro: regex_preds)+)

theorem sim_flt:
  fixes \<phi> :: "'t Formula.formula" and l :: "'t Formula.formula list" and r :: "'t Formula.formula Regex.regex"
  shows "case flt L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow>
      sim n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) n' bs (preds \<phi>') (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V \<phi>')"
    and "case flt_in L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow>
      sim n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) n' bs (preds \<phi>') (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V \<phi>')"
    and "case flt_list L n D \<rho> l of (n', bs, l') \<Rightarrow>
      sim n D \<rho> (\<Union>\<phi>\<in>set l. set (pred_names \<phi>)) (\<Union>\<phi>\<in>set l. preds \<phi>) n' bs (\<Union>\<phi>\<in>set l'. preds \<phi>)
        (\<lambda>V. list_all2 (ev V) l) (\<lambda>V. list_all2 (ev V) l')"
    and "case flt_regex L n D \<rho> r of (n', bs, r') \<Rightarrow>
      sim n D \<rho> (\<Union>\<phi>\<in>Regex.atms r. set (pred_names \<phi>)) (\<Union>\<phi>\<in>Regex.atms r. preds \<phi>) n' bs (\<Union>\<phi>\<in>Regex.atms r'. preds \<phi>)
        (\<lambda>V. Regex.rel_regex (ev V) r) (\<lambda>V. Regex.rel_regex (ev V) r')"
proof (induction n D \<rho> \<phi> and n D \<rho> \<phi> and n D \<rho> l and n D \<rho> r rule: flt_flt_in_flt_list_flt_regex.induct[where L=L])
  case (1 n D \<rho> \<phi>)
  show ?case
  proof (cases "cand D \<rho> \<phi>")
    case None
    then show ?thesis
      using 1(1) by (simp add: flt.simps)
  next
    case (Some x)
    then obtain m \<chi> vs where x: "cand D \<rho> \<phi> = Some (m, \<chi>, vs)"
      by (cases x) auto
    obtain n1 b1 \<chi>' where e: "flt_in L n m \<rho> \<chi> = (n1, b1, \<chi>')"
      by (cases "flt_in L n m \<rho> \<chi>")
    show ?thesis
      using sim_cand[OF x flt_fvi(3)[OF e]] 1(2)[OF x refl refl] by (simp add: flt.simps[of _ _ _ _ \<phi>] x e)
  qed
next
  case (2 n D \<rho> e ts)
  show ?case
    by (auto simp: link_def intro!: sim_leaf elim: ev_preds[rotated] intro: ev_Pred)
next
  case (3 n D \<rho> p \<phi> \<psi>)
  obtain n1 b1 \<phi>' where e1: "flt_in L n (level \<rho> \<phi>) \<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt_in L n (level \<rho> \<phi>) \<rho> \<phi>")
  have *: "\<forall>pn\<in>preds \<phi>. snd (look \<rho> pn) \<le> level \<rho> \<phi>"
    by (simp flip: level_le_iff)
  show ?case
  proof (cases "level \<rho> \<phi> < D")
    case True
    then show ?thesis
      using 3(1)[OF refl True] 3(2)[OF refl True e1[symmetric] refl refl] sim_let[OF _ _ * True flt_fvi(3)[OF e1]] e1
      by (auto simp: Let_def split: prod.splits)
  next
    case False
    then show ?thesis
      using 3(3)[OF refl False] 3(4)[OF refl False]
      by (auto simp: Let_def split: prod.splits
          intro!: sim_binder_id[OF _ _ refl _ binding_Let movable_Let, simplified] intro: flt_fvi(2))
  qed
next
  case (4 n D \<rho> p \<phi> \<psi>)
  then show ?case
    by (auto simp: Let_def split: prod.splits
        intro!: sim_binder[OF _ _ disjI2[OF conjI[OF refl]] refl _ binding(1) movable(1), simplified] intro: flt_fvi(2))
next
  case (5 n D \<rho> p \<phi> \<psi>)
  then show ?case
    by (auto simp: Let_def split: prod.splits
        intro!: sim_binder_id[OF _ _ refl _ binding(2) movable(2), simplified] intro: flt_fvi(2))
next
  case (6 n D \<rho> p \<phi> \<psi>)
  then show ?case
    by (auto simp: Let_def split: prod.splits
        intro!: sim_binder_id[OF _ _ refl _ binding(3) movable(3), simplified] intro: flt_fvi(2))
next
  case (10 n D \<rho> l)
  then show ?case
    by (auto split: prod.splits intro!: sim_ops[OF _ ev_Ands, simplified])
next
  case (19 n D \<rho> I r)
  then show ?case
    by (auto simp: fv_regex_alt split: prod.splits intro!: sim_ops[OF _ ev_MatchF, simplified fv_regex_alt preds.simps])
next
  case (20 n D \<rho> I r)
  then show ?case
    by (auto simp: fv_regex_alt split: prod.splits intro!: sim_ops[OF _ ev_MatchP, simplified fv_regex_alt preds.simps])
next
  case (22 n D \<rho>)
  then show ?case
    by (auto intro!: sim_const)
next
  case (23 n D \<rho> \<phi> l)
  then show ?case
    by (auto split: prod.splits simp del: list_all2_Cons intro!: sim_Cons)
next
  case (24 n D \<rho> k)
  then show ?case
    by (auto simp: rel_regex_iffs intro!: sim_const)
next
  case (25 n D \<rho> \<phi>)
  then show ?case
    by (auto simp: rel_regex_iffs split: prod.splits elim!: sim_unary) (blast intro: ev_preds)
next
  case (26 n D \<rho> r s)
  then show ?case
    by (auto split: prod.splits intro!: sim_regex2)
next
  case (27 n D \<rho> r s)
  then show ?case
    by (auto split: prod.splits intro!: sim_regex2)
next
  case (28 n D \<rho> r)
  then show ?case
    by (auto simp: rel_regex_iffs split: prod.splits elim!: sim_unary) (blast intro: regex_preds)
qed (auto simp: Let_def split: prod.splits
    intro!: sim_op1[OF _ _ unary(1)] sim_op1[OF _ _ unary(2)] sim_op1[OF _ _ unary(3)] sim_op1[OF _ _ unary(4)] sim_op1[OF _ _ unary(5)]
      sim_op2[OF _ _ binary(1)] sim_op2[OF _ _ binary(2)] sim_op2[OF _ _ binary(3)] sim_op2[OF _ _ binary(4)] sim_op2[OF _ _ binary(5)] sim_op2[OF _ _ binary(6)]
      sim_const intro: ev_leaf)
end

end

subsection \<open>The rewriting\<close>

lemma fvi_float_rw: "Formula.fvi b (float_rw \<phi>) = Formula.fvi b \<phi>"
  using flt_fvi(1)[of "max_name_len (pred_names \<phi>)" 0 0 "[]" \<phi>]
  by (cases "flt (max_name_len (pred_names \<phi>)) 0 0 [] \<phi>") (simp add: float_rw_def)

lemma (in compositional) ev_float_rw:
  assumes "ev V \<phi> x"
  shows "ev V (float_rw \<phi>) x"
proof -
  let ?L = "max_name_len (pred_names \<phi>)" and ?\<Lambda> = "\<lambda>pn. if name_len (fst pn) \<le> max_name_len (pred_names \<phi>) then Some 0 else None"
  obtain n' bs \<phi>' where e: "flt ?L 0 0 [] \<phi> = (n', bs, \<phi>')"
    by (cases "flt ?L 0 0 [] \<phi>")
  have sim: "sim ?L 0 0 [] (set (pred_names \<phi>)) (preds \<phi>) n' bs (preds \<phi>') (\<lambda>V. ev V \<phi>) (\<lambda>V. ev V \<phi>')"
    using sim_flt(1)[of ?L 0 0 "[]" \<phi>] by (simp add: e)
  have "env_ok ?L 0 0 [] (set (pred_names \<phi>)) (preds \<phi>) ?\<Lambda>"
    using not_later[of _ ?L 0] by (fastforce simp: env_ok_def intro: name_len_le_max dest: name_len_le_max[OF preds_pred_names])
  note ok = sim_ok[OF sim this]
  have "bs = []"
    using ok(1) by (cases bs) auto
  moreover have "\<exists>W. upd ?L V bs W \<and> ev W \<phi>' x"
    by (rule ok(4)[OF _ assms]) (simp add: link_def)
  ultimately show ?thesis
    by (simp add: float_rw_def e)
qed

subsection \<open>Satisfaction and progress\<close>

lemma nth_var_pos: "set vs = Formula.fv \<phi> \<Longrightarrow> \<forall>x\<in>Formula.fv \<phi>. map f vs ! var_pos vs x = f x"
  using var_pos[of _ vs] by simp

lemma list_all2_eq_map: "list_all2 (\<lambda>x y. f x = y) xs ys \<longleftrightarrow> ys = map f xs"
  by (induct xs arbitrary: ys) (auto simp: list_all2_Cons1)

lemma rel_regex_eq_map: "Regex.rel_regex (\<lambda>x y. f x = y) r s \<longleftrightarrow> s = Regex.map_regex f r"
  by (induct r arbitrary: s) (auto simp: rel_regex_iffs)

text \<open>For satisfaction and progress, the result is a function of the environment and the formula.  The laws
  are then congruence rules, and definitions always move out.\<close>

locale functional =
  fixes val :: "(Formula.name \<times> nat \<rightharpoonup> 'v) \<Rightarrow> 't Formula.formula \<Rightarrow> 'v"
  assumes val_leaf: "val V (Formula.Eq t1 t2) = val V' (Formula.Eq t1 t2)" "val V (Formula.Less t1 t2) = val V' (Formula.Less t1 t2)"
      "val V (Formula.LessEq t1 t2) = val V' (Formula.LessEq t1 t2)"
      "val V (Formula.TP t) = val V' (Formula.TP t)" "val V (Formula.TS t) = val V' (Formula.TS t)"
    and val_vars: "set vs = Formula.fv \<phi> \<Longrightarrow> V (p, length vs) = Some (val V' (map_vars (var_pos vs) \<phi>)) \<Longrightarrow>
      val V (Formula.Pred p (map Formula.Var vs)) = val V' \<phi>"
    and val_Pred: "V (p, length ts) = V' (e, length ts) \<Longrightarrow> p \<noteq> e \<longrightarrow> V' (e, length ts) \<noteq> None \<Longrightarrow>
      val V (Formula.Pred p ts) = val V' (Formula.Pred e ts)"
    and val_Let: "val V (Formula.Let p \<phi> \<psi>) = val (V((p, Formula.nfv \<phi>) \<mapsto> val V \<phi>)) \<psi>"
    and val_Frz: "val V \<phi> = val V' \<phi>' \<Longrightarrow> Formula.nfv \<phi>' = Formula.nfv \<phi> \<Longrightarrow>
      (\<And>x. val (V((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi> = val (V'((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi>') \<Longrightarrow>
      val V (Formula.Frz p \<phi> \<psi>) = val V' (Formula.Frz p \<phi>' \<psi>')"
    and val_LetPast: "Formula.nfv \<phi>' = Formula.nfv \<phi> \<Longrightarrow>
      (\<And>x. val (V((p, Formula.nfv \<phi>) \<mapsto> x)) \<phi> = val (V'((p, Formula.nfv \<phi>) \<mapsto> x)) \<phi>') \<Longrightarrow>
      (\<And>x. val (V((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi> = val (V'((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi>') \<Longrightarrow>
      val V (Formula.LetPast p \<phi> \<psi>) = val V' (Formula.LetPast p \<phi>' \<psi>')"
    and val_LetRec: "Formula.nfv \<phi>' = Formula.nfv \<phi> \<Longrightarrow>
      (\<And>x. val (V((p, Formula.nfv \<phi>) \<mapsto> x)) \<phi> = val (V'((p, Formula.nfv \<phi>) \<mapsto> x)) \<phi>') \<Longrightarrow>
      (\<And>x. val (V((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi> = val (V'((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi>') \<Longrightarrow>
      val V (Formula.LetRec p \<phi> \<psi>) = val V' (Formula.LetRec p \<phi>' \<psi>')"
    and val_unary: "val V \<phi> = val V' \<phi>' \<Longrightarrow> Formula.fv \<phi>' = Formula.fv \<phi> \<Longrightarrow>
      val V (Formula.Neg \<phi>) = val V' (Formula.Neg \<phi>') \<and> val V (Formula.Exists ty \<phi>) = val V' (Formula.Exists ty \<phi>') \<and>
      val V (Formula.Agg y \<omega> tys f \<phi>) = val V' (Formula.Agg y \<omega> tys f \<phi>') \<and>
      val V (Formula.Prev I \<phi>) = val V' (Formula.Prev I \<phi>') \<and> val V (Formula.Next I \<phi>) = val V' (Formula.Next I \<phi>')"
    and val_binary: "val V \<phi> = val V' \<phi>' \<Longrightarrow> val V \<psi> = val V' \<psi>' \<Longrightarrow>
      val V (Formula.Or \<phi> \<psi>) = val V' (Formula.Or \<phi>' \<psi>') \<and> val V (Formula.And \<phi> \<psi>) = val V' (Formula.And \<phi>' \<psi>') \<and>
      val V (Formula.Since \<phi> I \<psi>) = val V' (Formula.Since \<phi>' I \<psi>') \<and>
      val V (Formula.Until \<phi> I \<psi>) = val V' (Formula.Until \<phi>' I \<psi>') \<and>
      val V (Formula.Trigger \<phi> I \<psi>) = val V' (Formula.Trigger \<phi>' I \<psi>') \<and>
      val V (Formula.Release \<phi> I \<psi>) = val V' (Formula.Release \<phi>' I \<psi>')"
    and val_Ands: "map (val V) l = map (val V') l' \<Longrightarrow> val V (Formula.Ands l) = val V' (Formula.Ands l')"
    and val_Match: "Regex.map_regex (val V) r = Regex.map_regex (val V') r' \<Longrightarrow>
      val V (Formula.MatchF I r) = val V' (Formula.MatchF I r') \<and> val V (Formula.MatchP I r) = val V' (Formula.MatchP I r')"
    and val_inst: "Formula.fv \<phi> = {0..<n} \<Longrightarrow> V (p, n) = Some (val V \<phi>) \<Longrightarrow>
      val V (Formula.Pred p (map (\<lambda>i. Formula.Var (g i)) [0..<n])) = val V (map_vars g \<phi>)"
begin

lemma unaryI:
  assumes "\<And>V V' \<phi> \<phi>'. val V \<phi> = val V' \<phi>' \<Longrightarrow> Formula.fv \<phi>' = Formula.fv \<phi> \<Longrightarrow> val V (F \<phi>) = val V' (F \<phi>')"
  shows "unary (\<lambda>V \<phi> x. val V \<phi> = x) F"
  unfolding unary_def by (auto intro!: assms[symmetric])

lemma binaryI:
  assumes "\<And>V V' \<phi> \<phi>' \<psi> \<psi>'. val V \<phi> = val V' \<phi>' \<Longrightarrow> val V \<psi> = val V' \<psi>' \<Longrightarrow> val V (F \<phi> \<psi>) = val V' (F \<phi>' \<psi>')"
  shows "binary (\<lambda>V \<phi> x. val V \<phi> = x) F"
  unfolding binary_def by (auto intro!: assms[symmetric])

sublocale congruence "\<lambda>V \<phi> x. val V \<phi> = x" "\<lambda>_ x. x"
proof (unfold_locales, goal_cases)
  case (22 V l x)
  then show ?case
    unfolding list_all2_eq_map using val_Ands by metis
next
  case (23 V I r x)
  then show ?case
    unfolding rel_regex_eq_map using val_Match by metis
next
  case (24 V I r x)
  then show ?case
    unfolding rel_regex_eq_map using val_Match by metis
next
  case 19
  show ?case
    unfolding binding_def scope_def by (metis val_Frz)
next
  case 20
  show ?case
    unfolding binding_def scope_def by (metis val_LetPast)
next
  case 21
  show ?case
    unfolding binding_def scope_def by (metis val_LetRec)
next
  case (6 V' p ts V e x)
  then show ?case
    using val_Pred[of V' p ts V e] by simp
next
  case 7
  show ?case
    by (simp add: val_Let)
qed (erule trans[rotated], rule val_leaf | rule unaryI, drule (1) val_unary, blast | rule binaryI, drule (1) val_binary, blast)+

sublocale compositional "\<lambda>V \<phi> x. val V \<phi> = x" "\<lambda>_ x. x"
proof (unfold_locales, goal_cases)
  case (4 vs \<phi> V x)
  then show ?case
    using val_vars by metis
next
  case (5 \<phi> n V y p f x)
  then show ?case
    using val_inst[of \<phi> n V p f] by simp
qed (rule movable_functional; simp add: binding)+

lemma val_float_rw: "val V (float_rw \<phi>) = val V \<phi>"
  by (rule ev_float_rw) (rule refl)

end

interpretation sat: functional "\<lambda>V \<phi> v i. Formula.sat \<sigma> V v i \<phi>" for \<sigma>
proof (standard, goal_cases)
  case (6 vs \<phi> V p V')
  then show ?case
    using sat_map_vars[OF nth_var_pos[of vs \<phi>]] by (simp add: fun_eq_iff o_def)
next
  case (7 V p ts V' e)
  then show ?case
    by (auto simp: fun_eq_iff split: option.splits)
next
  case (10 \<phi>' \<phi> V p V' \<psi> \<psi>')
  then show ?case
    by (simp add: Let_def)
next
  case (11 \<phi>' \<phi> V p V' \<psi> \<psi>')
  then show ?case
    by (simp add: Let_def)
next
  case (12 V \<phi> V' \<phi>' t y \<omega> tys f I)
  then show ?case
    by (simp add: fun_eq_iff split: nat.split)
next
  case (14 V l V' l')
  have "(\<forall>\<phi>\<in>set l. Formula.sat \<sigma> V v i \<phi>) \<longleftrightarrow> (\<forall>\<phi>\<in>set l'. Formula.sat \<sigma> V' v i \<phi>)" for v i
    using arg_cong[OF 14, of "\<lambda>xs. \<forall>P\<in>set xs. P v i"] by simp
  then show ?case
    by (simp add: fun_eq_iff)
next
  case (15 V r V' r' I)
  have "Regex.match (Formula.sat \<sigma> V v) r = Regex.match (Formula.sat \<sigma> V' v) r'" for v
    using arg_cong[OF 15, of "Regex.match (\<lambda>i P. P v i)"] by (simp add: match_map_regex)
  then show ?case
    by (simp add: fun_eq_iff)
next
  case (16 \<phi> n V p f)
  have "Formula.sat \<sigma> V v i (map_vars f \<phi>) = Formula.sat \<sigma> V (map (\<lambda>i. v ! f i) [0..<n]) i \<phi>" for v i
    by (rule sat_map_vars) (simp add: 16(1))
  then show ?case
    using 16(2) by (simp add: fun_eq_iff o_def)
qed (simp_all add: fun_eq_iff)

interpretation progress: functional "\<lambda>P \<phi>. progress \<sigma> P \<phi> j" for \<sigma> j
proof (standard, goal_cases)
  case (13 V \<phi> V' \<phi>' \<psi> \<psi>' I)
  then show ?case
    using progress_Release_cong[OF 13] by simp
next
  case (14 V l V' l')
  then have "(\<lambda>\<phi>. progress \<sigma> V \<phi> j) ` set l = (\<lambda>\<phi>. progress \<sigma> V' \<phi> j) ` set l'"
    by (metis list.set_map)
  moreover have "l = [] \<longleftrightarrow> l' = []"
    using 14 by auto
  ultimately show ?case
    by simp
next
  case (15 V r V' r' I)
  have "(\<lambda>\<phi>. progress \<sigma> V \<phi> j) ` Regex.atms r = (\<lambda>\<phi>. progress \<sigma> V' \<phi> j) ` Regex.atms r'"
    using arg_cong[OF 15, of Regex.atms] by (simp add: regex.set_map)
  moreover from this have "Regex.atms r = {} \<longleftrightarrow> Regex.atms r' = {}"
    by auto
  ultimately have "progress_regex \<sigma> V r j = progress_regex \<sigma> V' r' j"
    by (simp add: progress_regex_def)
  then show ?case
    by simp
qed (simp_all add: frz_progress_def letpast_progress_def letrec_progress_def split: option.splits)

text \<open>For typing, the result is one of several.\<close>

lemma wty_iffs:
  "S, E \<turnstile> Formula.Eq t1 t2 \<longleftrightarrow> (\<exists>t. E \<turnstile> t1 :: t \<and> E \<turnstile> t2 :: t)"
  "S, E \<turnstile> Formula.Less t1 t2 \<longleftrightarrow> (\<exists>t. E \<turnstile> t1 :: t \<and> E \<turnstile> t2 :: t)"
  "S, E \<turnstile> Formula.LessEq t1 t2 \<longleftrightarrow> (\<exists>t. E \<turnstile> t1 :: t \<and> E \<turnstile> t2 :: t)"
  "S, E \<turnstile> Formula.TP t \<longleftrightarrow> E \<turnstile> t :: TInt"
  "S, E \<turnstile> Formula.TS t \<longleftrightarrow> E \<turnstile> t :: TInt"
  "S, E \<turnstile> Formula.Pred p ts \<longleftrightarrow> (\<exists>tys. S (p, length ts) = Some tys \<and> list_all2 (\<lambda>t ty. E \<turnstile> t :: ty) ts tys)"
  "S, E \<turnstile> Formula.Let p \<phi> \<psi> \<longleftrightarrow>
    (\<exists>E'. S, E' \<turnstile> \<phi> \<and> S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E \<turnstile> \<psi>)"
  "S, E \<turnstile> Formula.Frz p \<phi> \<psi> \<longleftrightarrow> S, E \<turnstile> Formula.Let p \<phi> \<psi>"
  "S, E \<turnstile> Formula.LetPast p \<phi> \<psi> \<longleftrightarrow>
    (\<exists>E'. S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E' \<turnstile> \<phi> \<and>
      S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E \<turnstile> \<psi>)"
  "S, E \<turnstile> Formula.LetRec p \<phi> \<psi> \<longleftrightarrow> S, E \<turnstile> Formula.LetPast p \<phi> \<psi>"
  "S, E \<turnstile> Formula.Neg \<phi> \<longleftrightarrow> S, E \<turnstile> \<phi>"
  "S, E \<turnstile> Formula.Exists ty \<phi> \<longleftrightarrow> S, case_nat ty E \<turnstile> \<phi>"
  "S, E \<turnstile> Formula.Prev I \<phi> \<longleftrightarrow> S, E \<turnstile> \<phi>"
  "S, E \<turnstile> Formula.Next I \<phi> \<longleftrightarrow> S, E \<turnstile> \<phi>"
  "S, E \<turnstile> Formula.Or \<phi> \<psi> \<longleftrightarrow> S, E \<turnstile> \<phi> \<and> S, E \<turnstile> \<psi>"
  "S, E \<turnstile> Formula.And \<phi> \<psi> \<longleftrightarrow> S, E \<turnstile> \<phi> \<and> S, E \<turnstile> \<psi>"
  "S, E \<turnstile> Formula.Since \<phi> I \<psi> \<longleftrightarrow> S, E \<turnstile> \<phi> \<and> S, E \<turnstile> \<psi>"
  "S, E \<turnstile> Formula.Until \<phi> I \<psi> \<longleftrightarrow> S, E \<turnstile> \<phi> \<and> S, E \<turnstile> \<psi>"
  "S, E \<turnstile> Formula.Trigger \<phi> I \<psi> \<longleftrightarrow> S, E \<turnstile> \<phi> \<and> S, E \<turnstile> \<psi>"
  "S, E \<turnstile> Formula.Release \<phi> I \<psi> \<longleftrightarrow> S, E \<turnstile> \<phi> \<and> S, E \<turnstile> \<psi>"
  "S, E \<turnstile> Formula.Ands l \<longleftrightarrow> (\<forall>\<phi>\<in>set l. S, E \<turnstile> \<phi>)"
  "S, E \<turnstile> Formula.MatchF I r \<longleftrightarrow> Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) r"
  "S, E \<turnstile> Formula.MatchP I r \<longleftrightarrow> Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) r"
  by (auto intro: wty_formula.intros elim: wty_formula.cases)

lemma list_all2_same: "(\<forall>x\<in>set xs. P x y) \<longleftrightarrow> list_all2 P xs (map (\<lambda>_. y) xs)"
  by (induct xs) auto

lemma rel_regex_same: "Regex.pred_regex (\<lambda>x. P x y) r \<longleftrightarrow> Regex.rel_regex P r (Regex.map_regex (\<lambda>_. y) r)"
  by (induct r) (auto simp: rel_regex_iffs)

lemma list_all2_const: "list_all2 P xs (map (\<lambda>_. y) ys) \<Longrightarrow> x \<in> set xs \<Longrightarrow> P x y"
  by (auto simp: list_all2_conv_all_nth in_set_conv_nth)

lemma rel_regex_const: "Regex.rel_regex P r (Regex.map_regex (\<lambda>_. y) s) \<Longrightarrow> Regex.pred_regex (\<lambda>x. P x y) r"
  by (induct s arbitrary: r) (auto simp: rel_regex_iffs elim: regex.rel_cases)

interpretation wty: congruence "\<lambda>S \<phi> E. S, E \<turnstile> \<phi>" "\<lambda>k E. tabulate E 0 k"
proof (unfold_locales, goal_cases)
  case (10 y \<omega> tys f)
  show ?case
    unfolding unary_def by (cases \<omega>) (blast elim: wty_formula.cases[of _ _ "Formula.Agg _ _ _ _ _"] intro: wty_formula.Agg)
next
  case (22 S l E)
  then show ?case
    by (intro exI[of _ "map (\<lambda>_. E) l"]) (auto simp: wty_iffs list_all2_same[symmetric] dest: list_all2_const)
next
  case (23 S I r E)
  then show ?case
    by (intro exI[of _ "Regex.map_regex (\<lambda>_. E) r"]) (auto simp: wty_iffs rel_regex_same[symmetric] dest: rel_regex_const)
next
  case (24 S I r E)
  then show ?case
    by (intro exI[of _ "Regex.map_regex (\<lambda>_. E) r"]) (auto simp: wty_iffs rel_regex_same[symmetric] dest: rel_regex_const)
qed (auto simp: unary_def binary_def binding_def scope_def wty_iffs, blast+)

lemma wty_movable_LetPast: "movable (\<lambda>S \<phi> E. S, E \<turnstile> \<phi>) True Formula.LetPast"
  unfolding movable_def
proof (intro allI impI)
  fix p s :: Formula.name and S E and \<phi> \<psi> \<chi> :: "ty Formula.formula"
  let ?p = "(p, Formula.nfv \<phi>)" and ?s = "(s, Formula.nfv \<chi>)"
  assume ne: "?s \<noteq> ?p"
  have out: "S, E2 \<turnstile> \<chi>" if "S(?p \<mapsto> t), E2 \<turnstile> \<chi>" "?p \<notin> preds \<chi>" for t E2
    by (rule wty.ev_preds[OF _ that(1)]) (use that(2) in auto)
  have weaken: "S(?s \<mapsto> u, ?p \<mapsto> t), E2 \<turnstile> \<zeta>" if "S(?p \<mapsto> t), E2 \<turnstile> \<zeta>" "?s \<notin> preds \<zeta>" for t u E2 \<zeta>
    by (rule wty.ev_preds[OF _ that(1)]) (use that(2) in auto)
  show "(?s \<notin> preds \<psi> \<longrightarrow> (True \<longrightarrow> ?p \<notin> preds \<chi>) \<longrightarrow>
      S, E \<turnstile> Formula.LetPast p (Formula.Let s \<chi> \<phi>) \<psi> \<longrightarrow> S, E \<turnstile> Formula.Let s \<chi> (Formula.LetPast p \<phi> \<psi>)) \<and>
    (?s \<notin> preds \<phi> \<longrightarrow> ?p \<notin> preds \<chi> \<longrightarrow>
      S, E \<turnstile> Formula.LetPast p \<phi> (Formula.Let s \<chi> \<psi>) \<longrightarrow> S, E \<turnstile> Formula.Let s \<chi> (Formula.LetPast p \<phi> \<psi>))"
    by (simp add: wty_iffs fun_upd_twist[OF ne[symmetric]]) (blast intro: out weaken)
qed

interpretation wty: compositional "\<lambda>S \<phi> E. S, E \<turnstile> \<phi>" "\<lambda>k E. tabulate E 0 k"
proof (unfold_locales, goal_cases)
  case (5 \<phi> n S E' p f E)
  have "E (f i) = E' i" if "i < n" for i
    using 5(3,4) that by (auto simp: wty_iffs tabulate_alt list.rel_map list_all2_conv_all_nth elim: wty_trm.cases)
  then show ?case
    by (intro wty_map_vars[OF 5(2)]) (simp add: 5(1))
next
  case 1
  show ?case
    using wty.movable_Let unfolding movable_def by (simp add: wty_iffs(7,8))
next
  case (4 vs \<phi> S E)
  let ?E = "\<lambda>i. E (vs ! i)"
  have "S, ?E \<turnstile> map_vars (var_pos vs) \<phi>"
    by (rule wty_map_vars[OF 4(2)]) (use 4(1) in \<open>simp add: var_pos\<close>)
  moreover have "S', E \<turnstile> Formula.Pred p (map Formula.Var vs)"
    if "S' (p, length vs) = Some (tabulate ?E 0 (length vs))" for S' p
    using that by (auto simp: wty_iffs tabulate_alt list.rel_map intro!: list_all2_all_nthI wty_trm.Var)
  ultimately show ?case
    by blast
next
  case 2
  show ?case
    by (rule wty_movable_LetPast)
next
  case 3
  show ?case
    using wty_movable_LetPast unfolding movable_def by (simp add: wty_iffs(7,10))
qed

lemma wty_float_rw: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> float_rw \<phi>"
  by (rule wty.ev_float_rw)

lemma fvi_float_opt[simp]: "Formula.fvi b (float_opt \<phi>) = Formula.fvi b \<phi>"
  by (simp add: float_opt_def Let_def fvi_float_rw)

lemma nfv_float_opt[simp]: "Formula.nfv (float_opt \<phi>) = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)

lemma sat_float_opt[simp]: "Formula.sat \<sigma> V v i (float_opt \<phi>) = Formula.sat \<sigma> V v i \<phi>"
  using sat.val_float_rw[of \<sigma> V \<phi>] by (simp add: float_opt_def Let_def fun_eq_iff)

lemma progress_float_opt[simp]: "progress \<sigma> P (float_opt \<phi>) j = progress \<sigma> P \<phi> j"
  by (simp add: float_opt_def Let_def progress.val_float_rw)

lemma wty_float_opt: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> float_opt \<phi>"
  by (simp add: float_opt_def Let_def wty_float_rw)

lemma mmonitorable_float_opt: "mmonitorable \<phi> \<Longrightarrow> mmonitorable (float_opt \<phi>)"
  by (simp add: float_opt_def Let_def)

(*<*)
end
(*>*)
