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
  have "Formula.sat \<sigma> V v k (map_vars f \<phi>) = Formula.sat \<sigma> V v' k \<phi>"
    "Formula.sat \<sigma> V v k (map_vars f \<psi>) = Formula.sat \<sigma> V v' k \<psi>" for k
    using Or(3) by (intro Or(1,2); simp)+
  then show ?case
    by simp
next
  case (And \<phi> \<psi>)
  have "Formula.sat \<sigma> V v k (map_vars f \<phi>) = Formula.sat \<sigma> V v' k \<phi>"
    "Formula.sat \<sigma> V v k (map_vars f \<psi>) = Formula.sat \<sigma> V v' k \<psi>" for k
    using And(3) by (intro And(1,2); simp)+
  then show ?case
    by simp
next
  case (Since \<phi> I \<psi>)
  have "Formula.sat \<sigma> V v k (map_vars f \<phi>) = Formula.sat \<sigma> V v' k \<phi>"
    "Formula.sat \<sigma> V v k (map_vars f \<psi>) = Formula.sat \<sigma> V v' k \<psi>" for k
    using Since(3) by (intro Since(1,2); simp)+
  then show ?case
    by simp
next
  case (Until \<phi> I \<psi>)
  have "Formula.sat \<sigma> V v k (map_vars f \<phi>) = Formula.sat \<sigma> V v' k \<phi>"
    "Formula.sat \<sigma> V v k (map_vars f \<psi>) = Formula.sat \<sigma> V v' k \<psi>" for k
    using Until(3) by (intro Until(1,2); simp)+
  then show ?case
    by simp
next
  case (Trigger \<phi> I \<psi>)
  have "Formula.sat \<sigma> V v k (map_vars f \<phi>) = Formula.sat \<sigma> V v' k \<phi>"
    "Formula.sat \<sigma> V v k (map_vars f \<psi>) = Formula.sat \<sigma> V v' k \<psi>" for k
    using Trigger(3) by (intro Trigger(1,2); simp)+
  then show ?case
    by simp
next
  case (Release \<phi> I \<psi>)
  have "Formula.sat \<sigma> V v k (map_vars f \<phi>) = Formula.sat \<sigma> V v' k \<phi>"
    "Formula.sat \<sigma> V v k (map_vars f \<psi>) = Formula.sat \<sigma> V v' k \<psi>" for k
    using Release(3) by (intro Release(1,2); simp)+
  then show ?case
    by simp
next
  case (Neg \<phi>)
  then show ?case
    using Neg(1)[of v f v'] by simp
next
  case (Prev I \<phi>)
  from Prev(1)[of v f v'] Prev(2) show ?case
    by (simp split: nat.splits)
next
  case (Next I \<phi>)
  from Next(1)[of v f v'] Next(2) show ?case
    by simp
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
proof -
  have "map String.ascii_of (digits k) = digits k"
    by (simp add: map_idI digits_ascii)
  then have "String.Abs_literal (replicate L CHR ''_'' @ digits k) = String.implode (replicate L CHR ''_'' @ digits k)"
    by (simp add: String.implode_def String.ascii_of_def)
  then have "name_len (float_name L k) = L + length (digits k)"
    by (simp add: name_len_def literal_string8_def Rep_float_name)
  then show ?thesis
    by simp
qed

subsection \<open>Dependency on the predicates that occur\<close>

lemma sat_preds_cong:
  "\<forall>pn\<in>preds \<phi>. V pn = V' pn \<Longrightarrow> Formula.sat \<sigma> V v i \<phi> = Formula.sat \<sigma> V' v i \<phi>"
proof (induct \<phi> arbitrary: V V' v i)
  case (Let p \<phi> \<psi>)
  have "(\<lambda>w j. Formula.sat \<sigma> V w j \<phi>) = (\<lambda>w j. Formula.sat \<sigma> V' w j \<phi>)"
    using Let(1)[of V V'] Let(3) by (simp add: fun_eq_iff)
  then show ?case
    using Let(3) by (auto intro!: Let(2))
next
  case (Frz p \<phi> \<psi>)
  have "(\<lambda>w j. Formula.sat \<sigma> V w i \<phi>) = (\<lambda>w j. Formula.sat \<sigma> V' w i \<phi>)"
    using Frz(1)[of V V'] Frz(3) by (simp add: fun_eq_iff)
  then show ?case
    using Frz(3) by (auto intro!: Frz(2))
next
  case (LetPast p \<phi> \<psi>)
  have "(\<lambda>X u k. Formula.sat \<sigma> (V((p, Formula.nfv \<phi>) \<mapsto> X)) u k \<phi>) =
    (\<lambda>X u k. Formula.sat \<sigma> (V'((p, Formula.nfv \<phi>) \<mapsto> X)) u k \<phi>)"
    using LetPast(3) by (intro ext LetPast(1)) auto
  then show ?case
    using LetPast(3) by (auto simp: Let_def intro!: LetPast(2))
next
  case (LetRec p \<phi> \<psi>)
  have "(\<lambda>X u k. Formula.sat \<sigma> (V((p, Formula.nfv \<phi>) \<mapsto> X)) u k \<phi>) =
    (\<lambda>X u k. Formula.sat \<sigma> (V'((p, Formula.nfv \<phi>) \<mapsto> X)) u k \<phi>)"
    using LetRec(3) by (intro ext LetRec(1)) auto
  then show ?case
    using LetRec(3) by (auto simp: Let_def intro!: LetRec(2))
next
  case (MatchF I r)
  have "Regex.match (Formula.sat \<sigma> V v) r = Regex.match (Formula.sat \<sigma> V' v) r"
    using MatchF by (intro match_cong refl) (auto simp: fv_regex_alt)
  then show ?case
    by simp
next
  case (MatchP I r)
  have "Regex.match (Formula.sat \<sigma> V v) r = Regex.match (Formula.sat \<sigma> V' v) r"
    using MatchP by (intro match_cong refl) (auto simp: fv_regex_alt)
  then show ?case
    by simp
next
  case (Or \<phi> \<psi>)
  have "Formula.sat \<sigma> V v k \<phi> = Formula.sat \<sigma> V' v k \<phi>" "Formula.sat \<sigma> V v k \<psi> = Formula.sat \<sigma> V' v k \<psi>" for k
    using Or(3) by (intro Or(1,2); simp)+
  then show ?case
    by simp
next
  case (And \<phi> \<psi>)
  have "Formula.sat \<sigma> V v k \<phi> = Formula.sat \<sigma> V' v k \<phi>" "Formula.sat \<sigma> V v k \<psi> = Formula.sat \<sigma> V' v k \<psi>" for k
    using And(3) by (intro And(1,2); simp)+
  then show ?case
    by simp
next
  case (Since \<phi> I \<psi>)
  have "Formula.sat \<sigma> V v k \<phi> = Formula.sat \<sigma> V' v k \<phi>" "Formula.sat \<sigma> V v k \<psi> = Formula.sat \<sigma> V' v k \<psi>" for k
    using Since(3) by (intro Since(1,2); simp)+
  then show ?case
    by simp
next
  case (Until \<phi> I \<psi>)
  have "Formula.sat \<sigma> V v k \<phi> = Formula.sat \<sigma> V' v k \<phi>" "Formula.sat \<sigma> V v k \<psi> = Formula.sat \<sigma> V' v k \<psi>" for k
    using Until(3) by (intro Until(1,2); simp)+
  then show ?case
    by simp
next
  case (Trigger \<phi> I \<psi>)
  have "Formula.sat \<sigma> V v k \<phi> = Formula.sat \<sigma> V' v k \<phi>" "Formula.sat \<sigma> V v k \<psi> = Formula.sat \<sigma> V' v k \<psi>" for k
    using Trigger(3) by (intro Trigger(1,2); simp)+
  then show ?case
    by simp
next
  case (Release \<phi> I \<psi>)
  have "Formula.sat \<sigma> V v k \<phi> = Formula.sat \<sigma> V' v k \<phi>" "Formula.sat \<sigma> V v k \<psi> = Formula.sat \<sigma> V' v k \<psi>" for k
    using Release(3) by (intro Release(1,2); simp)+
  then show ?case
    by simp
next
  case (Ands l)
  then have "\<forall>\<phi>\<in>set l. Formula.sat \<sigma> V v i \<phi> = Formula.sat \<sigma> V' v i \<phi>"
    by (simp add: ball_UN Ands(1))
  then show ?case
    by simp
next
  case (Exists t \<phi>)
  have "Formula.sat \<sigma> V u i \<phi> = Formula.sat \<sigma> V' u i \<phi>" for u
    using Exists by simp
  then show ?case
    by simp
next
  case (Agg y \<omega> tys f \<phi>)
  have "Formula.sat \<sigma> V u i \<phi> = Formula.sat \<sigma> V' u i \<phi>" for u
    using Agg by simp
  then show ?case
    by simp
qed (auto split: nat.splits)

lemma progress_preds_cong:
  "\<forall>pn\<in>preds \<phi>. P pn = P' pn \<Longrightarrow> progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j"
proof (induct \<phi> arbitrary: P P')
  case (Let p \<phi> \<psi>)
  have "progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j"
    using Let(3) by (auto intro!: Let(1))
  then show ?case
    using Let(3) by (auto intro!: Let(2))
next
  case (Frz p \<phi> \<psi>)
  have "progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j"
    using Frz(3) by (auto intro!: Frz(1))
  moreover have "progress \<sigma> (P((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi> j = progress \<sigma> (P'((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi> j" for x
    using Frz(3) by (auto intro!: Frz(2))
  ultimately show ?case
    by (simp add: frz_progress_def)
next
  case (LetPast p \<phi> \<psi>)
  have "progress \<sigma> (P((p, Formula.nfv \<phi>) \<mapsto> x)) \<phi> j = progress \<sigma> (P'((p, Formula.nfv \<phi>) \<mapsto> x)) \<phi> j"
    "progress \<sigma> (P((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi> j = progress \<sigma> (P'((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi> j" for x
    using LetPast(3) by (auto intro!: LetPast(1,2))
  then show ?case
    by (simp add: letpast_progress_def)
next
  case (LetRec p \<phi> \<psi>)
  have "progress \<sigma> (P((p, Formula.nfv \<phi>) \<mapsto> x)) \<phi> j = progress \<sigma> (P'((p, Formula.nfv \<phi>) \<mapsto> x)) \<phi> j"
    "progress \<sigma> (P((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi> j = progress \<sigma> (P'((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi> j" for x
    using LetRec(3) by (auto intro!: LetRec(1,2))
  then show ?case
    by (simp add: letrec_progress_def)
next
  case (Release \<phi> I \<psi>)
  then show ?case
    by (intro progress_Release_cong) auto
next
  case (Or \<phi> \<psi>)
  have "progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j" "progress \<sigma> P \<psi> j = progress \<sigma> P' \<psi> j"
    using Or(3) by (intro Or(1,2); simp)+
  then show ?case
    by simp
next
  case (And \<phi> \<psi>)
  have "progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j" "progress \<sigma> P \<psi> j = progress \<sigma> P' \<psi> j"
    using And(3) by (intro And(1,2); simp)+
  then show ?case
    by simp
next
  case (Since \<phi> I \<psi>)
  have "progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j" "progress \<sigma> P \<psi> j = progress \<sigma> P' \<psi> j"
    using Since(3) by (intro Since(1,2); simp)+
  then show ?case
    by simp
next
  case (Until \<phi> I \<psi>)
  have "progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j" "progress \<sigma> P \<psi> j = progress \<sigma> P' \<psi> j"
    using Until(3) by (intro Until(1,2); simp)+
  then show ?case
    by simp
next
  case (Trigger \<phi> I \<psi>)
  have "progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j" "progress \<sigma> P \<psi> j = progress \<sigma> P' \<psi> j"
    using Trigger(3) by (intro Trigger(1,2); simp)+
  then show ?case
    by simp
next
  case (Prev I \<phi>)
  then have "progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j"
    by simp
  then show ?case
    by simp
next
  case (Next I \<phi>)
  then have "progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j"
    by simp
  then show ?case
    by simp
next
  case (Ands l)
  then have "\<forall>\<phi>\<in>set l. progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j"
    by auto
  then show ?case
    by (simp cong: image_cong)
next
  case (MatchF I r)
  then have "\<forall>\<phi>\<in>Regex.atms r. progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j"
    by (auto simp: fv_regex_alt)
  then show ?case
    by (simp add: progress_regex_def cong: image_cong)
next
  case (MatchP I r)
  then have "\<forall>\<phi>\<in>Regex.atms r. progress \<sigma> P \<phi> j = progress \<sigma> P' \<phi> j"
    by (auto simp: fv_regex_alt)
  then show ?case
    by (simp add: progress_regex_def cong: image_cong)
qed auto

lemma wty_preds_cong: "S, E \<turnstile> \<phi> \<Longrightarrow> \<forall>pn\<in>preds \<phi>. S pn = S' pn \<Longrightarrow> S', E \<turnstile> \<phi>"
proof (induct arbitrary: S' rule: wty_formula.induct)
  case (Let S E' \<phi> p E \<psi>)
  show ?case
    by (rule wty_formula.Let[where E'=E'])
      (use Let(5) in \<open>auto intro!: Let(2) Let(4)\<close>)
next
  case (Frz S E' \<phi> p E \<psi>)
  show ?case
    by (rule wty_formula.Frz[where E'=E'])
      (use Frz(5) in \<open>auto intro!: Frz(2) Frz(4)\<close>)
next
  case (LetPast S p \<phi> E' E \<psi>)
  show ?case
    by (rule wty_formula.LetPast[where E'=E'])
      (use LetPast(5) in \<open>auto intro!: LetPast(2) LetPast(4)\<close>)
next
  case (LetRec S p \<phi> E' E \<psi>)
  show ?case
    by (rule wty_formula.LetRec[where E'=E'])
      (use LetRec(5) in \<open>auto intro!: LetRec(2) LetRec(4)\<close>)
next
  case (MatchP S E r I)
  then show ?case
    by (auto simp: regex.pred_set fv_regex_alt intro!: wty_formula.MatchP)
next
  case (MatchF S E r I)
  then show ?case
    by (auto simp: regex.pred_set fv_regex_alt intro!: wty_formula.MatchF)
qed (auto intro: wty_formula.intros)

subsection \<open>Invariants\<close>

text \<open>The traversal generates indices in increasing order, and a definition mentions only names of
  the formula and definitions of smaller index.\<close>

lemma look_simps[simp]:
  "look [] pn = (fst pn, 0)"
  "look ((qn, x) # \<rho>) pn = (if pn = qn then x else look \<rho> pn)"
  by (simp_all add: look_def)

lemma foldr_max_le_iff: "foldr max xs 0 \<le> (m :: nat) \<longleftrightarrow> (\<forall>x\<in>set xs. x \<le> m)"
  by (induct xs) auto

lemma level_le_iff: "level \<rho> \<phi> \<le> m \<longleftrightarrow> (\<forall>pn\<in>preds \<phi>. snd (look \<rho> pn) \<le> m)"
  by (induct \<rho> \<phi> rule: level.induct)
    (simp_all add: foldr_max_le_iff fv_regex_alt Let_def ball_Un set_regex_list del: foldr.simps, blast+)

declare flt.simps[simp del]

context
  fixes L :: nat
begin

text \<open>@{text "old k x"}: the name occurs in the formula or was generated before the @{text k}-th.\<close>

definition old :: "nat \<Rightarrow> Formula.name \<Rightarrow> bool" where
  "old k x \<longleftrightarrow> name_len x \<le> L \<or> (\<exists>k'<k. x = float_name L k')"

lemma old_mono: "old k x \<Longrightarrow> k \<le> k' \<Longrightarrow> old k' x"
  by (auto simp: old_def intro: less_le_trans)

lemma old_float_name[simp]: "old k (float_name L k') \<longleftrightarrow> k' < k"
  using name_len_float_name[of L k'] by (auto simp: old_def)

lemma short_neq_float_name: "name_len x \<le> L \<Longrightarrow> x \<noteq> float_name L k"
  using name_len_float_name[of L k] by auto

definition env_ok :: "nat \<Rightarrow> nat \<Rightarrow> lenv \<Rightarrow> Formula.name set \<Rightarrow> (Formula.name \<times> nat) set \<Rightarrow> bool" where
  "env_ok n D \<rho> N A \<longleftrightarrow> (\<forall>e\<in>N. name_len e \<le> L) \<and> (\<forall>pn\<in>A. name_len (fst pn) \<le> L \<and> snd (look \<rho> pn) \<le> D \<and>
     (fst (look \<rho> pn) = fst pn \<or> (\<exists>k<n. fst (look \<rho> pn) = float_name L k)))"

lemma env_ok_mono: "env_ok n D \<rho> N A \<Longrightarrow> n \<le> n' \<Longrightarrow> N' \<subseteq> N \<Longrightarrow> A' \<subseteq> A \<Longrightarrow> env_ok n' D \<rho> N' A'"
  unfolding env_ok_def by (meson less_le_trans subsetD)

lemma env_ok_level: "env_ok n D \<rho> N (preds \<phi>) \<Longrightarrow> level \<rho> \<phi> \<le> m \<Longrightarrow> env_ok n m \<rho> N (preds \<phi>)"
  by (auto simp: env_ok_def level_le_iff)

lemma env_ok_bind:
  "env_ok n D \<rho> N (A - {(p, k)}) \<Longrightarrow> name_len p \<le> L \<Longrightarrow> D \<le> D' \<Longrightarrow> env_ok n D' (((p, k), (p, D')) # \<rho>) N A"
  unfolding env_ok_def by (auto intro: le_trans)

lemma env_ok_let:
  assumes "env_ok n D \<rho> N (A - {(p, k)})" "name_len p \<le> L" "m \<le> D" "n \<le> n'"
  shows "env_ok (Suc n') D (((p, k), (float_name L n', m)) # \<rho>) N A"
proof -
  have "\<forall>pn\<in>A - {(p, k)}. name_len (fst pn) \<le> L \<and> snd (look \<rho> pn) \<le> D \<and>
      (fst (look \<rho> pn) = fst pn \<or> (\<exists>k<Suc n'. fst (look \<rho> pn) = float_name L k))"
    using env_ok_mono[OF assms(1) le_SucI[OF assms(4)] order_refl order_refl] by (simp add: env_ok_def)
  then show ?thesis
    using assms(1-3) by (auto simp: env_ok_def simp del: float_name_inj)
qed

lemma env_ok_old: "env_ok n D \<rho> N A \<Longrightarrow> pn \<in> A \<Longrightarrow> old n (fst (look \<rho> pn))"
  by (force simp: env_ok_def old_def)

definition bnds_ok :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 't bnd list \<Rightarrow> bool" where
  "bnds_ok n n' D bs \<longleftrightarrow> n \<le> n' \<and> sorted_wrt (\<lambda>x y. fst (snd x) < fst (snd y)) bs \<and>
     (\<forall>(l, k, \<chi>) \<in> set bs. l < D \<and> n \<le> k \<and> k < n' \<and> (\<forall>pn\<in>preds \<chi>. old k (fst pn)))"

lemma bnds_ok_Nil[simp]: "bnds_ok n n' D [] \<longleftrightarrow> n \<le> n'"
  by (simp add: bnds_ok_def)

lemma bnds_ok_append: "bnds_ok n n1 D b1 \<Longrightarrow> bnds_ok n1 n2 D b2 \<Longrightarrow> bnds_ok n n2 D (b1 @ b2)"
  by (fastforce simp: bnds_ok_def sorted_wrt_append)

lemma bnds_ok_Cons: "bnds_ok (Suc n) n' D bs \<Longrightarrow> l < D \<Longrightarrow> \<forall>pn\<in>preds \<chi>. old n (fst pn) \<Longrightarrow>
    bnds_ok n n' D ((l, n, \<chi>) # bs)"
  by (fastforce simp: bnds_ok_def)

lemma bnds_ok_level: "bnds_ok n n' m bs \<Longrightarrow> m \<le> D \<Longrightarrow> bnds_ok n n' D bs"
  by (fastforce simp: bnds_ok_def)

lemma bnds_ok_filter: "bnds_ok n n' D bs \<Longrightarrow> bnds_ok n n' D (filter Q bs)"
  by (auto simp: bnds_ok_def sorted_wrt_filter)

lemma bnds_ok_filter_level: "bnds_ok n n' (Suc D) bs \<Longrightarrow> bnds_ok n n' D (filter (\<lambda>(l, _). l < D) bs)"
  by (fastforce simp: bnds_ok_def sorted_wrt_filter)

lemma bnds_ok_le: "bnds_ok n n' D bs \<Longrightarrow> n \<le> n'"
  by (simp add: bnds_ok_def)

lemma lets_simps[simp]:
  "lets L [] \<phi> = \<phi>"
  "lets L ((l, k, \<chi>) # bs) \<phi> = Formula.Let (float_name L k) \<chi> (lets L bs \<phi>)"
  by (simp_all add: lets_def)

lemma fvi_lets[simp]: "Formula.fvi b (lets L bs \<phi>) = Formula.fvi b \<phi>"
proof (induct bs)
  case (Cons b bs)
  then show ?case
    by (cases b) simp
qed simp

lemma preds_lets: "preds (lets L bs \<phi>) \<subseteq> preds \<phi> \<union> (\<Union>(_, _, \<chi>) \<in> set bs. preds \<chi>)"
proof (induct bs)
  case (Cons b bs)
  then show ?case
    by (cases b) (simp, blast)
qed simp

lemma old_lets:
  assumes "bnds_ok n n' D bs" "\<forall>pn\<in>preds \<phi>. old n' (fst pn)"
  shows "\<forall>pn\<in>preds (lets L bs \<phi>). old n' (fst pn)"
proof
  fix pn
  assume "pn \<in> preds (lets L bs \<phi>)"
  then consider "pn \<in> preds \<phi>" | l k \<chi> where "(l, k, \<chi>) \<in> set bs" "pn \<in> preds \<chi>"
    using preds_lets[of bs \<phi>] by fastforce
  then show "old n' (fst pn)"
  proof cases
    case 2
    then have "k < n'" "old k (fst pn)"
      using assms(1) unfolding bnds_ok_def by fast+
    then show ?thesis
      by (auto intro: old_mono)
  qed (use assms(2) in blast)
qed

lemma cand_SomeD:
  assumes "cand D \<rho> \<phi> = Some (m, \<chi>, vs)"
  shows "m = level \<rho> \<phi>" "m < D" "\<chi> = map_vars (var_pos vs) \<phi>" "set vs = Formula.fv \<phi>"
    "safe_formula \<chi>" "Formula.nfv \<chi> = length vs" "{0..<length vs} \<subseteq> Formula.fv \<chi>"
  using assms by (auto simp: cand_def Let_def split: if_splits)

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

definition flt_ok where
  "flt_ok n D \<rho> N A n' bs A' \<longleftrightarrow> (env_ok n D \<rho> N A \<longrightarrow> bnds_ok n n' D bs \<and> (\<forall>pn\<in>A'. old n' (fst pn)))"

lemma flt_ok_binary:
  assumes "flt_ok n D \<rho> N1 A1 n1 b1 A1'" "flt_ok n1 D \<rho> N2 A2 n2 b2 A2'"
  shows "flt_ok n D \<rho> (N1 \<union> N2) (A1 \<union> A2) n2 (b1 @ b2) (A1' \<union> A2')"
  unfolding flt_ok_def
proof
  assume env: "env_ok n D \<rho> (N1 \<union> N2) (A1 \<union> A2)"
  have 1: "bnds_ok n n1 D b1" "\<forall>pn\<in>A1'. old n1 (fst pn)"
    using assms(1) env_ok_mono[OF env order_refl Un_upper1 Un_upper1] by (auto simp: flt_ok_def)
  have 2: "bnds_ok n1 n2 D b2" "\<forall>pn\<in>A2'. old n2 (fst pn)"
    using assms(2) env_ok_mono[OF env bnds_ok_le[OF 1(1)] Un_upper2 Un_upper2] by (auto simp: flt_ok_def)
  show "bnds_ok n n2 D (b1 @ b2) \<and> (\<forall>pn\<in>A1' \<union> A2'. old n2 (fst pn))"
    using 1 2 bnds_ok_append[OF 1(1) 2(1)] old_mono[OF _ bnds_ok_le[OF 2(1)]] by auto
qed

lemma flt_ok_mono: "flt_ok n D \<rho> N A n' bs A' \<Longrightarrow> N \<subseteq> M \<Longrightarrow> A \<subseteq> B \<Longrightarrow> B' \<subseteq> A' \<Longrightarrow> flt_ok n D \<rho> M B n' bs B'"
  unfolding flt_ok_def using env_ok_mono[OF _ order_refl] by (meson subsetD)

lemma flt_ok_bind:
  assumes "flt_ok n D (((p, k), (p, D)) # \<rho>) N A n' bs A'" "p \<in> N"
  shows "flt_ok n D \<rho> N (A - {(p, k)}) n' bs A'"
  unfolding flt_ok_def
proof
  assume env: "env_ok n D \<rho> N (A - {(p, k)})"
  then have "name_len p \<le> L"
    using assms(2) by (simp add: env_ok_def)
  then show "bnds_ok n n' D bs \<and> (\<forall>pn\<in>A'. old n' (fst pn))"
    using assms(1) env_ok_bind[OF env _ order_refl] by (simp add: flt_ok_def)
qed

lemma flt_names:
  fixes \<phi> :: "'t Formula.formula" and l :: "'t Formula.formula list" and r :: "'t Formula.formula Regex.regex"
  shows "case flt L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow> flt_ok n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) n' bs (preds \<phi>')"
  "case flt_in L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow> flt_ok n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) n' bs (preds \<phi>')"
  "case flt_list L n D \<rho> l of (n', bs, l') \<Rightarrow>
    flt_ok n D \<rho> (\<Union>\<phi>\<in>set l. set (pred_names \<phi>)) (\<Union>\<phi>\<in>set l. preds \<phi>) n' bs (\<Union>\<phi>\<in>set l'. preds \<phi>)"
  "case flt_regex L n D \<rho> r of (n', bs, r') \<Rightarrow>
    flt_ok n D \<rho> (\<Union>\<phi>\<in>Regex.atms r. set (pred_names \<phi>)) (Regex.fv_regex preds r) n' bs (Regex.fv_regex preds r')"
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
    note c = cand_SomeD[OF x]
    have ih: "flt_ok n m \<rho> (set (pred_names \<phi>)) (preds \<phi>) n1 b1 (preds \<chi>')"
      using 1(2)[OF x refl refl, unfolded e prod.case] by (simp add: c(3))
    show ?thesis
      unfolding flt.simps[of _ _ _ _ \<phi>] x option.case prod.case e Let_def flt_ok_def
    proof
      assume env: "env_ok n D \<rho> (set (pred_names \<phi>)) (preds \<phi>)"
      then have "env_ok n m \<rho> (set (pred_names \<phi>)) (preds \<phi>)"
        by (rule env_ok_level) (simp add: c(1))
      with ih have b: "bnds_ok n n1 m b1" "\<forall>pn\<in>preds \<chi>'. old n1 (fst pn)"
        by (auto simp: flt_ok_def)
      have "bnds_ok n (Suc n1) D (b1 @ [(m, n1, \<chi>')])"
        by (rule bnds_ok_append[OF bnds_ok_level[OF b(1)] bnds_ok_Cons]) (use c(2) b(2) in auto)
      then show "bnds_ok n (Suc n1) D (b1 @ [(m, n1, \<chi>')]) \<and>
        (\<forall>pn\<in>preds (Formula.Pred (float_name L n1) (map Formula.Var vs) :: 't Formula.formula). old (Suc n1) (fst pn))"
        by simp
    qed
  qed
next
  case (2 n D \<rho> e ts)
  show ?case
    using env_ok_old[of n D \<rho> "{e}" "{(e, length ts)}"] by (simp add: flt_ok_def)
next
  case (3 n D \<rho> p \<phi> \<psi>)
  show ?case
  proof (cases "level \<rho> \<phi> < D")
    case True
    obtain n1 b1 \<phi>' where e1: "flt_in L n (level \<rho> \<phi>) \<rho> \<phi> = (n1, b1, \<phi>')"
      by (cases "flt_in L n (level \<rho> \<phi>) \<rho> \<phi>")
    obtain n2 b2 \<psi>' where e2: "flt L (Suc n1) D (((p, Formula.nfv \<phi>), (float_name L n1, level \<rho> \<phi>)) # \<rho>) \<psi> = (n2, b2, \<psi>')"
      by (cases "flt L (Suc n1) D (((p, Formula.nfv \<phi>), (float_name L n1, level \<rho> \<phi>)) # \<rho>) \<psi>")
    note ih1 = 3(1)[OF refl True, unfolded e1 prod.case]
    note ih2 = 3(2)[OF refl True e1[symmetric] refl, unfolded e2 prod.case]
    show ?thesis
      unfolding flt_in.simps Let_def if_P[OF True] e1 e2 prod.case flt_ok_def
    proof
      assume env: "env_ok n D \<rho> (set (pred_names (Formula.Let p \<phi> \<psi>))) (preds (Formula.Let p \<phi> \<psi>))"
      have "env_ok n (level \<rho> \<phi>) \<rho> (set (pred_names \<phi>)) (preds \<phi>)"
        by (rule env_ok_level[OF env_ok_mono[OF env]]) auto
      with ih1 have b1: "bnds_ok n n1 (level \<rho> \<phi>) b1" "\<forall>pn\<in>preds \<phi>'. old n1 (fst pn)"
        by (auto simp: flt_ok_def)
      have "env_ok (Suc n1) D (((p, Formula.nfv \<phi>), (float_name L n1, level \<rho> \<phi>)) # \<rho>) (set (pred_names \<psi>)) (preds \<psi>)"
        by (rule env_ok_let[OF env_ok_mono[OF env order_refl]])
          (use env True bnds_ok_le[OF b1(1)] in \<open>auto simp: env_ok_def\<close>)
      with ih2 have b2: "bnds_ok (Suc n1) n2 D b2" "\<forall>pn\<in>preds \<psi>'. old n2 (fst pn)"
        by (auto simp: flt_ok_def)
      show "bnds_ok n n2 D (b1 @ (level \<rho> \<phi>, n1, \<phi>') # b2) \<and> (\<forall>pn\<in>preds \<psi>'. old n2 (fst pn))"
        using bnds_ok_append[OF bnds_ok_level[OF b1(1)] bnds_ok_Cons[OF b2(1) True b1(2)]] True b2(2) by simp
    qed
  next
    case False
    obtain n1 b1 \<phi>' where e1: "flt L n D \<rho> \<phi> = (n1, b1, \<phi>')"
      by (cases "flt L n D \<rho> \<phi>")
    obtain n2 b2 \<psi>' where e2: "flt L n1 D (((p, Formula.nfv \<phi>), (p, D)) # \<rho>) \<psi> = (n2, b2, \<psi>')"
      by (cases "flt L n1 D (((p, Formula.nfv \<phi>), (p, D)) # \<rho>) \<psi>")
    note ih1 = 3(3)[OF refl False, unfolded e1 prod.case]
    note ih2 = 3(4)[OF refl False e1[symmetric] refl, unfolded e2 prod.case]
    have "flt_ok n D \<rho> (set (pred_names \<phi>) \<union> insert p (set (pred_names \<psi>))) (preds \<phi> \<union> (preds \<psi> - {(p, Formula.nfv \<phi>)}))
      n2 (b1 @ b2) (preds \<phi>' \<union> preds \<psi>')"
      by (rule flt_ok_binary[OF ih1 flt_ok_bind[OF flt_ok_mono[OF ih2]]]) auto
    then show ?thesis
      unfolding flt_in.simps Let_def if_not_P[OF False] e1 e2 prod.case by (rule flt_ok_mono) auto
  qed
next
  case (4 n D \<rho> p \<phi> \<psi>)
  obtain n1 b1 \<phi>' where e1: "flt L n D \<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D \<rho> \<phi>")
  obtain n2 b2 \<psi>' where e2: "flt L n1 (Suc D) (((p, Formula.nfv \<phi>), (p, Suc D)) # \<rho>) \<psi> = (n2, b2, \<psi>')"
    by (cases "flt L n1 (Suc D) (((p, Formula.nfv \<phi>), (p, Suc D)) # \<rho>) \<psi>")
  note ih1 = 4(1)[unfolded e1 prod.case]
  note ih2 = 4(2)[OF e1[symmetric] refl, unfolded e2 prod.case]
  show ?case
    unfolding flt_in.simps Let_def e1 e2 prod.case flt_ok_def
  proof
    assume env: "env_ok n D \<rho> (set (pred_names (Formula.Frz p \<phi> \<psi>))) (preds (Formula.Frz p \<phi> \<psi>))"
    have "env_ok n D \<rho> (set (pred_names \<phi>)) (preds \<phi>)"
      by (rule env_ok_mono[OF env]) auto
    with ih1 have b1: "bnds_ok n n1 D b1" "\<forall>pn\<in>preds \<phi>'. old n1 (fst pn)"
      by (auto simp: flt_ok_def)
    have "env_ok n1 (Suc D) (((p, Formula.nfv \<phi>), (p, Suc D)) # \<rho>) (set (pred_names \<psi>)) (preds \<psi>)"
      by (rule env_ok_bind[OF env_ok_mono[OF env bnds_ok_le[OF b1(1)]]])
        (use env in \<open>auto simp: env_ok_def\<close>)
    with ih2 have b2: "bnds_ok n1 n2 (Suc D) b2" "\<forall>pn\<in>preds \<psi>'. old n2 (fst pn)"
      by (auto simp: flt_ok_def)
    have o: "\<forall>pn\<in>preds (Formula.Frz p \<phi>' \<psi>'). old n2 (fst pn)"
      using b1(2) b2(2) old_mono[OF _ bnds_ok_le[OF b2(1)]] by auto
    show "bnds_ok n n2 D (b1 @ filter (\<lambda>(l, _). l < D) b2) \<and>
      (\<forall>pn\<in>preds (lets L (filter (\<lambda>(l, _). \<not> l < D) b2) (Formula.Frz p \<phi>' \<psi>')). old n2 (fst pn))"
      using bnds_ok_append[OF b1(1) bnds_ok_filter_level[OF b2(1)]] old_lets[OF bnds_ok_filter[OF b2(1)] o] by blast
  qed
next
  case (5 n D \<rho> p \<phi> \<psi>)
  let ?\<rho> = "((p, Formula.nfv \<phi>), (p, D)) # \<rho>"
  obtain n1 b1 \<phi>' where e1: "flt L n D ?\<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D ?\<rho> \<phi>")
  obtain n2 b2 \<psi>' where e2: "flt L n1 D ?\<rho> \<psi> = (n2, b2, \<psi>')"
    by (cases "flt L n1 D ?\<rho> \<psi>")
  note ih1 = 5(1)[OF refl, unfolded e1 prod.case]
  note ih2 = 5(2)[OF refl e1[symmetric] refl, unfolded e2 prod.case]
  show ?case
    unfolding flt_in.simps Let_def e1 e2 prod.case
    by (rule flt_ok_mono[OF flt_ok_bind[where k="Formula.nfv \<phi>", OF flt_ok_mono[OF flt_ok_binary[OF ih1 ih2],
          where M="set (pred_names (Formula.LetPast p \<phi> \<psi>))"
            and B="preds \<phi> \<union> preds \<psi>" and B'="preds \<phi>' \<union> preds \<psi>'"]]]) auto
next
  case (6 n D \<rho> p \<phi> \<psi>)
  let ?\<rho> = "((p, Formula.nfv \<phi>), (p, D)) # \<rho>"
  obtain n1 b1 \<phi>' where e1: "flt L n D ?\<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D ?\<rho> \<phi>")
  obtain n2 b2 \<psi>' where e2: "flt L n1 D ?\<rho> \<psi> = (n2, b2, \<psi>')"
    by (cases "flt L n1 D ?\<rho> \<psi>")
  note ih1 = 6(1)[OF refl, unfolded e1 prod.case]
  note ih2 = 6(2)[OF refl e1[symmetric] refl, unfolded e2 prod.case]
  show ?case
    unfolding flt_in.simps Let_def e1 e2 prod.case
    by (rule flt_ok_mono[OF flt_ok_bind[where k="Formula.nfv \<phi>", OF flt_ok_mono[OF flt_ok_binary[OF ih1 ih2],
          where M="set (pred_names (Formula.LetRec p \<phi> \<psi>))"
            and B="preds \<phi> \<union> preds \<psi>" and B'="preds \<phi>' \<union> preds \<psi>'"]]]) auto
qed (auto simp: Let_def flt_ok_def[of _ _ _ _ _ _ "[]"] fv_regex_alt split: prod.splits intro: flt_ok_binary)

subsection \<open>Environments by level\<close>

text \<open>An environment maps predicates to their meaning: a relation over time points, a progress or
  a list of types.  In the rewritten formula, @{text "W d"} is the environment outside the
  @{text "d + 1"}-th enclosing freeze, after the definitions bound there.\<close>

definition link :: "lenv \<Rightarrow> nat \<Rightarrow> (Formula.name \<times> nat) set \<Rightarrow> (Formula.name \<times> nat \<rightharpoonup> 'v) \<Rightarrow>
    (nat \<Rightarrow> Formula.name \<times> nat \<rightharpoonup> 'v) \<Rightarrow> bool" where
  "link \<rho> D A V W \<longleftrightarrow> (\<forall>pn\<in>A. (fst (look \<rho> pn) \<noteq> fst pn \<longrightarrow> V pn \<noteq> None) \<and>
     (\<forall>d. snd (look \<rho> pn) \<le> d \<longrightarrow> d \<le> D \<longrightarrow> W d (fst (look \<rho> pn), snd pn) = V pn))"

definition defs :: "nat \<Rightarrow> 't bnd list \<Rightarrow> ((Formula.name \<times> nat \<rightharpoonup> 'v) \<Rightarrow> nat \<Rightarrow> 't Formula.formula \<Rightarrow> 'v) \<Rightarrow>
    (nat \<Rightarrow> Formula.name \<times> nat \<rightharpoonup> 'v) \<Rightarrow> bool" where
  "defs D bs vl W \<longleftrightarrow> (\<forall>(l, k, \<chi>)\<in>set bs. \<forall>d. l \<le> d \<longrightarrow> d \<le> D \<longrightarrow>
     W d (float_name L k, Formula.nfv \<chi>) = Some (vl (W l) k \<chi>))"

primrec ext :: "((Formula.name \<times> nat \<rightharpoonup> 'v) \<Rightarrow> nat \<Rightarrow> 't Formula.formula \<Rightarrow> 'v) \<Rightarrow> 't bnd list \<Rightarrow>
    (Formula.name \<times> nat \<rightharpoonup> 'v) \<Rightarrow> Formula.name \<times> nat \<rightharpoonup> 'v" where
  "ext vl [] V = V"
| "ext vl (b # bs) V = (case b of (_, k, \<chi>) \<Rightarrow> ext vl bs (V((float_name L k, Formula.nfv \<chi>) \<mapsto> vl V k \<chi>)))"

lemma link_mono: "link \<rho> D A V W \<Longrightarrow> A' \<subseteq> A \<Longrightarrow> link \<rho> D A' V W"
  unfolding link_def by blast

lemma link_level: "link \<rho> D (preds \<phi>) V W \<Longrightarrow> m \<le> D \<Longrightarrow> link \<rho> m (preds \<phi>) V W"
  unfolding link_def by (meson le_trans)

lemma defs_Nil[simp]: "defs D [] vl W"
  by (simp add: defs_def)

lemma defs_append[simp]: "defs D (b1 @ b2) vl W \<longleftrightarrow> defs D b1 vl W \<and> defs D b2 vl W"
  by (simp add: defs_def ball_Un)

lemma defs_Cons: "defs D (b # bs) vl W \<longleftrightarrow> defs D [b] vl W \<and> defs D bs vl W"
  by (simp add: defs_def ball_Un)

lemma defs_level: "defs D bs vl W \<Longrightarrow> m \<le> D \<Longrightarrow> defs m bs vl W"
  unfolding defs_def by (fast intro: le_trans)

lemma link_bind:
  assumes "link \<rho> D (A - {(p, k)}) V W" "env_ok n D \<rho> N (A - {(p, k)})" "name_len p \<le> L"
  shows "link (((p, k), (p, D)) # \<rho>) D A (V((p, k) \<mapsto> x)) (W(D := (W D)((p, k) \<mapsto> x)))"
  unfolding link_def
proof
  fix pn
  assume pn: "pn \<in> A"
  show "(fst (look (((p, k), p, D) # \<rho>) pn) \<noteq> fst pn \<longrightarrow> (V((p, k) \<mapsto> x)) pn \<noteq> None) \<and>
    (\<forall>d. snd (look (((p, k), p, D) # \<rho>) pn) \<le> d \<longrightarrow> d \<le> D \<longrightarrow>
      (W(D := (W D)((p, k) \<mapsto> x))) d (fst (look (((p, k), p, D) # \<rho>) pn), snd pn) = (V((p, k) \<mapsto> x)) pn)"
  proof (cases "pn = (p, k)")
    case False
    with pn assms(2) have "fst (look \<rho> pn) = fst pn \<or> (\<exists>k. fst (look \<rho> pn) = float_name L k)"
      unfolding env_ok_def by blast
    then have "(fst (look \<rho> pn), snd pn) \<noteq> (p, k)"
      using False short_neq_float_name[OF assms(3)] by (cases pn) auto
    then show ?thesis
      using assms(1) pn False unfolding link_def by auto
  qed auto
qed

lemma defs_bind:
  assumes "defs D bs vl W" "bnds_ok n n' D bs" "name_len p \<le> L"
  shows "defs D bs vl (W(D := (W D)((p, k) \<mapsto> x)))"
  unfolding defs_def
proof (clarify, goal_cases)
  case (1 l k' \<chi> d)
  moreover have "l < D"
    using assms(2) 1(1) by (auto simp: bnds_ok_def)
  moreover have "(float_name L k', Formula.nfv \<chi>) \<noteq> (p, k)"
    using short_neq_float_name[OF assms(3), of k'] by auto
  ultimately show ?case
    using assms(1) unfolding defs_def by auto
qed

lemma link_let:
  assumes "link \<rho> D (A - {(p, k)}) V W" "\<And>d. m \<le> d \<Longrightarrow> d \<le> D \<Longrightarrow> W d (float_name L n1, k) = Some x"
  shows "link (((p, k), (float_name L n1, m)) # \<rho>) D A (V((p, k) \<mapsto> x)) W"
  using assms unfolding link_def by auto

lemma ext_other: "\<forall>(l, k, \<chi>)\<in>set bs. fst pn \<noteq> float_name L k \<Longrightarrow> ext vl bs V pn = V pn"
  by (induct bs arbitrary: V) (cases pn; auto)+

lemma ext_old:
  assumes "bnds_ok n n' D bs" "old n (fst pn)"
  shows "ext vl bs V pn = V pn"
proof (rule ext_other, clarify)
  fix l k \<chi>
  assume "(l, k, \<chi>) \<in> set bs" "fst pn = float_name L k"
  then show False
    using assms by (auto simp: bnds_ok_def)
qed

lemma ext_bnd:
  assumes loc: "\<forall>V V' k \<chi>. (\<forall>pn\<in>preds \<chi>. V pn = V' pn) \<longrightarrow> vl V k \<chi> = vl V' k \<chi>"
  shows "bnds_ok n n' D bs \<Longrightarrow> (l, k, \<chi>) \<in> set bs \<Longrightarrow>
    ext vl bs V (float_name L k, Formula.nfv \<chi>) = Some (vl (ext vl bs V) k \<chi>)"
proof (induct bs arbitrary: V n)
  case (Cons b bs)
  obtain l' k' \<chi>' where b: "b = (l', k', \<chi>')"
    by (cases b)
  have ok: "bnds_ok (Suc k') n' D bs"
    using Cons(2) by (fastforce simp: bnds_ok_def b)
  show ?case
  proof (cases "(l, k, \<chi>) = b")
    case True
    let ?V = "V((float_name L k, Formula.nfv \<chi>) \<mapsto> vl V k \<chi>)"
    have o: "\<forall>pn\<in>preds \<chi>. old k (fst pn)"
      using Cons(2) True by (auto simp: bnds_ok_def)
    have "\<forall>pn\<in>preds \<chi>. ext vl bs ?V pn = V pn"
    proof
      fix pn
      assume "pn \<in> preds \<chi>"
      with o have k: "old k (fst pn)"
        by blast
      then have "fst pn \<noteq> float_name L k"
        by auto
      then show "ext vl bs ?V pn = V pn"
        using ext_old[OF ok, of pn vl ?V] old_mono[OF k, of "Suc k'"] True b by (cases pn) auto
    qed
    then have "vl V k \<chi> = vl (ext vl bs ?V) k \<chi>"
      by (intro loc[rule_format]) simp
    moreover have "ext vl bs ?V (float_name L k, Formula.nfv \<chi>) = Some (vl V k \<chi>)"
      using ext_old[OF ok, of "(float_name L k, Formula.nfv \<chi>)" vl ?V] True b by simp
    ultimately show ?thesis
      using True b by (simp add: True[symmetric])
  next
    case False
    then show ?thesis
      using Cons(1)[OF ok] Cons(3) by (auto simp: b)
  qed
qed simp

lemma frz_env:
  fixes b2 :: "'t bnd list" and x :: 'v
  assumes loc: "\<forall>V V' k \<chi>. (\<forall>pn\<in>preds \<chi>. V pn = V' pn) \<longrightarrow> vl V k \<chi> = vl V' k \<chi>"
    and b2: "bnds_ok n1 n2 (Suc D) b2" and env: "env_ok n1 D \<rho> N (A - {(p, k)})" and p: "name_len p \<le> L"
    and lnk: "link \<rho> D (A - {(p, k)}) V W" and dfs: "defs D (filter (\<lambda>(l, _). l < D) b2) vl W"
  defines "Wl \<equiv> ext vl (filter (\<lambda>(l, _). \<not> l < D) b2) (W D)"
  defines "W' \<equiv> W(D := Wl, Suc D := Wl((p, k) \<mapsto> x))"
  shows "link (((p, k), (p, Suc D)) # \<rho>) (Suc D) A (V((p, k) \<mapsto> x)) W'" "defs (Suc D) b2 vl W'"
proof -
  let ?here = "filter (\<lambda>(l, _). \<not> l < D) b2"
  have here: "bnds_ok n1 n2 (Suc D) ?here"
    by (rule bnds_ok_filter[OF b2])
  have fp: "(float_name L k', a) \<noteq> (p, k)" for k' a
    using short_neq_float_name[OF p, of k'] by auto
  show "link (((p, k), (p, Suc D)) # \<rho>) (Suc D) A (V((p, k) \<mapsto> x)) W'"
    unfolding link_def
  proof
    fix pn
    assume pn: "pn \<in> A"
    show "(fst (look (((p, k), p, Suc D) # \<rho>) pn) \<noteq> fst pn \<longrightarrow> (V((p, k) \<mapsto> x)) pn \<noteq> None) \<and>
      (\<forall>d. snd (look (((p, k), p, Suc D) # \<rho>) pn) \<le> d \<longrightarrow> d \<le> Suc D \<longrightarrow>
        W' d (fst (look (((p, k), p, Suc D) # \<rho>) pn), snd pn) = (V((p, k) \<mapsto> x)) pn)"
    proof (cases "pn = (p, k)")
      case True
      then show ?thesis
        by (auto simp: W'_def)
    next
      case False
      with pn have pn': "pn \<in> A - {(p, k)}"
        by simp
      then have e: "snd (look \<rho> pn) \<le> D" "fst (look \<rho> pn) = fst pn \<or> (\<exists>k. fst (look \<rho> pn) = float_name L k)"
        using env unfolding env_ok_def by blast+
      then have ne: "(fst (look \<rho> pn), snd pn) \<noteq> (p, k)"
        using False short_neq_float_name[OF p] by (cases pn) auto
      have "Wl (fst (look \<rho> pn), snd pn) = W D (fst (look \<rho> pn), snd pn)"
        unfolding Wl_def by (rule ext_old[OF here]) (use env_ok_old[OF env pn'] in simp)
      with ne e(1) show ?thesis
        using lnk pn' False unfolding link_def W'_def by (auto simp: le_Suc_eq)
    qed
  qed
  show "defs (Suc D) b2 vl W'"
    unfolding defs_def
  proof (clarify, goal_cases)
    case (1 l k' \<chi> d)
    let ?q = "(float_name L k', Formula.nfv \<chi>)"
    have l: "l \<le> D"
      using b2 1(1) by (auto simp: bnds_ok_def)
    show ?case
    proof (cases "l < D")
      case True
      then have "W d ?q = Some (vl (W l) k' \<chi>)" if "l \<le> d" "d \<le> D" for d
        using dfs 1(1) that unfolding defs_def by fastforce
      moreover have "Wl ?q = W D ?q"
        unfolding Wl_def
      proof (rule ext_other, clarify)
        fix l2 k2 \<chi>2
        assume a: "(l2, k2, \<chi>2) \<in> set ?here" "fst ?q = float_name L k2"
        then have "(l2, k2, \<chi>2) \<in> set b2" "k2 = k'" "\<not> l2 < D"
          by auto
        moreover have "sorted_wrt (<) (map (\<lambda>b. fst (snd b)) b2)"
          using b2 by (simp add: bnds_ok_def sorted_wrt_map)
        then have "distinct (map (\<lambda>b. fst (snd b)) b2)"
          by (simp add: strict_sorted_iff)
        ultimately have "(l2, k2, \<chi>2) = (l, k', \<chi>)"
          using 1(1) by (metis (no_types, lifting) distinct_map fst_conv inj_onD snd_conv)
        then show False
          using True \<open>\<not> l2 < D\<close> by simp
      qed
      ultimately show ?thesis
        using True 1(2,3) fp unfolding W'_def by (auto simp: le_Suc_eq)
    next
      case False
      then have "(l, k', \<chi>) \<in> set ?here"
        using 1(1) by simp
      then have "Wl ?q = Some (vl Wl k' \<chi>)"
        unfolding Wl_def by (rule ext_bnd[OF loc here])
      then show ?thesis
        using False l 1(2,3) fp unfolding W'_def by (auto simp: le_Suc_eq)
    qed
  qed
qed

subsection \<open>Preservation of the meaning\<close>

text \<open>Satisfaction and progress are both functions of a formula in an environment that treat the
  operators compositionally, so that one proof covers them.\<close>

end

locale compositional =
  fixes val :: "(Formula.name \<times> nat \<rightharpoonup> 'v) \<Rightarrow> 't Formula.formula \<Rightarrow> 'v"
  assumes val_preds: "\<forall>pn\<in>preds \<phi>. V pn = V' pn \<Longrightarrow> val V \<phi> = val V' \<phi>"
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
      val V (Formula.Neg \<phi>) = val V' (Formula.Neg \<phi>') \<and> val V (Formula.Exists t \<phi>) = val V' (Formula.Exists t \<phi>') \<and>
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
begin

context
  fixes L :: nat
begin

abbreviation "dval \<equiv> \<lambda>V (_ :: nat). val V"

lemma dval_preds: "\<forall>V V' (k :: nat) \<chi>. (\<forall>pn\<in>preds \<chi>. V pn = V' pn) \<longrightarrow> dval V k \<chi> = dval V' k \<chi>"
  using val_preds by blast

lemma val_lets: "val V (lets L bs \<phi>) = val (ext L dval bs V) \<phi>"
  by (induct bs arbitrary: V) (auto simp: val_Let)

definition same :: "nat \<Rightarrow> nat \<Rightarrow> lenv \<Rightarrow> Formula.name set \<Rightarrow> (Formula.name \<times> nat) set \<Rightarrow> 't bnd list \<Rightarrow>
    ((Formula.name \<times> nat \<rightharpoonup> 'v) \<Rightarrow> (Formula.name \<times> nat \<rightharpoonup> 'v) \<Rightarrow> bool) \<Rightarrow> bool" where
  "same n D \<rho> N A bs Q \<longleftrightarrow> (\<forall>V W. env_ok L n D \<rho> N A \<longrightarrow> link \<rho> D A V W \<longrightarrow> defs L D bs dval W \<longrightarrow> Q V (W D))"

lemma same_binary:
  assumes "same n D \<rho> N1 A1 b1 Q1" "same n1 D \<rho> N2 A2 b2 Q2" "flt_ok L n D \<rho> N1 A1 n1 b1 A1'"
    "\<And>V V'. Q1 V V' \<Longrightarrow> Q2 V V' \<Longrightarrow> Q V V'"
  shows "same n D \<rho> (N1 \<union> N2) (A1 \<union> A2) (b1 @ b2) Q"
  unfolding same_def
proof (intro allI impI assms(4))
  fix V and W :: "nat \<Rightarrow> Formula.name \<times> nat \<rightharpoonup> 'v"
  assume env: "env_ok L n D \<rho> (N1 \<union> N2) (A1 \<union> A2)" and lnk: "link \<rho> D (A1 \<union> A2) V W"
    and dfs: "defs L D (b1 @ b2) dval W"
  have e1: "env_ok L n D \<rho> N1 A1"
    by (rule env_ok_mono[OF env]) auto
  then have "n \<le> n1"
    using assms(3) by (auto simp: flt_ok_def intro: bnds_ok_le)
  then have e2: "env_ok L n1 D \<rho> N2 A2"
    by (rule env_ok_mono[OF env]) auto
  show "Q1 V (W D)"
    using assms(1) e1 link_mono[OF lnk Un_upper1] dfs by (auto simp: same_def)
  show "Q2 V (W D)"
    using assms(2) e2 link_mono[OF lnk Un_upper2] dfs by (auto simp: same_def)
qed

lemma same_mono:
  assumes "same n D \<rho> N A bs Q" "N \<subseteq> N'" "A \<subseteq> A'" "\<And>V V'. Q V V' \<Longrightarrow> Q' V V'"
  shows "same n D \<rho> N' A' bs Q'"
  using assms(1) env_ok_mono[OF _ order_refl assms(2,3)] link_mono[OF _ assms(3)] assms(4) unfolding same_def by blast

text \<open>The environments under a binder of @{text "(p, k)"} that stays in place.\<close>

lemma same_bind:
  assumes "same n D (((p, k), (p, D)) # \<rho>) N A bs Q" "flt_ok L n D (((p, k), (p, D)) # \<rho>) N A n' bs A'" "p \<in> N"
  shows "same n D \<rho> N (A - {(p, k)}) bs (\<lambda>V V'. \<forall>x. Q (V((p, k) \<mapsto> x)) (V'((p, k) \<mapsto> x)))"
  unfolding same_def
proof (intro allI impI)
  fix V x and W :: "nat \<Rightarrow> Formula.name \<times> nat \<rightharpoonup> 'v"
  assume env: "env_ok L n D \<rho> N (A - {(p, k)})" and lnk: "link \<rho> D (A - {(p, k)}) V W"
    and dfs: "defs L D bs dval W"
  let ?W = "W(D := (W D)((p, k) \<mapsto> x))"
  have p: "name_len p \<le> L"
    using env assms(3) by (auto simp: env_ok_def)
  have env': "env_ok L n D (((p, k), (p, D)) # \<rho>) N A"
    by (rule env_ok_bind[OF env p order_refl])
  then have "bnds_ok L n n' D bs"
    using assms(2) by (simp add: flt_ok_def)
  then have "Q (V((p, k) \<mapsto> x)) (?W D)"
    using assms(1) env' link_bind[OF lnk env p] defs_bind[OF dfs _ p] unfolding same_def by blast
  then show "Q (V((p, k) \<mapsto> x)) ((W D)((p, k) \<mapsto> x))"
    by simp
qed

lemma same_unary:
  fixes \<phi> :: "'t Formula.formula"
  assumes "case flt L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow>
      same n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) bs (\<lambda>V V'. val V \<phi> = val V' \<phi>')"
    "\<And>V V' \<phi>'. val V \<phi> = val V' \<phi>' \<Longrightarrow> Formula.fv \<phi>' = Formula.fv \<phi> \<Longrightarrow> val V (F \<phi>) = val V' (F \<phi>')"
  shows "case (let (n1, b1, \<phi>') = flt L n D \<rho> \<phi> in (n1, b1, F \<phi>')) of (n', bs, \<phi>') \<Rightarrow>
    same n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) bs (\<lambda>V V'. val V (F \<phi>) = val V' \<phi>')"
proof (cases "flt L n D \<rho> \<phi>")
  case (fields n1 b1 \<phi>')
  then have "Formula.fv \<phi>' = Formula.fv \<phi>"
    using fvi_flt(1)[of \<phi> L n D \<rho>] by simp
  then have "same n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) b1 (\<lambda>V V'. val V (F \<phi>) = val V' (F \<phi>'))"
    by (intro same_mono[OF assms(1)[unfolded fields prod.case]] order_refl assms(2))
  then show ?thesis
    by (simp add: fields)
qed

lemma same_pair:
  fixes \<phi> \<psi> :: "'t Formula.formula"
  assumes ih: "case flt L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow>
      same n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) bs (\<lambda>V V'. val V \<phi> = val V' \<phi>')"
    "\<And>x xa y xb ya. x = flt L n D \<rho> \<phi> \<Longrightarrow> (xa, y) = x \<Longrightarrow> (xb, ya) = y \<Longrightarrow>
      case flt L xa D \<rho> \<psi> of (n', bs, \<phi>') \<Rightarrow>
      same xa D \<rho> (set (pred_names \<psi>)) (preds \<psi>) bs (\<lambda>V V'. val V \<psi> = val V' \<phi>')"
    and F: "\<And>V V' \<phi>' \<psi>'. val V \<phi> = val V' \<phi>' \<Longrightarrow> val V \<psi> = val V' \<psi>' \<Longrightarrow> val V (F \<phi> \<psi>) = val V' (F \<phi>' \<psi>')"
  shows "case (let (n1, b1, \<phi>') = flt L n D \<rho> \<phi>; (n2, b2, \<psi>') = flt L n1 D \<rho> \<psi> in (n2, b1 @ b2, F \<phi>' \<psi>')) of
    (n', bs, \<phi>') \<Rightarrow> same n D \<rho> (set (pred_names \<phi>) \<union> set (pred_names \<psi>)) (preds \<phi> \<union> preds \<psi>) bs
      (\<lambda>V V'. val V (F \<phi> \<psi>) = val V' \<phi>')"
proof (cases "flt L n D \<rho> \<phi>")
  case e1: (fields n1 b1 \<phi>')
  show ?thesis
  proof (cases "flt L n1 D \<rho> \<psi>")
    case e2: (fields n2 b2 \<psi>')
    show ?thesis
      using same_binary[OF ih(1)[unfolded e1 prod.case] ih(2)[OF e1[symmetric] refl refl, unfolded e2 prod.case]
          flt_names(1)[of L n D \<rho> \<phi>, unfolded e1 prod.case], where Q="\<lambda>V V'. val V (F \<phi> \<psi>) = val V' (F \<phi>' \<psi>')", OF F]
      by (simp add: e1 e2)
  qed
qed

lemma val_flt:
  fixes \<phi> :: "'t Formula.formula" and l :: "'t Formula.formula list" and r :: "'t Formula.formula Regex.regex"
  shows "case flt L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow>
    same n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) bs (\<lambda>V V'. val V \<phi> = val V' \<phi>')"
  "case flt_in L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow>
    same n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) bs (\<lambda>V V'. val V \<phi> = val V' \<phi>')"
  "case flt_list L n D \<rho> l of (n', bs, l') \<Rightarrow>
    same n D \<rho> (\<Union>\<phi>\<in>set l. set (pred_names \<phi>)) (\<Union>\<phi>\<in>set l. preds \<phi>) bs (\<lambda>V V'. map (val V) l = map (val V') l')"
  "case flt_regex L n D \<rho> r of (n', bs, r') \<Rightarrow>
    same n D \<rho> (\<Union>\<phi>\<in>Regex.atms r. set (pred_names \<phi>)) (Regex.fv_regex preds r) bs
      (\<lambda>V V'. Regex.map_regex (val V) r = Regex.map_regex (val V') r')"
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
    note c = cand_SomeD[OF x]
    have ih: "same n m \<rho> (set (pred_names \<phi>)) (preds \<phi>) b1 (\<lambda>V V'. val V \<chi> = val V' \<chi>')"
      using 1(2)[OF x refl refl, unfolded e prod.case] by (simp add: c(3))
    have nfv: "Formula.nfv \<chi>' = length vs"
      using nfv_eqI[of \<chi>' \<chi>] fvi_flt(2)[of \<chi> L n m \<rho>] c(6) by (simp add: e)
    show ?thesis
      unfolding flt.simps[of _ _ _ _ \<phi>] x option.case prod.case e Let_def same_def
    proof (intro allI impI)
      fix V and W :: "nat \<Rightarrow> Formula.name \<times> nat \<rightharpoonup> 'v"
      assume env: "env_ok L n D \<rho> (set (pred_names \<phi>)) (preds \<phi>)" and lnk: "link \<rho> D (preds \<phi>) V W"
        and dfs: "defs L D (b1 @ [(m, n1, \<chi>')]) dval W"
      have m: "m \<le> D"
        using c(2) by simp
      have "val V \<chi> = val (W m) \<chi>'"
        using ih env_ok_level[OF env, of m] link_level[OF lnk m] defs_level[of L D b1 dval W m] m dfs c(1)
        by (auto simp: same_def)
      moreover have "W D (float_name L n1, length vs) = Some (val (W m) \<chi>')"
        using dfs m by (simp add: defs_def nfv)
      ultimately have "W D (float_name L n1, length vs) = Some (val V (map_vars (var_pos vs) \<phi>))"
        by (simp add: c(3))
      then show "val V \<phi> = val (W D) (Formula.Pred (float_name L n1) (map Formula.Var vs))"
        by (rule val_vars[OF c(4), symmetric])
    qed
  qed
next
  case (2 n D \<rho> e ts)
  show ?case
    unfolding flt_in.simps prod.case same_def
  proof (intro allI impI)
    fix V and W :: "nat \<Rightarrow> Formula.name \<times> nat \<rightharpoonup> 'v"
    assume "env_ok L n D \<rho> (set (pred_names (Formula.Pred e ts :: 't Formula.formula))) (preds (Formula.Pred e ts :: 't Formula.formula))"
      "link \<rho> D (preds (Formula.Pred e ts :: 't Formula.formula)) V W"
    then have "W D (fst (look \<rho> (e, length ts)), length ts) = V (e, length ts)"
      "fst (look \<rho> (e, length ts)) \<noteq> e \<longrightarrow> V (e, length ts) \<noteq> None"
      by (auto simp: env_ok_def link_def)
    then show "val V (Formula.Pred e ts) = val (W D) (Formula.Pred (fst (look \<rho> (e, length ts))) ts)"
      by (rule val_Pred[symmetric])
  qed
next
  case (3 n D \<rho> p \<phi> \<psi>)
  show ?case
  proof (cases "level \<rho> \<phi> < D")
    case True
    let ?m = "level \<rho> \<phi>"
    obtain n1 b1 \<phi>' where e1: "flt_in L n ?m \<rho> \<phi> = (n1, b1, \<phi>')"
      by (cases "flt_in L n ?m \<rho> \<phi>")
    let ?\<rho> = "((p, Formula.nfv \<phi>), (float_name L n1, ?m)) # \<rho>"
    obtain n2 b2 \<psi>' where e2: "flt L (Suc n1) D ?\<rho> \<psi> = (n2, b2, \<psi>')"
      by (cases "flt L (Suc n1) D ?\<rho> \<psi>")
    note ih1 = 3(1)[OF refl True, unfolded e1 prod.case]
    note ih2 = 3(2)[OF refl True e1[symmetric] refl, unfolded e2 prod.case]
    have nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
      using nfv_eqI[of \<phi>' \<phi>] fvi_flt(2)[of \<phi> L n ?m \<rho>] by (simp add: e1)
    show ?thesis
      unfolding flt_in.simps Let_def if_P[OF True] e1 e2 prod.case same_def
    proof (intro allI impI)
      fix V and W :: "nat \<Rightarrow> Formula.name \<times> nat \<rightharpoonup> 'v"
      assume env: "env_ok L n D \<rho> (set (pred_names (Formula.Let p \<phi> \<psi>))) (preds (Formula.Let p \<phi> \<psi>))"
        and lnk: "link \<rho> D (preds (Formula.Let p \<phi> \<psi>)) V W"
        and dfs: "defs L D (b1 @ (?m, n1, \<phi>') # b2) dval W"
      have m: "?m \<le> D"
        using True by simp
      have env1: "env_ok L n ?m \<rho> (set (pred_names \<phi>)) (preds \<phi>)"
        by (rule env_ok_level[OF env_ok_mono[OF env]]) auto
      then have "n \<le> n1"
        using flt_names(2)[of L n ?m \<rho> \<phi>] by (auto simp: e1 flt_ok_def intro: bnds_ok_le)
      then have env2: "env_ok L (Suc n1) D ?\<rho> (set (pred_names \<psi>)) (preds \<psi>)"
        by (intro env_ok_let[OF env_ok_mono[OF env order_refl]]) (use env m in \<open>auto simp: env_ok_def\<close>)
      have "link \<rho> ?m (preds \<phi>) V W"
        by (rule link_level[OF link_mono[OF lnk] m]) simp
      then have v: "val V \<phi> = val (W ?m) \<phi>'"
        using ih1 env1 defs_level[of L D b1 dval W ?m] dfs m by (auto simp: same_def)
      have "link ?\<rho> D (preds \<psi>) (V((p, Formula.nfv \<phi>) \<mapsto> val V \<phi>)) W"
        by (rule link_let[OF link_mono[OF lnk]]) (use dfs in \<open>auto simp: v defs_def nfv\<close>)
      then show "val V (Formula.Let p \<phi> \<psi>) = val (W D) \<psi>'"
        using ih2 env2 dfs defs_Cons[of L D _ b2 dval W] unfolding same_def val_Let by simp
    qed
  next
    case False
    let ?\<rho> = "((p, Formula.nfv \<phi>), (p, D)) # \<rho>"
    obtain n1 b1 \<phi>' where e1: "flt L n D \<rho> \<phi> = (n1, b1, \<phi>')"
      by (cases "flt L n D \<rho> \<phi>")
    obtain n2 b2 \<psi>' where e2: "flt L n1 D ?\<rho> \<psi> = (n2, b2, \<psi>')"
      by (cases "flt L n1 D ?\<rho> \<psi>")
    note ih1 = 3(3)[OF refl False, unfolded e1 prod.case]
    note ih2 = 3(4)[OF refl False e1[symmetric] refl, unfolded e2 prod.case]
    have nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
      using nfv_eqI[of \<phi>' \<phi>] fvi_flt(1)[of \<phi> L n D \<rho>] by (simp add: e1)
    have ok1: "flt_ok L n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) n1 b1 (preds \<phi>')"
      using flt_names(1)[of L n D \<rho> \<phi>] by (simp add: e1)
    have ok2: "flt_ok L n1 D ?\<rho> (insert p (set (pred_names \<psi>))) (preds \<psi>) n2 b2 (preds \<psi>')"
      using flt_names(1)[of L n1 D ?\<rho> \<psi>] by (auto simp: e2 intro: flt_ok_mono)
    have ih2': "same n1 D ?\<rho> (insert p (set (pred_names \<psi>))) (preds \<psi>) b2 (\<lambda>V V'. val V \<psi> = val V' \<psi>')"
      by (rule same_mono[OF ih2]) auto
    show ?thesis
      unfolding flt_in.simps Let_def if_not_P[OF False] e1 e2 prod.case
      by (rule same_mono[OF same_binary[OF ih1 same_bind[OF ih2' ok2] ok1, where Q="\<lambda>V V'. val V (Formula.Let p \<phi> \<psi>) = val V' (Formula.Let p \<phi>' \<psi>')"]])
        (auto simp: val_Let nfv)
  qed
next
  case (4 n D \<rho> p \<phi> \<psi>)
  let ?\<rho> = "((p, Formula.nfv \<phi>), (p, Suc D)) # \<rho>"
  obtain n1 b1 \<phi>' where e1: "flt L n D \<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D \<rho> \<phi>")
  obtain n2 b2 \<psi>' where e2: "flt L n1 (Suc D) ?\<rho> \<psi> = (n2, b2, \<psi>')"
    by (cases "flt L n1 (Suc D) ?\<rho> \<psi>")
  note ih1 = 4(1)[unfolded e1 prod.case]
  note ih2 = 4(2)[OF e1[symmetric] refl, unfolded e2 prod.case]
  have nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
    using nfv_eqI[of \<phi>' \<phi>] fvi_flt(1)[of \<phi> L n D \<rho>] by (simp add: e1)
  let ?here = "filter (\<lambda>(l, _). \<not> l < D) b2"
  show ?case
    unfolding flt_in.simps Let_def e1 e2 prod.case same_def
  proof (intro allI impI)
    fix V and W :: "nat \<Rightarrow> Formula.name \<times> nat \<rightharpoonup> 'v"
    assume env: "env_ok L n D \<rho> (set (pred_names (Formula.Frz p \<phi> \<psi>))) (preds (Formula.Frz p \<phi> \<psi>))"
      and lnk: "link \<rho> D (preds (Formula.Frz p \<phi> \<psi>)) V W"
      and dfs: "defs L D (b1 @ filter (\<lambda>(l, _). l < D) b2) dval W"
    have p: "name_len p \<le> L"
      using env by (simp add: env_ok_def)
    have env1: "env_ok L n D \<rho> (set (pred_names \<phi>)) (preds \<phi>)"
      by (rule env_ok_mono[OF env]) auto
    then have b1: "bnds_ok L n n1 D b1" "\<forall>pn\<in>preds \<phi>'. old L n1 (fst pn)"
      using flt_names(1)[of L n D \<rho> \<phi>] by (auto simp: e1 flt_ok_def)
    have env': "env_ok L n1 D \<rho> (set (pred_names \<psi>)) (preds \<psi> - {(p, Formula.nfv \<phi>)})"
      by (rule env_ok_mono[OF env bnds_ok_le[OF b1(1)]]) auto
    have env2: "env_ok L n1 (Suc D) ?\<rho> (set (pred_names \<psi>)) (preds \<psi>)"
      by (rule env_ok_bind[OF env' p]) simp
    then have b2: "bnds_ok L n1 n2 (Suc D) b2"
      using flt_names(1)[of L n1 "Suc D" ?\<rho> \<psi>] by (simp add: e2 flt_ok_def)
    have v: "val V \<phi> = val (W D) \<phi>'"
      using ih1 env1 link_mono[OF lnk, of "preds \<phi>"] dfs by (auto simp: same_def)
    also have "\<dots> = val (ext L dval ?here (W D)) \<phi>'"
      using b1(2) by (intro val_preds) (simp add: ext_old[OF bnds_ok_filter[OF b2]])
    finally have v: "val V \<phi> = val (ext L dval ?here (W D)) \<phi>'" .
    have lnk': "link \<rho> D (preds \<psi> - {(p, Formula.nfv \<phi>)}) V W"
      by (rule link_mono[OF lnk]) simp
    have dfs': "defs L D (filter (\<lambda>(l, _). l < D) b2) dval W"
      using dfs by simp
    show "val V (Formula.Frz p \<phi> \<psi>) = val (W D) (lets L ?here (Formula.Frz p \<phi>' \<psi>'))"
      unfolding val_lets
    proof (rule val_Frz[OF v nfv])
      fix x
      note fe = frz_env[of dval, OF dval_preds b2 env' p lnk' dfs', where x=x]
      show "val (V((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi> = val ((ext L dval ?here (W D))((p, Formula.nfv \<phi>) \<mapsto> x)) \<psi>'"
        using ih2 env2 fe unfolding same_def by fastforce
    qed
  qed
next
  case (5 n D \<rho> p \<phi> \<psi>)
  let ?\<rho> = "((p, Formula.nfv \<phi>), (p, D)) # \<rho>"
  let ?N = "insert p (set (pred_names \<phi>) \<union> set (pred_names \<psi>))"
  obtain n1 b1 \<phi>' where e1: "flt L n D ?\<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D ?\<rho> \<phi>")
  obtain n2 b2 \<psi>' where e2: "flt L n1 D ?\<rho> \<psi> = (n2, b2, \<psi>')"
    by (cases "flt L n1 D ?\<rho> \<psi>")
  note ih1 = 5(1)[OF refl, unfolded e1 prod.case]
  note ih2 = 5(2)[OF refl e1[symmetric] refl, unfolded e2 prod.case]
  have nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
    using nfv_eqI[of \<phi>' \<phi>] fvi_flt(1)[of \<phi> L n D ?\<rho>] by (simp add: e1)
  have ok1: "flt_ok L n D ?\<rho> (set (pred_names \<phi>)) (preds \<phi>) n1 b1 (preds \<phi>')"
    using flt_names(1)[of L n D ?\<rho> \<phi>] by (simp add: e1)
  have ok2: "flt_ok L n1 D ?\<rho> (set (pred_names \<psi>)) (preds \<psi>) n2 b2 (preds \<psi>')"
    using flt_names(1)[of L n1 D ?\<rho> \<psi>] by (simp add: e2)
  have ih: "same n D ?\<rho> ?N (preds \<phi> \<union> preds \<psi>) (b1 @ b2) (\<lambda>V V'. val V \<phi> = val V' \<phi>' \<and> val V \<psi> = val V' \<psi>')"
    by (rule same_mono[OF same_binary[OF ih1 ih2 ok1, where Q="\<lambda>V V'. val V \<phi> = val V' \<phi>' \<and> val V \<psi> = val V' \<psi>'"]]) auto
  show ?case
    unfolding flt_in.simps Let_def e1 e2 prod.case
    by (rule same_mono[OF same_bind[OF ih flt_ok_mono[OF flt_ok_binary[OF ok1 ok2]]]])
      (auto intro!: val_LetPast[OF nfv])
next
  case (6 n D \<rho> p \<phi> \<psi>)
  let ?\<rho> = "((p, Formula.nfv \<phi>), (p, D)) # \<rho>"
  let ?N = "insert p (set (pred_names \<phi>) \<union> set (pred_names \<psi>))"
  obtain n1 b1 \<phi>' where e1: "flt L n D ?\<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D ?\<rho> \<phi>")
  obtain n2 b2 \<psi>' where e2: "flt L n1 D ?\<rho> \<psi> = (n2, b2, \<psi>')"
    by (cases "flt L n1 D ?\<rho> \<psi>")
  note ih1 = 6(1)[OF refl, unfolded e1 prod.case]
  note ih2 = 6(2)[OF refl e1[symmetric] refl, unfolded e2 prod.case]
  have nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
    using nfv_eqI[of \<phi>' \<phi>] fvi_flt(1)[of \<phi> L n D ?\<rho>] by (simp add: e1)
  have ok1: "flt_ok L n D ?\<rho> (set (pred_names \<phi>)) (preds \<phi>) n1 b1 (preds \<phi>')"
    using flt_names(1)[of L n D ?\<rho> \<phi>] by (simp add: e1)
  have ok2: "flt_ok L n1 D ?\<rho> (set (pred_names \<psi>)) (preds \<psi>) n2 b2 (preds \<psi>')"
    using flt_names(1)[of L n1 D ?\<rho> \<psi>] by (simp add: e2)
  have ih: "same n D ?\<rho> ?N (preds \<phi> \<union> preds \<psi>) (b1 @ b2) (\<lambda>V V'. val V \<phi> = val V' \<phi>' \<and> val V \<psi> = val V' \<psi>')"
    by (rule same_mono[OF same_binary[OF ih1 ih2 ok1, where Q="\<lambda>V V'. val V \<phi> = val V' \<phi>' \<and> val V \<psi> = val V' \<psi>'"]]) auto
  show ?case
    unfolding flt_in.simps Let_def e1 e2 prod.case
    by (rule same_mono[OF same_bind[OF ih flt_ok_mono[OF flt_ok_binary[OF ok1 ok2]]]])
      (auto intro!: val_LetRec[OF nfv])
next
  case (7 n D \<rho>)
  then show ?case
    unfolding flt_in.simps pred_names.simps preds.simps by (rule same_unary) (drule (1) val_unary, elim conjE, assumption)
next
  case (11 n D \<rho>)
  then show ?case
    unfolding flt_in.simps pred_names.simps preds.simps by (rule same_unary) (drule (1) val_unary, elim conjE, assumption)
next
  case (12 n D \<rho>)
  then show ?case
    unfolding flt_in.simps pred_names.simps preds.simps by (rule same_unary) (drule (1) val_unary, elim conjE, assumption)
next
  case (13 n D \<rho>)
  then show ?case
    unfolding flt_in.simps pred_names.simps preds.simps by (rule same_unary) (drule (1) val_unary, elim conjE, assumption)
next
  case (14 n D \<rho>)
  then show ?case
    unfolding flt_in.simps pred_names.simps preds.simps by (rule same_unary) (drule (1) val_unary, elim conjE, assumption)
next
  case (8 n D \<rho> \<phi> \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append by (rule same_pair[OF 8]) (assumption+, drule (1) val_binary, elim conjE, assumption)
next
  case (9 n D \<rho> \<phi> \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append by (rule same_pair[OF 9]) (assumption+, drule (1) val_binary, elim conjE, assumption)
next
  case (15 n D \<rho> \<phi> I \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append by (rule same_pair[OF 15]) (assumption+, drule (1) val_binary, elim conjE, assumption)
next
  case (16 n D \<rho> \<phi> I \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append by (rule same_pair[OF 16]) (assumption+, drule (1) val_binary, elim conjE, assumption)
next
  case (17 n D \<rho> \<phi> I \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append by (rule same_pair[OF 17]) (assumption+, drule (1) val_binary, elim conjE, assumption)
next
  case (18 n D \<rho> \<phi> I \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append by (rule same_pair[OF 18]) (assumption+, drule (1) val_binary, elim conjE, assumption)
next
  case (10 n D \<rho> l)
  then show ?case
    by (auto simp: Let_def same_def split: prod.splits intro!: val_Ands)
next
  case (19 n D \<rho> I r)
  then show ?case
    by (auto simp: Let_def same_def split: prod.splits intro!: val_Match[THEN conjunct1])
next
  case (20 n D \<rho> I r)
  then show ?case
    by (auto simp: Let_def same_def split: prod.splits intro!: val_Match[THEN conjunct2])
next
  case (23 n D \<rho> \<phi> l)
  obtain n1 b1 \<phi>' where e1: "flt L n D \<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D \<rho> \<phi>")
  obtain n2 b2 l' where e2: "flt_list L n1 D \<rho> l = (n2, b2, l')"
    by (cases "flt_list L n1 D \<rho> l")
  show ?case
    using same_binary[OF 23(1)[unfolded e1 prod.case] 23(2)[OF e1[symmetric] refl refl, unfolded e2 prod.case]
        flt_names(1)[of L n D \<rho> \<phi>, unfolded e1 prod.case],
        where Q="\<lambda>V V'. map (val V) (\<phi> # l) = map (val V') (\<phi>' # l')"]
    by (simp add: e1 e2)
next
  case (26 n D \<rho> r s)
  obtain n1 b1 r' where e1: "flt_regex L n D \<rho> r = (n1, b1, r')"
    by (cases "flt_regex L n D \<rho> r")
  obtain n2 b2 s' where e2: "flt_regex L n1 D \<rho> s = (n2, b2, s')"
    by (cases "flt_regex L n1 D \<rho> s")
  show ?case
    using same_binary[OF 26(1)[unfolded e1 prod.case] 26(2)[OF e1[symmetric] refl refl, unfolded e2 prod.case]
        flt_names(4)[of L n D \<rho> r, unfolded e1 prod.case],
        where Q="\<lambda>V V'. Regex.map_regex (val V) (Regex.Plus r s) = Regex.map_regex (val V') (Regex.Plus r' s')"]
    by (simp add: e1 e2)
next
  case (27 n D \<rho> r s)
  obtain n1 b1 r' where e1: "flt_regex L n D \<rho> r = (n1, b1, r')"
    by (cases "flt_regex L n D \<rho> r")
  obtain n2 b2 s' where e2: "flt_regex L n1 D \<rho> s = (n2, b2, s')"
    by (cases "flt_regex L n1 D \<rho> s")
  show ?case
    using same_binary[OF 27(1)[unfolded e1 prod.case] 27(2)[OF e1[symmetric] refl refl, unfolded e2 prod.case]
        flt_names(4)[of L n D \<rho> r, unfolded e1 prod.case],
        where Q="\<lambda>V V'. Regex.map_regex (val V) (Regex.Times r s) = Regex.map_regex (val V') (Regex.Times r' s')"]
    by (simp add: e1 e2)
qed (auto simp: Let_def same_def split: prod.splits intro: val_preds)

end

end
subsection \<open>Satisfaction and progress\<close>

lemma nth_var_pos: "set vs = Formula.fv \<phi> \<Longrightarrow> \<forall>x\<in>Formula.fv \<phi>. map f vs ! var_pos vs x = f x"
  using var_pos[of _ vs] by simp

interpretation sat: compositional "\<lambda>V \<phi> v i. Formula.sat \<sigma> V v i \<phi>" for \<sigma>
proof (standard, goal_cases)
  case (1 \<phi> V V')
  then show ?case
    using sat_preds_cong[of \<phi> V V'] by (simp add: fun_eq_iff)
next
  case (2 vs \<phi> V p V')
  then show ?case
    using sat_map_vars[OF nth_var_pos[of vs \<phi>]] by (simp add: fun_eq_iff o_def)
next
  case (3 V p ts V' e)
  then show ?case
    by (auto simp: fun_eq_iff split: option.splits)
next
  case (6 \<phi>' \<phi> V p V' \<psi> \<psi>')
  then show ?case
    by (simp add: Let_def)
next
  case (7 \<phi>' \<phi> V p V' \<psi> \<psi>')
  then show ?case
    by (simp add: Let_def)
next
  case (8 V \<phi> V' \<phi>' t y \<omega> tys f I)
  then show ?case
    by (simp add: fun_eq_iff split: nat.split)
next
  case (10 V l V' l')
  have "(\<forall>\<phi>\<in>set l. Formula.sat \<sigma> V v i \<phi>) \<longleftrightarrow> (\<forall>\<phi>\<in>set l'. Formula.sat \<sigma> V' v i \<phi>)" for v i
    using arg_cong[OF 10, of "\<lambda>xs. \<forall>P\<in>set xs. P v i"] by simp
  then show ?case
    by (simp add: fun_eq_iff)
next
  case (11 V r V' r' I)
  have "Regex.match (Formula.sat \<sigma> V v) r = Regex.match (Formula.sat \<sigma> V' v) r'" for v
    using arg_cong[OF 11, of "Regex.match (\<lambda>i P. P v i)"] by (simp add: match_map_regex)
  then show ?case
    by (simp add: fun_eq_iff)
qed (simp_all add: fun_eq_iff)

interpretation progress: compositional "\<lambda>P \<phi>. progress \<sigma> P \<phi> j" for \<sigma> j
proof (standard, goal_cases)
  case (1 \<phi> V V')
  then show ?case
    by (rule progress_preds_cong)
next
  case (9 V \<phi> V' \<phi>' \<psi> \<psi>' I)
  then show ?case
    using progress_Release_cong[OF 9] by simp
next
  case (10 V l V' l')
  then have "(\<lambda>\<phi>. progress \<sigma> V \<phi> j) ` set l = (\<lambda>\<phi>. progress \<sigma> V' \<phi> j) ` set l'"
    by (metis list.set_map)
  moreover have "l = [] \<longleftrightarrow> l' = []"
    using 10 by auto
  ultimately show ?case
    by simp
next
  case (11 V r V' r' I)
  have "(\<lambda>\<phi>. progress \<sigma> V \<phi> j) ` Regex.atms r = (\<lambda>\<phi>. progress \<sigma> V' \<phi> j) ` Regex.atms r'"
    using arg_cong[OF 11, of Regex.atms] by (simp add: regex.set_map)
  moreover from this have "Regex.atms r = {} \<longleftrightarrow> Regex.atms r' = {}"
    by auto
  ultimately have "progress_regex \<sigma> V r j = progress_regex \<sigma> V' r' j"
    by (simp add: progress_regex_def)
  then show ?case
    by simp
qed (simp_all add: frz_progress_def letpast_progress_def letrec_progress_def split: option.splits)

subsection \<open>Typing\<close>

context
  fixes L :: nat
begin

text \<open>A typing derivation picks the types of every definition.  @{text "Ty k"} is the choice for the
  @{text k}-th floated one.\<close>

definition tdefs :: "(nat \<Rightarrow> ty list) \<Rightarrow> ty bnd list \<Rightarrow> (nat \<Rightarrow> sig) \<Rightarrow> bool" where
  "tdefs Ty bs W \<longleftrightarrow> (\<forall>(l, k, \<chi>)\<in>set bs. \<exists>E. W l, E \<turnstile> \<chi> \<and> Ty k = tabulate E 0 (Formula.nfv \<chi>))"

abbreviation "tval \<equiv> \<lambda>Ty (_ :: sig) (k :: nat) (_ :: ty Formula.formula). Ty k"

definition typed :: "nat \<Rightarrow> nat \<Rightarrow> lenv \<Rightarrow> Formula.name set \<Rightarrow> (Formula.name \<times> nat) set \<Rightarrow> ty bnd list \<Rightarrow>
    sig \<Rightarrow> (sig \<Rightarrow> bool) \<Rightarrow> bool" where
  "typed n D \<rho> N A bs S Q \<longleftrightarrow> (env_ok L n D \<rho> N A \<longrightarrow>
     (\<exists>Ty. \<forall>W. link \<rho> D A S W \<longrightarrow> defs L D bs (tval Ty) W \<longrightarrow> Q (W D) \<and> tdefs Ty bs W))"

lemma tdefs_append[simp]: "tdefs Ty (b1 @ b2) W \<longleftrightarrow> tdefs Ty b1 W \<and> tdefs Ty b2 W"
  by (simp add: tdefs_def ball_Un)

lemma tdefs_Cons: "tdefs Ty (b # bs) W \<longleftrightarrow> tdefs Ty [b] W \<and> tdefs Ty bs W"
  by (simp add: tdefs_def)

lemma defs_Ty_cong: "\<forall>(l, k, \<chi>)\<in>set bs. Ty k = Ty' k \<Longrightarrow> defs L D bs (tval Ty) W \<longleftrightarrow> defs L D bs (tval Ty') W"
  unfolding defs_def by (intro ball_cong refl) auto

lemma tdefs_cong: "\<forall>(l, k, \<chi>)\<in>set bs. Ty k = Ty' k \<Longrightarrow> tdefs Ty bs W \<longleftrightarrow> tdefs Ty' bs W"
  unfolding tdefs_def by (intro ball_cong refl) (clarsimp, drule (1) bspec, simp)

lemma typed_mono:
  assumes "typed n D \<rho> N A bs S Q" "N \<subseteq> N'" "A \<subseteq> A'" "\<And>S'. Q S' \<Longrightarrow> Q' S'"
  shows "typed n D \<rho> N' A' bs S Q'"
  unfolding typed_def
proof
  assume env: "env_ok L n D \<rho> N' A'"
  obtain Ty where Ty: "\<And>W. link \<rho> D A S W \<Longrightarrow> defs L D bs (tval Ty) W \<Longrightarrow> Q (W D) \<and> tdefs Ty bs W"
    using assms(1) env_ok_mono[OF env order_refl assms(2,3)] unfolding typed_def by blast
  then show "\<exists>Ty. \<forall>W. link \<rho> D A' S W \<longrightarrow> defs L D bs (tval Ty) W \<longrightarrow> Q' (W D) \<and> tdefs Ty bs W"
    using link_mono[OF _ assms(3)] assms(4) by (intro exI[of _ Ty]) blast
qed

lemma typed_binary:
  assumes "typed n D \<rho> N1 A1 b1 S Q1" "typed n1 D \<rho> N2 A2 b2 S Q2"
    and "flt_ok L n D \<rho> N1 A1 n1 b1 A1'" "flt_ok L n1 D \<rho> N2 A2 n2 b2 A2'"
    and "\<And>S'. Q1 S' \<Longrightarrow> Q2 S' \<Longrightarrow> Q S'"
  shows "typed n D \<rho> (N1 \<union> N2) (A1 \<union> A2) (b1 @ b2) S Q"
  unfolding typed_def
proof
  assume env: "env_ok L n D \<rho> (N1 \<union> N2) (A1 \<union> A2)"
  have e1: "env_ok L n D \<rho> N1 A1"
    by (rule env_ok_mono[OF env]) auto
  then have b1: "bnds_ok L n n1 D b1"
    using assms(3) by (simp add: flt_ok_def)
  have e2: "env_ok L n1 D \<rho> N2 A2"
    by (rule env_ok_mono[OF env bnds_ok_le[OF b1]]) auto
  then have b2: "bnds_ok L n1 n2 D b2"
    using assms(4) by (simp add: flt_ok_def)
  obtain Ty1 where Ty1: "\<And>W. link \<rho> D A1 S W \<Longrightarrow> defs L D b1 (tval Ty1) W \<Longrightarrow> Q1 (W D) \<and> tdefs Ty1 b1 W"
    using assms(1) e1 unfolding typed_def by blast
  obtain Ty2 where Ty2: "\<And>W. link \<rho> D A2 S W \<Longrightarrow> defs L D b2 (tval Ty2) W \<Longrightarrow> Q2 (W D) \<and> tdefs Ty2 b2 W"
    using assms(2) e2 unfolding typed_def by blast
  let ?Ty = "\<lambda>k. if k < n1 then Ty1 k else Ty2 k"
  have c1: "\<forall>(l, k, \<chi>)\<in>set b1. ?Ty k = Ty1 k" and c2: "\<forall>(l, k, \<chi>)\<in>set b2. ?Ty k = Ty2 k"
    using b1 b2 by (auto simp: bnds_ok_def)
  show "\<exists>Ty. \<forall>W. link \<rho> D (A1 \<union> A2) S W \<longrightarrow> defs L D (b1 @ b2) (tval Ty) W \<longrightarrow> Q (W D) \<and> tdefs Ty (b1 @ b2) W"
    using Ty1 Ty2 assms(5) link_mono[OF _ Un_upper1[of A1 A2]] link_mono[OF _ Un_upper2[of A2 A1]]
    by (intro exI[of _ ?Ty]) (simp add: defs_Ty_cong[OF c1] defs_Ty_cong[OF c2] tdefs_cong[OF c1] tdefs_cong[OF c2], blast)
qed

lemma typed_bind:
  assumes "typed n D (((p, k), (p, D)) # \<rho>) N A bs (S((p, k) \<mapsto> x)) Q"
    "flt_ok L n D (((p, k), (p, D)) # \<rho>) N A n' bs A'" "p \<in> N"
  shows "typed n D \<rho> N (A - {(p, k)}) bs S (\<lambda>S'. Q (S'((p, k) \<mapsto> x)))"
  unfolding typed_def
proof
  assume env: "env_ok L n D \<rho> N (A - {(p, k)})"
  have p: "name_len p \<le> L"
    using env assms(3) by (auto simp: env_ok_def)
  have env': "env_ok L n D (((p, k), (p, D)) # \<rho>) N A"
    by (rule env_ok_bind[OF env p order_refl])
  then have b: "bnds_ok L n n' D bs"
    using assms(2) by (simp add: flt_ok_def)
  obtain Ty where Ty: "\<And>W. link (((p, k), (p, D)) # \<rho>) D A (S((p, k) \<mapsto> x)) W \<Longrightarrow> defs L D bs (tval Ty) W \<Longrightarrow>
      Q (W D) \<and> tdefs Ty bs W"
    using assms(1) env' unfolding typed_def by blast
  show "\<exists>Ty. \<forall>W. link \<rho> D (A - {(p, k)}) S W \<longrightarrow> defs L D bs (tval Ty) W \<longrightarrow> Q ((W D)((p, k) \<mapsto> x)) \<and> tdefs Ty bs W"
  proof (intro exI[of _ Ty] allI impI)
    fix W :: "nat \<Rightarrow> sig"
    assume lnk: "link \<rho> D (A - {(p, k)}) S W" and dfs: "defs L D bs (tval Ty) W"
    have "l \<noteq> D" if "(l, k', \<chi>) \<in> set bs" for l k' \<chi>
      using b that by (auto simp: bnds_ok_def)
    then have "tdefs Ty bs (W(D := (W D)((p, k) \<mapsto> x))) \<longleftrightarrow> tdefs Ty bs W"
      unfolding tdefs_def by (intro ball_cong refl) auto
    then show "Q ((W D)((p, k) \<mapsto> x)) \<and> tdefs Ty bs W"
      using Ty[OF link_bind[OF lnk env p] defs_bind[OF dfs b p]] by simp
  qed
qed

lemma wty_lets:
  "bnds_ok L n n' D bs \<Longrightarrow> \<forall>(l, k, \<chi>)\<in>set bs. \<exists>E. ext L (tval Ty) bs V, E \<turnstile> \<chi> \<and> Ty k = tabulate E 0 (Formula.nfv \<chi>) \<Longrightarrow>
    ext L (tval Ty) bs V, E \<turnstile> \<phi> \<Longrightarrow> V, E \<turnstile> lets L bs \<phi>"
proof (induct bs arbitrary: V n)
  case (Cons b bs)
  obtain l k \<chi> where b: "b = (l, k, \<chi>)"
    by (cases b)
  let ?V = "V((float_name L k, Formula.nfv \<chi>) \<mapsto> Ty k)"
  have ok: "bnds_ok L (Suc k) n' D bs" and o: "\<forall>pn\<in>preds \<chi>. old L k (fst pn)"
    using Cons(2) by (fastforce simp: bnds_ok_def b)+
  obtain E' where E': "ext L (tval Ty) bs ?V, E' \<turnstile> \<chi>" "Ty k = tabulate E' 0 (Formula.nfv \<chi>)"
    using Cons(3) by (auto simp: b)
  have "\<forall>pn\<in>preds \<chi>. ext L (tval Ty) bs ?V pn = V pn"
  proof
    fix pn
    assume "pn \<in> preds \<chi>"
    with o have k: "old L k (fst pn)"
      by blast
    then have "fst pn \<noteq> float_name L k"
      by auto
    then show "ext L (tval Ty) bs ?V pn = V pn"
      using ext_old[OF ok, of pn "tval Ty" ?V] old_mono[OF k, of "Suc k"] by (cases pn) auto
  qed
  then have "V, E' \<turnstile> \<chi>"
    using wty_preds_cong[OF E'(1)] by blast
  moreover have "?V, E \<turnstile> lets L bs \<phi>"
    by (rule Cons(1)[OF ok]) (use Cons(3,4) in \<open>simp_all add: b del: fun_upd_apply\<close>)
  ultimately show ?case
    using E'(2) by (auto simp: b intro!: wty_formula.Let[where E'=E'])
qed simp

lemma typed_unary:
  assumes ih: "case flt L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow> \<forall>S E. S, E \<turnstile> \<phi> \<longrightarrow>
      typed n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) bs S (\<lambda>S'. S', E \<turnstile> \<phi>')"
    and F: "\<And>S E. S, E \<turnstile> F \<phi> \<Longrightarrow> \<exists>E'. (S, E' \<turnstile> \<phi>) \<and> (\<forall>S \<phi>'. (S, E' \<turnstile> \<phi>') \<longrightarrow> (S, E \<turnstile> F \<phi>'))"
  shows "case (let (n1, b1, \<phi>') = flt L n D \<rho> \<phi> in (n1, b1, F \<phi>')) of (n', bs, \<phi>') \<Rightarrow> \<forall>S E. S, E \<turnstile> F \<phi> \<longrightarrow>
    typed n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) bs S (\<lambda>S'. S', E \<turnstile> \<phi>')"
proof (cases "flt L n D \<rho> \<phi>")
  case e: (fields n1 b1 \<phi>')
  show ?thesis
    unfolding e Let_def prod.case
  proof (intro allI impI)
    fix S E
    assume "S, E \<turnstile> F \<phi>"
    from F[OF this] obtain E' where E': "S, E' \<turnstile> \<phi>" "\<And>S \<phi>'. S, E' \<turnstile> \<phi>' \<Longrightarrow> S, E \<turnstile> F \<phi>'"
      by blast
    show "typed n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) b1 S (\<lambda>S'. S', E \<turnstile> F \<phi>')"
      by (rule typed_mono[OF ih[unfolded e prod.case, rule_format, OF E'(1)] order_refl order_refl E'(2)])
  qed
qed

lemma typed_pair:
  assumes ih: "case flt L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow> \<forall>S E. S, E \<turnstile> \<phi> \<longrightarrow>
      typed n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) bs S (\<lambda>S'. S', E \<turnstile> \<phi>')"
    "\<And>x xa y xb ya. x = flt L n D \<rho> \<phi> \<Longrightarrow> (xa, y) = x \<Longrightarrow> (xb, ya) = y \<Longrightarrow>
      case flt L xa D \<rho> \<psi> of (n', bs, \<phi>') \<Rightarrow> \<forall>S E. S, E \<turnstile> \<psi> \<longrightarrow>
      typed xa D \<rho> (set (pred_names \<psi>)) (preds \<psi>) bs S (\<lambda>S'. S', E \<turnstile> \<phi>')"
    and F: "\<And>S E \<phi>' \<psi>'. S, E \<turnstile> \<phi>' \<Longrightarrow> S, E \<turnstile> \<psi>' \<Longrightarrow> S, E \<turnstile> F \<phi>' \<psi>'"
      "\<And>S E. S, E \<turnstile> F \<phi> \<psi> \<Longrightarrow> (S, E \<turnstile> \<phi>) \<and> (S, E \<turnstile> \<psi>)"
  shows "case (let (n1, b1, \<phi>') = flt L n D \<rho> \<phi>; (n2, b2, \<psi>') = flt L n1 D \<rho> \<psi> in (n2, b1 @ b2, F \<phi>' \<psi>')) of
    (n', bs, \<phi>') \<Rightarrow> \<forall>S E. S, E \<turnstile> F \<phi> \<psi> \<longrightarrow>
      typed n D \<rho> (set (pred_names \<phi>) \<union> set (pred_names \<psi>)) (preds \<phi> \<union> preds \<psi>) bs S (\<lambda>S'. S', E \<turnstile> \<phi>')"
proof (cases "flt L n D \<rho> \<phi>")
  case e1: (fields n1 b1 \<phi>')
  show ?thesis
  proof (cases "flt L n1 D \<rho> \<psi>")
    case e2: (fields n2 b2 \<psi>')
    show ?thesis
      unfolding e1 e2 Let_def prod.case
    proof (intro allI impI)
      fix S E
      assume "S, E \<turnstile> F \<phi> \<psi>"
      then have \<phi>: "S, E \<turnstile> \<phi>" and \<psi>: "S, E \<turnstile> \<psi>"
        using F(2) by blast+
      show "typed n D \<rho> (set (pred_names \<phi>) \<union> set (pred_names \<psi>)) (preds \<phi> \<union> preds \<psi>) (b1 @ b2) S
        (\<lambda>S'. S', E \<turnstile> F \<phi>' \<psi>')"
        by (rule typed_binary[OF ih(1)[unfolded e1 prod.case, rule_format, OF \<phi>]
              ih(2)[OF e1[symmetric] refl refl, unfolded e2 prod.case, rule_format, OF \<psi>]
              flt_names(1)[of L n D \<rho> \<phi>, unfolded e1 prod.case] flt_names(1)[of L n1 D \<rho> \<psi>, unfolded e2 prod.case]])
          (rule F(1))
    qed
  qed
qed

lemma typed_flt:
  fixes \<phi> :: "ty Formula.formula" and l :: "ty Formula.formula list" and r :: "ty Formula.formula Regex.regex"
  shows "case flt L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow> \<forall>S E. S, E \<turnstile> \<phi> \<longrightarrow>
      typed n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) bs S (\<lambda>S'. S', E \<turnstile> \<phi>')"
    "case flt_in L n D \<rho> \<phi> of (n', bs, \<phi>') \<Rightarrow> \<forall>S E. S, E \<turnstile> \<phi> \<longrightarrow>
      typed n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) bs S (\<lambda>S'. S', E \<turnstile> \<phi>')"
    "case flt_list L n D \<rho> l of (n', bs, l') \<Rightarrow> \<forall>S E. (\<forall>\<phi>\<in>set l. S, E \<turnstile> \<phi>) \<longrightarrow>
      typed n D \<rho> (\<Union>\<phi>\<in>set l. set (pred_names \<phi>)) (\<Union>\<phi>\<in>set l. preds \<phi>) bs S (\<lambda>S'. \<forall>\<phi>\<in>set l'. S', E \<turnstile> \<phi>)"
    "case flt_regex L n D \<rho> r of (n', bs, r') \<Rightarrow> \<forall>S E. Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) r \<longrightarrow>
      typed n D \<rho> (\<Union>\<phi>\<in>Regex.atms r. set (pred_names \<phi>)) (Regex.fv_regex preds r) bs S
        (\<lambda>S'. Regex.pred_regex (\<lambda>\<phi>. S', E \<turnstile> \<phi>) r')"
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
    note c = cand_SomeD[OF x]
    have ih: "S, E \<turnstile> \<chi> \<Longrightarrow> typed n m \<rho> (set (pred_names \<phi>)) (preds \<phi>) b1 S (\<lambda>S'. S', E \<turnstile> \<chi>')" for S E
      using 1(2)[OF x refl refl, unfolded e prod.case] by (simp add: c(3))
    have nfv: "Formula.nfv \<chi>' = length vs"
      using nfv_eqI[of \<chi>' \<chi>] fvi_flt(2)[of \<chi> L n m \<rho>] c(6) by (simp add: e)
    show ?thesis
      unfolding flt.simps[of _ _ _ _ \<phi>] x option.case prod.case e Let_def typed_def
    proof (intro allI impI)
      fix S E
      assume \<phi>: "S, E \<turnstile> \<phi>" and env: "env_ok L n D \<rho> (set (pred_names \<phi>)) (preds \<phi>)"
      let ?E = "\<lambda>j. E (vs ! j)"
      have m: "m \<le> D"
        using c(2) by simp
      have envm: "env_ok L n m \<rho> (set (pred_names \<phi>)) (preds \<phi>)"
        by (rule env_ok_level[OF env]) (simp add: c(1))
      have "S, ?E \<turnstile> \<chi>"
        unfolding c(3) by (rule wty_map_vars[OF \<phi>]) (simp add: var_pos c(4))
      then obtain Ty where Ty: "\<And>W. link \<rho> m (preds \<phi>) S W \<Longrightarrow> defs L m b1 (tval Ty) W \<Longrightarrow>
          W m, ?E \<turnstile> \<chi>' \<and> tdefs Ty b1 W"
        using ih envm unfolding typed_def by blast
      let ?Ty = "Ty(n1 := tabulate ?E 0 (length vs))"
      have "bnds_ok L n n1 m b1"
        using flt_names(2)[of L n m \<rho> \<chi>, unfolded e prod.case] envm by (simp add: flt_ok_def c(3))
      then have cg: "\<forall>(l, k, \<chi>)\<in>set b1. ?Ty k = Ty k"
        by (auto simp: bnds_ok_def)
      show "\<exists>Ty. \<forall>W. link \<rho> D (preds \<phi>) S W \<longrightarrow> defs L D (b1 @ [(m, n1, \<chi>')]) (tval Ty) W \<longrightarrow>
        W D, E \<turnstile> Formula.Pred (float_name L n1) (map Formula.Var vs) \<and> tdefs Ty (b1 @ [(m, n1, \<chi>')]) W"
      proof (intro exI[of _ ?Ty] allI impI conjI)
        fix W :: "nat \<Rightarrow> sig"
        assume lnk: "link \<rho> D (preds \<phi>) S W" and dfs: "defs L D (b1 @ [(m, n1, \<chi>')]) (tval ?Ty) W"
        have "defs L m b1 (tval Ty) W"
          using defs_level[OF _ m, of L b1 "tval ?Ty" W] dfs by (simp only: defs_append defs_Ty_cong[OF cg])
        then have "W m, ?E \<turnstile> \<chi>'" "tdefs Ty b1 W"
          using Ty[OF link_level[OF lnk m]] by blast+
        then show "tdefs ?Ty (b1 @ [(m, n1, \<chi>')]) W"
          unfolding tdefs_append tdefs_cong[OF cg] by (auto simp: tdefs_def nfv)
        have "W D (float_name L n1, length vs) = Some (tabulate ?E 0 (length vs))"
          using dfs m by (simp add: defs_def nfv)
        then show "W D, E \<turnstile> Formula.Pred (float_name L n1) (map Formula.Var vs)"
          by (intro wty_formula.Pred) (auto simp: list_all2_conv_all_nth tabulate_alt intro!: wty_trm.Var)
      qed
    qed
  qed
next
  case (2 n D \<rho> e ts)
  show ?case
    unfolding flt_in.simps prod.case typed_def
  proof (intro allI impI exI)
    fix S E and W :: "nat \<Rightarrow> sig"
    assume "S, E \<turnstile> Formula.Pred e ts"
      "env_ok L n D \<rho> (set (pred_names (Formula.Pred e ts :: ty Formula.formula))) (preds (Formula.Pred e ts :: ty Formula.formula))"
      "link \<rho> D (preds (Formula.Pred e ts :: ty Formula.formula)) S W"
    then show "W D, E \<turnstile> Formula.Pred (fst (look \<rho> (e, length ts))) ts \<and> tdefs undefined [] W"
      by (auto simp: env_ok_def link_def tdefs_def elim!: wty_formula.cases[of _ _ "Formula.Pred e ts"] intro!: wty_formula.Pred)
  qed
next
  case (3 n D \<rho> p \<phi> \<psi>)
  show ?case
  proof (cases "level \<rho> \<phi> < D")
    case True
    let ?m = "level \<rho> \<phi>"
    obtain n1 b1 \<phi>' where e1: "flt_in L n ?m \<rho> \<phi> = (n1, b1, \<phi>')"
      by (cases "flt_in L n ?m \<rho> \<phi>")
    let ?\<rho> = "((p, Formula.nfv \<phi>), (float_name L n1, ?m)) # \<rho>"
    obtain n2 b2 \<psi>' where e2: "flt L (Suc n1) D ?\<rho> \<psi> = (n2, b2, \<psi>')"
      by (cases "flt L (Suc n1) D ?\<rho> \<psi>")
    note ih1 = 3(1)[OF refl True, unfolded e1 prod.case]
    note ih2 = 3(2)[OF refl True e1[symmetric] refl refl, unfolded e2 prod.case]
    have nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
      using nfv_eqI[of \<phi>' \<phi>] fvi_flt(2)[of \<phi> L n ?m \<rho>] by (simp add: e1)
    show ?thesis
      unfolding flt_in.simps Let_def if_P[OF True] e1 e2 prod.case typed_def
    proof (intro allI impI)
      fix S E
      assume "S, E \<turnstile> Formula.Let p \<phi> \<psi>"
        and env: "env_ok L n D \<rho> (set (pred_names (Formula.Let p \<phi> \<psi>))) (preds (Formula.Let p \<phi> \<psi>))"
      then obtain E' where \<phi>: "S, E' \<turnstile> \<phi>"
        and \<psi>: "S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E \<turnstile> \<psi>"
        by (auto elim: wty_formula.cases)
      let ?x = "tabulate E' 0 (Formula.nfv \<phi>)"
      have m: "?m \<le> D"
        using True by simp
      have env1: "env_ok L n ?m \<rho> (set (pred_names \<phi>)) (preds \<phi>)"
        by (rule env_ok_level[OF env_ok_mono[OF env]]) auto
      then have b1: "bnds_ok L n n1 ?m b1"
        using flt_names(2)[of L n ?m \<rho> \<phi>] by (simp add: e1 flt_ok_def)
      have env2: "env_ok L (Suc n1) D ?\<rho> (set (pred_names \<psi>)) (preds \<psi>)"
        by (intro env_ok_let[OF env_ok_mono[OF env order_refl]]) (use env m bnds_ok_le[OF b1] in \<open>auto simp: env_ok_def\<close>)
      then have b2: "bnds_ok L (Suc n1) n2 D b2"
        using flt_names(1)[of L "Suc n1" D ?\<rho> \<psi>] by (simp add: e2 flt_ok_def)
      obtain Ty1 where Ty1: "\<And>W. link \<rho> ?m (preds \<phi>) S W \<Longrightarrow> defs L ?m b1 (tval Ty1) W \<Longrightarrow>
          W ?m, E' \<turnstile> \<phi>' \<and> tdefs Ty1 b1 W"
        using ih1 \<phi> env1 unfolding typed_def by blast
      obtain Ty2 where Ty2: "\<And>W. link ?\<rho> D (preds \<psi>) (S((p, Formula.nfv \<phi>) \<mapsto> ?x)) W \<Longrightarrow> defs L D b2 (tval Ty2) W \<Longrightarrow>
          W D, E \<turnstile> \<psi>' \<and> tdefs Ty2 b2 W"
        using ih2 \<psi> env2 unfolding typed_def by blast
      let ?Ty = "\<lambda>k. if k < n1 then Ty1 k else if k = n1 then ?x else Ty2 k"
      have c1: "\<forall>(l, k, \<chi>)\<in>set b1. ?Ty k = Ty1 k" and c2: "\<forall>(l, k, \<chi>)\<in>set b2. ?Ty k = Ty2 k"
        using b1 b2 by (auto simp: bnds_ok_def)
      show "\<exists>Ty. \<forall>W. link \<rho> D (preds (Formula.Let p \<phi> \<psi>)) S W \<longrightarrow>
        defs L D (b1 @ (?m, n1, \<phi>') # b2) (tval Ty) W \<longrightarrow> W D, E \<turnstile> \<psi>' \<and> tdefs Ty (b1 @ (?m, n1, \<phi>') # b2) W"
      proof (intro exI[of _ ?Ty] allI impI)
        fix W :: "nat \<Rightarrow> sig"
        assume lnk: "link \<rho> D (preds (Formula.Let p \<phi> \<psi>)) S W"
          and "defs L D (b1 @ (?m, n1, \<phi>') # b2) (tval ?Ty) W"
        then have dfs: "defs L D b1 (tval ?Ty) W" "defs L D [(?m, n1, \<phi>')] (tval ?Ty) W" "defs L D b2 (tval ?Ty) W"
          using defs_Cons[of L D "(?m, n1, \<phi>')" b2 "tval ?Ty" W] by simp_all
        have "link \<rho> ?m (preds \<phi>) S W"
          by (rule link_level[OF link_mono[OF lnk] m]) simp
        then have t1: "W ?m, E' \<turnstile> \<phi>'" "tdefs ?Ty b1 W"
          using Ty1 defs_level[OF dfs(1) m] by (simp_all only: defs_Ty_cong[OF c1] tdefs_cong[OF c1])
        have "link ?\<rho> D (preds \<psi>) (S((p, Formula.nfv \<phi>) \<mapsto> ?x)) W"
          by (rule link_let[OF link_mono[OF lnk]]) (use dfs(2) in \<open>auto simp: defs_def nfv\<close>)
        then have t2: "W D, E \<turnstile> \<psi>'" "tdefs ?Ty b2 W"
          using Ty2 dfs(3) by (simp_all only: defs_Ty_cong[OF c2] tdefs_cong[OF c2])
        have "tdefs ?Ty [(?m, n1, \<phi>')] W"
          using t1(1) by (auto simp: tdefs_def nfv)
        with t1 t2 show "W D, E \<turnstile> \<psi>' \<and> tdefs ?Ty (b1 @ (?m, n1, \<phi>') # b2) W"
          by (simp only: tdefs_append tdefs_Cons[of _ _ b2])
      qed
    qed
  next
    case False
    let ?\<rho> = "((p, Formula.nfv \<phi>), (p, D)) # \<rho>"
    obtain n1 b1 \<phi>' where e1: "flt L n D \<rho> \<phi> = (n1, b1, \<phi>')"
      by (cases "flt L n D \<rho> \<phi>")
    obtain n2 b2 \<psi>' where e2: "flt L n1 D ?\<rho> \<psi> = (n2, b2, \<psi>')"
      by (cases "flt L n1 D ?\<rho> \<psi>")
    note ih1 = 3(3)[OF refl False, unfolded e1 prod.case]
    note ih2 = 3(4)[OF refl False e1[symmetric] refl refl, unfolded e2 prod.case]
    have nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
      using nfv_eqI[of \<phi>' \<phi>] fvi_flt(1)[of \<phi> L n D \<rho>] by (simp add: e1)
    have ok1: "flt_ok L n D \<rho> (set (pred_names \<phi>)) (preds \<phi>) n1 b1 (preds \<phi>')"
      using flt_names(1)[of L n D \<rho> \<phi>] by (simp add: e1)
    have ok2: "flt_ok L n1 D ?\<rho> (insert p (set (pred_names \<psi>))) (preds \<psi>) n2 b2 (preds \<psi>')"
      using flt_names(1)[of L n1 D ?\<rho> \<psi>] by (auto simp: e2 intro: flt_ok_mono)
    show ?thesis
      unfolding flt_in.simps Let_def if_not_P[OF False] e1 e2 prod.case
    proof (intro allI impI)
      fix S E
      assume "S, E \<turnstile> Formula.Let p \<phi> \<psi>"
      then obtain E' where \<phi>: "S, E' \<turnstile> \<phi>"
        and \<psi>: "S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E \<turnstile> \<psi>"
        by (auto elim: wty_formula.cases)
      note t1 = ih1[rule_format, OF \<phi>]
      have t2: "typed n1 D \<rho> (insert p (set (pred_names \<psi>))) (preds \<psi> - {(p, Formula.nfv \<phi>)}) b2 S
        (\<lambda>S'. S'((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E \<turnstile> \<psi>')"
        by (rule typed_bind[OF typed_mono[OF ih2[rule_format, OF \<psi>] subset_insertI order_refl] ok2 insertI1])
      show "typed n D \<rho> (set (pred_names (Formula.Let p \<phi> \<psi>))) (preds (Formula.Let p \<phi> \<psi>)) (b1 @ b2) S
        (\<lambda>S'. S', E \<turnstile> Formula.Let p \<phi>' \<psi>')"
        by (rule typed_mono[OF typed_binary[OF t1 t2 ok1 flt_ok_bind[OF ok2 insertI1], where Q="\<lambda>S'. S', E \<turnstile> Formula.Let p \<phi>' \<psi>'"]])
          (auto simp: nfv intro: wty_formula.Let[where E'=E'])
    qed
  qed
next
  case (4 n D \<rho> p \<phi> \<psi>)
  let ?\<rho> = "((p, Formula.nfv \<phi>), (p, Suc D)) # \<rho>"
  obtain n1 b1 \<phi>' where e1: "flt L n D \<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D \<rho> \<phi>")
  obtain n2 b2 \<psi>' where e2: "flt L n1 (Suc D) ?\<rho> \<psi> = (n2, b2, \<psi>')"
    by (cases "flt L n1 (Suc D) ?\<rho> \<psi>")
  note ih1 = 4(1)[unfolded e1 prod.case]
  note ih2 = 4(2)[OF e1[symmetric] refl refl, unfolded e2 prod.case]
  have nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
    using nfv_eqI[of \<phi>' \<phi>] fvi_flt(1)[of \<phi> L n D \<rho>] by (simp add: e1)
  let ?up = "filter (\<lambda>(l, _). l < D) b2" and ?here = "filter (\<lambda>(l, _). \<not> l < D) b2"
  show ?case
    unfolding flt_in.simps Let_def e1 e2 prod.case typed_def
  proof (intro allI impI)
    fix S E
    assume "S, E \<turnstile> Formula.Frz p \<phi> \<psi>"
      and env: "env_ok L n D \<rho> (set (pred_names (Formula.Frz p \<phi> \<psi>))) (preds (Formula.Frz p \<phi> \<psi>))"
    then obtain E' where \<phi>: "S, E' \<turnstile> \<phi>"
      and \<psi>: "S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E \<turnstile> \<psi>"
      by (auto elim: wty_formula.cases)
    let ?x = "tabulate E' 0 (Formula.nfv \<phi>)"
    have p: "name_len p \<le> L"
      using env by (simp add: env_ok_def)
    have env1: "env_ok L n D \<rho> (set (pred_names \<phi>)) (preds \<phi>)"
      by (rule env_ok_mono[OF env]) auto
    then have b1: "bnds_ok L n n1 D b1" "\<forall>pn\<in>preds \<phi>'. old L n1 (fst pn)"
      using flt_names(1)[of L n D \<rho> \<phi>] by (auto simp: e1 flt_ok_def)
    have env': "env_ok L n1 D \<rho> (set (pred_names \<psi>)) (preds \<psi> - {(p, Formula.nfv \<phi>)})"
      by (rule env_ok_mono[OF env bnds_ok_le[OF b1(1)]]) auto
    have env2: "env_ok L n1 (Suc D) ?\<rho> (set (pred_names \<psi>)) (preds \<psi>)"
      by (rule env_ok_bind[OF env' p]) simp
    then have b2: "bnds_ok L n1 n2 (Suc D) b2"
      using flt_names(1)[of L n1 "Suc D" ?\<rho> \<psi>] by (simp add: e2 flt_ok_def)
    obtain Ty1 where Ty1: "\<And>W. link \<rho> D (preds \<phi>) S W \<Longrightarrow> defs L D b1 (tval Ty1) W \<Longrightarrow>
        W D, E' \<turnstile> \<phi>' \<and> tdefs Ty1 b1 W"
      using ih1 \<phi> env1 unfolding typed_def by blast
    obtain Ty2 where Ty2: "\<And>W. link ?\<rho> (Suc D) (preds \<psi>) (S((p, Formula.nfv \<phi>) \<mapsto> ?x)) W \<Longrightarrow>
        defs L (Suc D) b2 (tval Ty2) W \<Longrightarrow> W (Suc D), E \<turnstile> \<psi>' \<and> tdefs Ty2 b2 W"
      using ih2 \<psi> env2 unfolding typed_def by blast
    let ?Ty = "\<lambda>k. if k < n1 then Ty1 k else Ty2 k"
    have c1: "\<forall>(l, k, \<chi>)\<in>set b1. ?Ty k = Ty1 k" and c2: "\<forall>(l, k, \<chi>)\<in>set ?up. ?Ty k = Ty2 k"
      using b1 b2 by (auto simp: bnds_ok_def)
    show "\<exists>Ty. \<forall>W. link \<rho> D (preds (Formula.Frz p \<phi> \<psi>)) S W \<longrightarrow> defs L D (b1 @ ?up) (tval Ty) W \<longrightarrow>
      W D, E \<turnstile> lets L ?here (Formula.Frz p \<phi>' \<psi>') \<and> tdefs Ty (b1 @ ?up) W"
    proof (intro exI[of _ ?Ty] allI impI)
      fix W :: "nat \<Rightarrow> sig"
      assume lnk: "link \<rho> D (preds (Formula.Frz p \<phi> \<psi>)) S W" and dfs: "defs L D (b1 @ ?up) (tval ?Ty) W"
      let ?Wl = "ext L (tval Ty2) ?here (W D)"
      let ?W = "W(D := ?Wl, Suc D := ?Wl((p, Formula.nfv \<phi>) \<mapsto> ?x))"
      have "link \<rho> D (preds \<phi>) S W"
        by (rule link_mono[OF lnk]) simp
      then have t1: "W D, E' \<turnstile> \<phi>'" "tdefs ?Ty b1 W"
        using Ty1 dfs by (simp_all only: defs_append defs_Ty_cong[OF c1] tdefs_cong[OF c1])
      have \<phi>': "?Wl, E' \<turnstile> \<phi>'"
        by (rule wty_preds_cong[OF t1(1)]) (use b1(2) in \<open>simp add: ext_old[OF bnds_ok_filter[OF b2]]\<close>)
      have lnk': "link \<rho> D (preds \<psi> - {(p, Formula.nfv \<phi>)}) S W"
        by (rule link_mono[OF lnk]) simp
      have dfs': "defs L D ?up (tval Ty2) W"
        using dfs by (simp only: defs_append defs_Ty_cong[OF c2])
      have "link ?\<rho> (Suc D) (preds \<psi>) (S((p, Formula.nfv \<phi>) \<mapsto> ?x)) ?W" "defs L (Suc D) b2 (tval Ty2) ?W"
        by (rule frz_env[OF _ b2 env' p lnk' dfs'], simp)+
      then have t2: "?Wl((p, Formula.nfv \<phi>) \<mapsto> ?x), E \<turnstile> \<psi>'" "tdefs Ty2 b2 ?W"
        using Ty2 by fastforce+
      have "tdefs Ty2 ?up W"
        using t2(2) by (fastforce simp: tdefs_def)
      then have up: "tdefs ?Ty ?up W"
        by (simp only: tdefs_cong[OF c2])
      have "l = D" if "(l, k, \<chi>) \<in> set ?here" for l k \<chi>
        using that b2 by (auto simp: bnds_ok_def)
      then have here: "\<forall>(l, k, \<chi>)\<in>set ?here. \<exists>E. ?Wl, E \<turnstile> \<chi> \<and> Ty2 k = tabulate E 0 (Formula.nfv \<chi>)"
        using t2(2) by (fastforce simp: tdefs_def)
      have "?Wl, E \<turnstile> Formula.Frz p \<phi>' \<psi>'"
        by (rule wty_formula.Frz[OF \<phi>']) (use t2(1) in \<open>simp add: nfv\<close>)
      then have "W D, E \<turnstile> lets L ?here (Formula.Frz p \<phi>' \<psi>')"
        by (rule wty_lets[OF bnds_ok_filter[OF b2] here])
      with t1 up show "W D, E \<turnstile> lets L ?here (Formula.Frz p \<phi>' \<psi>') \<and> tdefs ?Ty (b1 @ ?up) W"
        by simp
    qed
  qed
next
  case (5 n D \<rho> p \<phi> \<psi>)
  let ?\<rho> = "((p, Formula.nfv \<phi>), (p, D)) # \<rho>"
  let ?N = "insert p (set (pred_names \<phi>) \<union> set (pred_names \<psi>))"
  obtain n1 b1 \<phi>' where e1: "flt L n D ?\<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D ?\<rho> \<phi>")
  obtain n2 b2 \<psi>' where e2: "flt L n1 D ?\<rho> \<psi> = (n2, b2, \<psi>')"
    by (cases "flt L n1 D ?\<rho> \<psi>")
  note ih1 = 5(1)[OF refl, unfolded e1 prod.case]
  note ih2 = 5(2)[OF refl e1[symmetric] refl refl, unfolded e2 prod.case]
  have nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
    using nfv_eqI[of \<phi>' \<phi>] fvi_flt(1)[of \<phi> L n D ?\<rho>] by (simp add: e1)
  have ok1: "flt_ok L n D ?\<rho> (set (pred_names \<phi>)) (preds \<phi>) n1 b1 (preds \<phi>')"
    using flt_names(1)[of L n D ?\<rho> \<phi>] by (simp add: e1)
  have ok2: "flt_ok L n1 D ?\<rho> (set (pred_names \<psi>)) (preds \<psi>) n2 b2 (preds \<psi>')"
    using flt_names(1)[of L n1 D ?\<rho> \<psi>] by (simp add: e2)
  have ok: "flt_ok L n D ?\<rho> ?N (preds \<phi> \<union> preds \<psi>) n2 (b1 @ b2) (preds \<phi>' \<union> preds \<psi>')"
    by (rule flt_ok_mono[OF flt_ok_binary[OF ok1 ok2]]) auto
  show ?case
    unfolding flt_in.simps Let_def e1 e2 prod.case
  proof (intro allI impI)
    fix S E
    assume "S, E \<turnstile> Formula.LetPast p \<phi> \<psi>"
    then obtain E' where \<phi>: "S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E' \<turnstile> \<phi>"
      and \<psi>: "S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E \<turnstile> \<psi>"
      by (auto elim: wty_formula.cases)
    have "typed n D ?\<rho> ?N (preds \<phi> \<union> preds \<psi>) (b1 @ b2) (S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)))
      (\<lambda>S'. (S', E' \<turnstile> \<phi>') \<and> (S', E \<turnstile> \<psi>'))"
      by (rule typed_mono[OF typed_binary[OF ih1[rule_format, OF \<phi>] ih2[rule_format, OF \<psi>] ok1 ok2,
            where Q="\<lambda>S'. (S', E' \<turnstile> \<phi>') \<and> (S', E \<turnstile> \<psi>')"]]) auto
    from typed_bind[OF this ok insertI1]
    show "typed n D \<rho> (set (pred_names (Formula.LetPast p \<phi> \<psi>))) (preds (Formula.LetPast p \<phi> \<psi>)) (b1 @ b2) S
      (\<lambda>S'. S', E \<turnstile> Formula.LetPast p \<phi>' \<psi>')"
      by (rule typed_mono) (auto simp: nfv intro: wty_formula.LetPast[where E'=E'])
  qed
next
  case (6 n D \<rho> p \<phi> \<psi>)
  let ?\<rho> = "((p, Formula.nfv \<phi>), (p, D)) # \<rho>"
  let ?N = "insert p (set (pred_names \<phi>) \<union> set (pred_names \<psi>))"
  obtain n1 b1 \<phi>' where e1: "flt L n D ?\<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D ?\<rho> \<phi>")
  obtain n2 b2 \<psi>' where e2: "flt L n1 D ?\<rho> \<psi> = (n2, b2, \<psi>')"
    by (cases "flt L n1 D ?\<rho> \<psi>")
  note ih1 = 6(1)[OF refl, unfolded e1 prod.case]
  note ih2 = 6(2)[OF refl e1[symmetric] refl refl, unfolded e2 prod.case]
  have nfv: "Formula.nfv \<phi>' = Formula.nfv \<phi>"
    using nfv_eqI[of \<phi>' \<phi>] fvi_flt(1)[of \<phi> L n D ?\<rho>] by (simp add: e1)
  have ok1: "flt_ok L n D ?\<rho> (set (pred_names \<phi>)) (preds \<phi>) n1 b1 (preds \<phi>')"
    using flt_names(1)[of L n D ?\<rho> \<phi>] by (simp add: e1)
  have ok2: "flt_ok L n1 D ?\<rho> (set (pred_names \<psi>)) (preds \<psi>) n2 b2 (preds \<psi>')"
    using flt_names(1)[of L n1 D ?\<rho> \<psi>] by (simp add: e2)
  have ok: "flt_ok L n D ?\<rho> ?N (preds \<phi> \<union> preds \<psi>) n2 (b1 @ b2) (preds \<phi>' \<union> preds \<psi>')"
    by (rule flt_ok_mono[OF flt_ok_binary[OF ok1 ok2]]) auto
  show ?case
    unfolding flt_in.simps Let_def e1 e2 prod.case
  proof (intro allI impI)
    fix S E
    assume "S, E \<turnstile> Formula.LetRec p \<phi> \<psi>"
    then obtain E' where \<phi>: "S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E' \<turnstile> \<phi>"
      and \<psi>: "S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E \<turnstile> \<psi>"
      by (auto elim: wty_formula.cases)
    have "typed n D ?\<rho> ?N (preds \<phi> \<union> preds \<psi>) (b1 @ b2) (S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)))
      (\<lambda>S'. (S', E' \<turnstile> \<phi>') \<and> (S', E \<turnstile> \<psi>'))"
      by (rule typed_mono[OF typed_binary[OF ih1[rule_format, OF \<phi>] ih2[rule_format, OF \<psi>] ok1 ok2,
            where Q="\<lambda>S'. (S', E' \<turnstile> \<phi>') \<and> (S', E \<turnstile> \<psi>')"]]) auto
    from typed_bind[OF this ok insertI1]
    show "typed n D \<rho> (set (pred_names (Formula.LetRec p \<phi> \<psi>))) (preds (Formula.LetRec p \<phi> \<psi>)) (b1 @ b2) S
      (\<lambda>S'. S', E \<turnstile> Formula.LetRec p \<phi>' \<psi>')"
      by (rule typed_mono) (auto simp: nfv intro: wty_formula.LetRec[where E'=E'])
  qed
next
  case (7 n D \<rho> \<phi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps
    by (rule typed_unary[OF 7]) (erule wty_formula.cases, simp_all, blast intro: wty_formula.Neg)
next
  case (11 n D \<rho> t \<phi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps
    by (rule typed_unary[OF 11]) (erule wty_formula.cases, simp_all, blast intro: wty_formula.Exists)
next
  case (12 n D \<rho> y \<omega> tys f \<phi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps
    by (rule typed_unary[OF 12]) (erule wty_formula.cases, simp_all, blast intro: wty_formula.Agg)
next
  case (13 n D \<rho> I \<phi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps
    by (rule typed_unary[OF 13]) (erule wty_formula.cases, simp_all, blast intro: wty_formula.Prev)
next
  case (14 n D \<rho> I \<phi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps
    by (rule typed_unary[OF 14]) (erule wty_formula.cases, simp_all, blast intro: wty_formula.Next)
next
  case (8 n D \<rho> \<phi> \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append
    by (rule typed_pair[OF 8]) (assumption+, erule (1) wty_formula.Or, erule wty_formula.cases, simp_all)
next
  case (9 n D \<rho> \<phi> \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append
    by (rule typed_pair[OF 9]) (assumption+, erule (1) wty_formula.And, erule wty_formula.cases, simp_all)
next
  case (15 n D \<rho> \<phi> I \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append
    by (rule typed_pair[OF 15]) (assumption+, erule (1) wty_formula.Since, erule wty_formula.cases, simp_all)
next
  case (16 n D \<rho> \<phi> I \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append
    by (rule typed_pair[OF 16]) (assumption+, erule (1) wty_formula.Until, erule wty_formula.cases, simp_all)
next
  case (17 n D \<rho> \<phi> I \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append
    by (rule typed_pair[OF 17]) (assumption+, erule (1) wty_formula.Trigger, erule wty_formula.cases, simp_all)
next
  case (18 n D \<rho> \<phi> I \<psi>)
  show ?case
    unfolding flt_in.simps pred_names.simps preds.simps set_append
    by (rule typed_pair[OF 18]) (assumption+, erule (1) wty_formula.Release, erule wty_formula.cases, simp_all)
next
  case (10 n D \<rho> l)
  obtain n1 b1 l' where e: "flt_list L n D \<rho> l = (n1, b1, l')"
    by (cases "flt_list L n D \<rho> l")
  show ?case
    unfolding flt_in.simps e Let_def prod.case
  proof (intro allI impI)
    fix S E
    assume "S, E \<turnstile> Formula.Ands l"
    then have "\<forall>\<phi>\<in>set l. S, E \<turnstile> \<phi>"
      by (cases rule: wty_formula.cases) simp_all
    from 10[unfolded e prod.case, THEN spec, THEN spec, THEN mp, OF this]
    show "typed n D \<rho> (set (pred_names (Formula.Ands l))) (preds (Formula.Ands l)) b1 S (\<lambda>S'. S', E \<turnstile> Formula.Ands l')"
      by (rule typed_mono) (simp_all add: wty_formula.Ands)
  qed
next
  case (19 n D \<rho> I r)
  obtain n1 b1 r' where e: "flt_regex L n D \<rho> r = (n1, b1, r')"
    by (cases "flt_regex L n D \<rho> r")
  show ?case
    unfolding flt_in.simps e Let_def prod.case
  proof (intro allI impI)
    fix S E
    assume "S, E \<turnstile> Formula.MatchF I r"
    then have "Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) r"
      by (cases rule: wty_formula.cases) simp_all
    from 19[unfolded e prod.case, THEN spec, THEN spec, THEN mp, OF this]
    show "typed n D \<rho> (set (pred_names (Formula.MatchF I r))) (preds (Formula.MatchF I r)) b1 S (\<lambda>S'. S', E \<turnstile> Formula.MatchF I r')"
      by (rule typed_mono) (simp_all add: wty_formula.MatchF)
  qed
next
  case (20 n D \<rho> I r)
  obtain n1 b1 r' where e: "flt_regex L n D \<rho> r = (n1, b1, r')"
    by (cases "flt_regex L n D \<rho> r")
  show ?case
    unfolding flt_in.simps e Let_def prod.case
  proof (intro allI impI)
    fix S E
    assume "S, E \<turnstile> Formula.MatchP I r"
    then have "Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) r"
      by (cases rule: wty_formula.cases) simp_all
    from 20[unfolded e prod.case, THEN spec, THEN spec, THEN mp, OF this]
    show "typed n D \<rho> (set (pred_names (Formula.MatchP I r))) (preds (Formula.MatchP I r)) b1 S (\<lambda>S'. S', E \<turnstile> Formula.MatchP I r')"
      by (rule typed_mono) (simp_all add: wty_formula.MatchP)
  qed
next
  case (23 n D \<rho> \<phi> l)
  obtain n1 b1 \<phi>' where e1: "flt L n D \<rho> \<phi> = (n1, b1, \<phi>')"
    by (cases "flt L n D \<rho> \<phi>")
  obtain n2 b2 l' where e2: "flt_list L n1 D \<rho> l = (n2, b2, l')"
    by (cases "flt_list L n1 D \<rho> l")
  show ?case
    unfolding flt_list.simps flt_regex.simps e1 e2 Let_def prod.case
  proof (intro allI impI)
    fix S E
    assume "\<forall>\<phi>\<in>set (\<phi> # l). S, E \<turnstile> \<phi>"
    then have a: "S, E \<turnstile> \<phi>" and b: "\<forall>\<phi>\<in>set l. S, E \<turnstile> \<phi>"
      by simp_all
    note t = typed_binary[OF 23(1)[unfolded e1 prod.case, THEN spec, THEN spec, THEN mp, OF a] 23(2)[OF e1[symmetric] refl refl, unfolded e2 prod.case, THEN spec, THEN spec, THEN mp, OF b]
        flt_names(1)[of L n D \<rho> \<phi>, unfolded e1 prod.case] flt_names(3)[of L n1 D \<rho> l, unfolded e2 prod.case],
        where Q="\<lambda>S'. \<forall>\<phi>\<in>set (\<phi>' # l'). S', E \<turnstile> \<phi>"]
    show "typed n D \<rho> (\<Union>\<phi>\<in>set (\<phi> # l). set (pred_names \<phi>)) (\<Union>\<phi>\<in>set (\<phi> # l). preds \<phi>) (b1 @ b2) S (\<lambda>S'. \<forall>\<phi>\<in>set (\<phi>' # l'). S', E \<turnstile> \<phi>)"
      by (rule typed_mono[OF t]) simp_all
  qed
next
  case (26 n D \<rho> r s)
  obtain n1 b1 r' where e1: "flt_regex L n D \<rho> r = (n1, b1, r')"
    by (cases "flt_regex L n D \<rho> r")
  obtain n2 b2 s' where e2: "flt_regex L n1 D \<rho> s = (n2, b2, s')"
    by (cases "flt_regex L n1 D \<rho> s")
  show ?case
    unfolding flt_list.simps flt_regex.simps e1 e2 Let_def prod.case
  proof (intro allI impI)
    fix S E
    assume "Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) (Regex.Plus r s)"
    then have a: "Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) r" and b: "Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) s"
      by simp_all
    note t = typed_binary[OF 26(1)[unfolded e1 prod.case, THEN spec, THEN spec, THEN mp, OF a] 26(2)[OF e1[symmetric] refl refl, unfolded e2 prod.case, THEN spec, THEN spec, THEN mp, OF b]
        flt_names(4)[of L n D \<rho> r, unfolded e1 prod.case] flt_names(4)[of L n1 D \<rho> s, unfolded e2 prod.case],
        where Q="\<lambda>S'. Regex.pred_regex (\<lambda>\<phi>. S', E \<turnstile> \<phi>) (Regex.Plus r' s')"]
    show "typed n D \<rho> (\<Union>\<phi>\<in>Regex.atms (Regex.Plus r s). set (pred_names \<phi>)) (Regex.fv_regex preds (Regex.Plus r s)) (b1 @ b2) S (\<lambda>S'. Regex.pred_regex (\<lambda>\<phi>. S', E \<turnstile> \<phi>) (Regex.Plus r' s'))"
      by (rule typed_mono[OF t]) simp_all
  qed
next
  case (27 n D \<rho> r s)
  obtain n1 b1 r' where e1: "flt_regex L n D \<rho> r = (n1, b1, r')"
    by (cases "flt_regex L n D \<rho> r")
  obtain n2 b2 s' where e2: "flt_regex L n1 D \<rho> s = (n2, b2, s')"
    by (cases "flt_regex L n1 D \<rho> s")
  show ?case
    unfolding flt_list.simps flt_regex.simps e1 e2 Let_def prod.case
  proof (intro allI impI)
    fix S E
    assume "Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) (Regex.Times r s)"
    then have a: "Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) r" and b: "Regex.pred_regex (\<lambda>\<phi>. S, E \<turnstile> \<phi>) s"
      by simp_all
    note t = typed_binary[OF 27(1)[unfolded e1 prod.case, THEN spec, THEN spec, THEN mp, OF a] 27(2)[OF e1[symmetric] refl refl, unfolded e2 prod.case, THEN spec, THEN spec, THEN mp, OF b]
        flt_names(4)[of L n D \<rho> r, unfolded e1 prod.case] flt_names(4)[of L n1 D \<rho> s, unfolded e2 prod.case],
        where Q="\<lambda>S'. Regex.pred_regex (\<lambda>\<phi>. S', E \<turnstile> \<phi>) (Regex.Times r' s')"]
    show "typed n D \<rho> (\<Union>\<phi>\<in>Regex.atms (Regex.Times r s). set (pred_names \<phi>)) (Regex.fv_regex preds (Regex.Times r s)) (b1 @ b2) S (\<lambda>S'. Regex.pred_regex (\<lambda>\<phi>. S', E \<turnstile> \<phi>) (Regex.Times r' s'))"
      by (rule typed_mono[OF t]) simp_all
  qed
qed (auto simp: Let_def typed_def tdefs_def split: prod.splits
    intro: wty_formula.Eq wty_formula.Less wty_formula.LessEq wty_formula.TP wty_formula.TS)

end

subsection \<open>The rewriting\<close>

lemma env_ok_start: "env_ok (Max (insert 0 (set (map name_len (pred_names \<phi>))))) 0 0 [] (set (pred_names \<phi>)) (preds \<phi>)"
  by (auto simp: env_ok_def dest: preds_pred_names)

lemma bnds_ok_0: "bnds_ok L n n' 0 bs \<Longrightarrow> bs = []"
  by (cases bs) (auto simp: bnds_ok_def)

lemma float_rw_obtain:
  obtains L n' where "flt L 0 0 [] \<phi> = (n', [], float_rw \<phi>)" "env_ok L 0 0 [] (set (pred_names \<phi>)) (preds \<phi>)"
proof -
  let ?L = "Max (insert 0 (set (map name_len (pred_names \<phi>))))"
  obtain n' bs \<phi>' where e: "flt ?L 0 0 [] \<phi> = (n', bs, \<phi>')"
    by (cases "flt ?L 0 0 [] \<phi>")
  then have "bs = []"
    using flt_names(1)[of ?L 0 0 "[]" \<phi>] env_ok_start[of \<phi>] by (auto simp: flt_ok_def dest: bnds_ok_0)
  with e show ?thesis
    using that[OF _ env_ok_start[of \<phi>]] by (simp add: float_rw_def)
qed

lemma link_start: "link [] 0 A V (\<lambda>_. V)"
  by (auto simp: link_def)

lemma fvi_float_rw: "Formula.fvi b (float_rw \<phi>) = Formula.fvi b \<phi>"
proof (rule float_rw_obtain[of \<phi>])
  fix L n'
  assume "flt L 0 0 [] \<phi> = (n', [], float_rw \<phi>)"
  then show ?thesis
    using fvi_flt(1)[of \<phi> L 0 0 "[]"] by simp
qed

lemma (in compositional) val_float_rw: "val V (float_rw \<phi>) = val V \<phi>"
proof (rule float_rw_obtain[of \<phi>])
  fix L n'
  assume "flt L 0 0 [] \<phi> = (n', [], float_rw \<phi>)" "env_ok L 0 0 [] (set (pred_names \<phi>)) (preds \<phi>)"
  then show ?thesis
    using val_flt(1)[of L 0 0 "[]" \<phi>] link_start[of "preds \<phi>" V] by (fastforce simp: same_def)
qed

lemma wty_float_rw: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> float_rw \<phi>"
proof (rule float_rw_obtain[of \<phi>])
  fix L n'
  assume "S, E \<turnstile> \<phi>" "flt L 0 0 [] \<phi> = (n', [], float_rw \<phi>)" "env_ok L 0 0 [] (set (pred_names \<phi>)) (preds \<phi>)"
  then show ?thesis
    using typed_flt(1)[of \<phi> L 0 0 "[]"] link_start[of "preds \<phi>" S] by (fastforce simp: typed_def)
qed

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
