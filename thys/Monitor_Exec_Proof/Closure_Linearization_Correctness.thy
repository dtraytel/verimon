(*<*)
theory Closure_Linearization_Correctness
  imports "Monitor_Exec.Closure_Linearization" "Monitor_Algorithm_Proof.Progress"
begin
(*>*)

section \<open>Correctness of the linear evaluation of a closure by squaring\<close>

subsection \<open>The closure by squaring is the linear closure\<close>

text \<open>Composition is associative, so the least relation closed under @{text C} and under
  composition with itself is the least one closed under @{text C} and under composition with
  @{text C} on the right.\<close>

lemma lfp_square_linear:
  fixes C :: "'a list \<Rightarrow> bool"
  shows "lfp (\<lambda>S. {w. length w = 2 \<and> (C w \<or> (\<exists>z. [w ! 0, z] \<in> S \<and> [z, w ! 1] \<in> S))}) =
         lfp (\<lambda>S. {w. length w = 2 \<and> (C [w ! 0, w ! 1] \<or> (\<exists>z. [w ! 0, z] \<in> S \<and> C [z, w ! 1]))})"
    (is "lfp ?G1 = lfp ?G2")
proof -
  have len2: "length w = 2 \<Longrightarrow> [w ! 0, w ! 1] = w" for w :: "'a list"
    by (cases w; cases "tl w") auto
  have m1: "mono ?G1" and m2: "mono ?G2"
    by (auto simp: mono_def)
  have base: "C u \<Longrightarrow> length u = 2 \<Longrightarrow> u \<in> lfp ?G1" for u
    by (subst lfp_unfold[OF m1]) auto
  have sub21: "lfp ?G2 \<subseteq> lfp ?G1"
  proof (rule lfp_lowerbound, rule subsetI)
    fix w
    assume "w \<in> ?G2 (lfp ?G1)"
    then have len: "length w = 2" and
      w: "C [w ! 0, w ! 1] \<or> (\<exists>z. [w ! 0, z] \<in> lfp ?G1 \<and> C [z, w ! 1])"
      by auto
    from w show "w \<in> lfp ?G1"
      using base[of "[_, w ! 1]"] base[of w] len2[OF len] len
      by (subst lfp_unfold[OF m1]) auto
  qed
  let ?T = "lfp ?G2"
  have T: "?T = ?G2 ?T"
    by (rule lfp_unfold[OF m2])
  let ?A = "{u. length u = 2 \<and> (\<forall>x. [x, u ! 0] \<in> ?T \<longrightarrow> [x, u ! 1] \<in> ?T)}"
  have "?T \<subseteq> ?A"
  proof (rule lfp_lowerbound, rule subsetI)
    fix u
    assume u: "u \<in> ?G2 ?A"
    have "[x, u ! 1] \<in> ?T" if x: "[x, u ! 0] \<in> ?T" for x
    proof -
      from u consider "C [u ! 0, u ! 1]" | z where "[u ! 0, z] \<in> ?A" "C [z, u ! 1]"
        by auto
      then show ?thesis
      proof cases
        case 1
        then show ?thesis using x by (subst T) auto
      next
        case 2
        then have "[x, z] \<in> ?T" using x by auto
        then show ?thesis using 2(2) by (subst T) auto
      qed
    qed
    with u show "u \<in> ?A" by auto
  qed
  then have trans: "[x, y] \<in> ?T \<Longrightarrow> [y, y'] \<in> ?T \<Longrightarrow> [x, y'] \<in> ?T" for x y y'
    by fastforce
  have sub12: "lfp ?G1 \<subseteq> lfp ?G2"
  proof (rule lfp_lowerbound, rule subsetI)
    fix w
    assume "w \<in> ?G1 ?T"
    then have len: "length w = 2" and w: "C w \<or> (\<exists>z. [w ! 0, z] \<in> ?T \<and> [z, w ! 1] \<in> ?T)"
      by auto
    from w show "w \<in> ?T"
    proof
      assume "C w"
      then show ?thesis using len len2[OF len] by (subst T) simp
    next
      assume "\<exists>z. [w ! 0, z] \<in> ?T \<and> [z, w ! 1] \<in> ?T"
      then have "[w ! 0, w ! 1] \<in> ?T"
        using trans by blast
      then show ?thesis using len2[OF len] by simp
    qed
  qed
  show ?thesis
    using sub12 sub21 by (rule antisym)
qed

subsection \<open>The matcher\<close>

lemma is_pvD: "is_pv p a b \<phi> \<Longrightarrow> \<phi> = Formula.Pred p [Formula.Var a, Formula.Var b]"
  by (auto simp: is_pv_def split: Formula.formula.splits)

lemma sq_stepD: "sq_step p Q = Some (t, mw) \<Longrightarrow> \<exists>\<alpha> \<beta>. sq_pair p \<alpha> \<beta> \<and>
  (if mw then Q = Formula.Exists t (Formula.Ands [\<alpha>, \<beta>]) else Q = Formula.Exists t (Formula.And \<alpha> \<beta>))"
  by (auto simp: sq_step_def split: Formula.formula.splits list.splits if_splits)

lemma sat_sq_step:
  assumes "sq_step p Q = Some tm" "V (p, 2) = Some X"
  shows "Formula.sat \<sigma> V w i Q \<longleftrightarrow> (\<exists>z. X [w ! 0, z] i \<and> X [z, w ! 1] i)"
proof -
  obtain t mw where tm: "tm = (t, mw)"
    by (cases tm)
  obtain \<alpha> \<beta> where ab: "sq_pair p \<alpha> \<beta>" and
    Q: "if mw then Q = Formula.Exists t (Formula.Ands [\<alpha>, \<beta>]) else Q = Formula.Exists t (Formula.And \<alpha> \<beta>)"
    using sq_stepD[OF assms(1)[unfolded tm]] by blast
  have "Formula.sat \<sigma> V w i Q \<longleftrightarrow> (\<exists>z. Formula.sat \<sigma> V (z # w) i \<alpha> \<and> Formula.sat \<sigma> V (z # w) i \<beta>)"
    using Q by (auto split: if_splits)
  also have "\<dots> \<longleftrightarrow> (\<exists>z. X [w ! 0, z] i \<and> X [z, w ! 1] i)"
    using ab assms(2) by (auto simp: sq_pair_def numeral_2_eq_2 dest!: is_pvD)
  finally show ?thesis .
qed

text \<open>At each time point both definitions are the closure of the base relation, which does not
  depend on the table of the current time point.\<close>

lemma letrec_sat_sq_lin:
  assumes "sq_step p Q = Some tm" and "sq_ok p c"
  shows "letrec_sat 2 (\<lambda>X u k. Formula.sat \<sigma> (V((p, 2) \<mapsto> X)) u k (sq_lin p tm c)) v i =
         letrec_sat 2 (\<lambda>X u k. Formula.sat \<sigma> (V((p, 2) \<mapsto> X)) u k (Formula.Or c Q)) v i"
proof (induction i arbitrary: v rule: less_induct)
  case (less i)
  let ?F1 = "\<lambda>X u k. Formula.sat \<sigma> (V((p, 2) \<mapsto> X)) u k (sq_lin p tm c)"
  let ?F2 = "\<lambda>X u k. Formula.sat \<sigma> (V((p, 2) \<mapsto> X)) u k (Formula.Or c Q)"
  have nfv: "Formula.nfv c = 2" and pn: "p \<noteq> sq_name" and lp: "safe_letpast (p, 2) c \<le> PastRec"
    using assms(2) by (auto simp: sq_ok_def)
  define H where "H S = (\<lambda>u k. if k < i then letrec_sat 2 ?F2 u k else u \<in> S)" for S
  have H1: "(\<lambda>u k. if k < i then letrec_sat 2 ?F1 u k else u \<in> S) = H S" for S
    by (intro ext) (simp only: H_def less cong: if_cong)
  define C where "C u = Formula.sat \<sigma> (V((p, 2) \<mapsto> H {})) u i c" for u
  have c: "Formula.sat \<sigma> (V((p, 2) \<mapsto> H S)) u i c = C u" for S u
    unfolding C_def by (rule V_subst_letpast[OF lp]) (simp add: H_def)
  have Hi: "H S u i = (u \<in> S)" for S u
    by (simp add: H_def)
  have F1: "?F1 (H S) w i = (C [w ! 0, w ! 1] \<or> (\<exists>z. [w ! 0, z] \<in> S \<and> C [z, w ! 1]))" for S w
    using pn by (auto simp: sq_lin_def Let_def nfv c Hi)
  have F2: "?F2 (H S) w i = (C w \<or> (\<exists>z. [w ! 0, z] \<in> S \<and> [z, w ! 1] \<in> S))" for S w
    using sat_sq_step[OF assms(1), of "V((p, 2) \<mapsto> H S)" "H S" \<sigma> w i] by (simp add: c Hi)
  show ?case
    by (subst (1 2) letrec_sat.simps) (simp only: H1 F1 F2 lfp_square_linear flip: H_def)
qed

subsection \<open>The rewritten body\<close>

lemma fv_sq_step: "sq_step p Q = Some tm \<Longrightarrow> Formula.fv Q = {0, 1}"
  by (cases tm) (auto simp: sq_pair_def split: if_splits dest!: sq_stepD is_pvD)

lemma fvi_sq_step: "sq_step p Q = Some tm \<Longrightarrow> x \<in> Formula.fvi b Q \<longleftrightarrow> x + b < 2"
  using Formula.fvi_iff_fv[of x b Q] by (auto simp: fv_sq_step)

lemma fvi_sq_ok: "sq_ok p c \<Longrightarrow> x \<in> Formula.fvi b c \<Longrightarrow> x + b < 2"
  using Formula.fvi_less_nfv[of c] Formula.fvi_iff_fv[of x b c] by (auto simp: sq_ok_def)

lemma fvi_sq_lin: "sq_ok p c \<Longrightarrow> x \<in> Formula.fvi b (sq_lin p tm c) \<longleftrightarrow> x + b < 2"
  by (auto simp: sq_lin_def Let_def)

lemma fvi_sq_body[simp]: "Formula.fvi b (sq_body p \<phi>) = Formula.fvi b \<phi>"
  by (auto simp: sq_body_def fvi_sq_lin fvi_sq_step dest: fvi_sq_ok
      split: Formula.formula.splits option.splits)

lemma nfv_sq_body[simp]: "Formula.nfv (sq_body p \<phi>) = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)

lemma nfv_sq_step: "sq_step p Q = Some tm \<Longrightarrow> Formula.nfv Q = 2"
  by (simp add: Formula.nfv_def fv_sq_step)

lemma letrec_sat_sq_body:
  "letrec_sat (Formula.nfv \<phi>) (\<lambda>X u k. Formula.sat \<sigma> (V((p, Formula.nfv \<phi>) \<mapsto> X)) u k (sq_body p \<phi>)) =
   letrec_sat (Formula.nfv \<phi>) (\<lambda>X u k. Formula.sat \<sigma> (V((p, Formula.nfv \<phi>) \<mapsto> X)) u k \<phi>)"
proof (cases \<phi>)
  case (Or \<alpha> \<beta>)
  show ?thesis
  proof (cases "sq_step p \<beta>")
    case None
    show ?thesis
    proof (cases "\<exists>tm. sq_step p \<alpha> = Some tm \<and> sq_ok p \<beta>")
      case True
      then obtain tm where tm: "sq_step p \<alpha> = Some tm" and ok: "sq_ok p \<beta>"
        by blast
      have n: "max (Formula.nfv \<alpha>) (Formula.nfv \<beta>) = 2"
        using nfv_sq_step[OF tm] ok by (simp add: sq_ok_def)
      show ?thesis
        using None tm ok letrec_sat_sq_lin[OF tm ok]
        by (simp add: Or n sq_body_def fun_eq_iff disj_commute del: fun_upd_apply)
    next
      case False
      then show ?thesis
        using None by (auto simp: Or sq_body_def split: option.splits)
    qed
  next
    case (Some tm)
    show ?thesis
    proof (cases "sq_ok p \<alpha>")
      case True
      have n: "max (Formula.nfv \<alpha>) (Formula.nfv \<beta>) = 2"
        using nfv_sq_step[OF Some] True by (simp add: sq_ok_def)
      show ?thesis
        using Some True letrec_sat_sq_lin[OF Some True]
        by (simp add: Or n sq_body_def fun_eq_iff del: fun_upd_apply)
    next
      case False
      then show ?thesis
        using Some by (simp add: Or sq_body_def)
    qed
  qed
qed (simp_all add: sq_body_def)

lemma progress_sq_step: "sq_step p Q = Some tm \<Longrightarrow>
  progress \<sigma> P Q j = (case P (p, 2) of None \<Rightarrow> j | Some k \<Rightarrow> k)"
  by (cases tm) (auto simp: sq_pair_def numeral_2_eq_2 split: if_splits dest!: sq_stepD is_pvD)

lemma progress_sq_lin: "sq_ok p c \<Longrightarrow> progress \<sigma> P (sq_lin p tm c) j =
  min (progress \<sigma> P c j) (case P (p, 2) of None \<Rightarrow> j | Some k \<Rightarrow> k)"
  by (auto simp: sq_lin_def sq_ok_def Let_def numeral_2_eq_2 min_def split: option.splits)

lemma progress_sq_body[simp]: "progress \<sigma> P (sq_body p \<phi>) j = progress \<sigma> P \<phi> j"
  by (auto simp: sq_body_def progress_sq_lin progress_sq_step min_def
      split: Formula.formula.splits option.splits)

lemma wty_Var: "E \<turnstile> Formula.Var x :: t \<longleftrightarrow> t = E x"
  by (auto elim: wty_trm.cases intro: wty_trm.Var)

lemma wty_pv: "S, E \<turnstile> Formula.Pred p [Formula.Var a, Formula.Var b] \<longleftrightarrow> S (p, 2) = Some [E a, E b]"
  by (auto simp: numeral_2_eq_2 list_all2_Cons1 wty_Var elim!: wty_formula.cases
      intro!: wty_formula.Pred)

lemma wty_sq_lin:
  assumes "sq_step p Q = Some tm" "sq_ok p c" "S, E \<turnstile> Formula.Or c Q"
  shows "S, E \<turnstile> sq_lin p tm c"
proof -
  obtain t mw where tm: "tm = (t, mw)"
    by (cases tm)
  obtain \<alpha> \<beta> where ab: "sq_pair p \<alpha> \<beta>" and
    Q: "if mw then Q = Formula.Exists t (Formula.Ands [\<alpha>, \<beta>]) else Q = Formula.Exists t (Formula.And \<alpha> \<beta>)"
    using sq_stepD[OF assms(1)[unfolded tm]] by blast
  have c: "S, E \<turnstile> c" and wQ: "S, E \<turnstile> Q"
    using assms(3) by (auto dest: wty_formula_OrD)
  let ?pa = "Formula.Pred p [Formula.Var 1, Formula.Var 0]"
  let ?pb = "Formula.Pred p [Formula.Var 0, Formula.Var 2]"
  have "S, case_nat t E \<turnstile> \<alpha>" "S, case_nat t E \<turnstile> \<beta>"
    using wQ Q by (auto split: if_splits dest!: wty_formula_ExistsD dest: wty_formula_AndD wty_formula_AndsD)
  moreover have "\<alpha> = ?pa \<and> \<beta> = ?pb \<or> \<alpha> = ?pb \<and> \<beta> = ?pa"
    using ab by (auto simp: sq_pair_def dest!: is_pvD)
  ultimately have "S, case_nat t E \<turnstile> ?pa" "S, case_nat t E \<turnstile> ?pb"
    by blast+
  then have p1: "S (p, 2) = Some [E 0, t]" and p2: "S (p, 2) = Some [t, E 1]"
    unfolding wty_pv by simp_all
  then have t: "t = E 0" "E 1 = E 0"
    by auto
  have nfv: "Formula.nfv c = 2" and pn: "p \<noteq> sq_name"
    using assms(2) by (auto simp: sq_ok_def)
  let ?S = "S((sq_name, 2) \<mapsto> [E 0, E 1])"
  let ?b = "Formula.Pred sq_name [Formula.Var 0, Formula.Var 2]"
  have a: "?S, case_nat t E \<turnstile> ?pa"
    unfolding wty_pv using p1 pn by simp
  have b: "?S, case_nat t E \<turnstile> ?b"
    unfolding wty_pv using t by simp
  have b0: "?S, E \<turnstile> Formula.Pred sq_name [Formula.Var 0, Formula.Var 1]"
    unfolding wty_pv by simp
  have ex: "?S, E \<turnstile> Formula.Exists t (if mw then Formula.Ands [?pa, ?b] else Formula.And ?pa ?b)"
  proof (cases mw)
    case True
    have "\<forall>\<phi> \<in> set [?pa, ?b]. ?S, case_nat t E \<turnstile> \<phi>"
      using a b by simp
    then show ?thesis
      using True by (simp only: if_True) (rule wty_formula.Exists[OF wty_formula.Ands])
  next
    case False
    then show ?thesis
      by (simp only: if_False) (rule wty_formula.Exists[OF wty_formula.And[OF a b]])
  qed
  have tab: "S((sq_name, Formula.nfv c) \<mapsto> tabulate E 0 (Formula.nfv c)) = ?S"
    by (simp add: nfv numeral_2_eq_2)
  show ?thesis
    unfolding sq_lin_def Let_def tm fst_conv snd_conv
    by (rule wty_formula.Let[OF c]) (simp only: tab wty_formula.Or[OF b0 ex])
qed

lemma wty_sq_body: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> sq_body p \<phi>"
proof (cases \<phi>)
  case (Or \<alpha> \<beta>)
  assume w: "S, E \<turnstile> \<phi>"
  then have w': "S, E \<turnstile> Formula.Or \<alpha> \<beta>" "S, E \<turnstile> Formula.Or \<beta> \<alpha>"
    by (auto simp: Or dest: wty_formula_OrD intro: wty_formula.Or)
  show ?thesis
    using w by (auto simp: sq_body_def Or intro: wty_sq_lin[OF _ _ w'(1)] wty_sq_lin[OF _ _ w'(2)]
        split: option.splits)
qed (simp_all add: sq_body_def)

subsection \<open>The rewrite\<close>

lemma fvi_sq_rw[simp]: "Formula.fvi b (sq_rw \<phi>) = Formula.fvi b \<phi>"
  by (induct \<phi> arbitrary: b rule: sq_rw.induct) auto

lemma nfv_sq_rw[simp]: "Formula.nfv (sq_rw \<phi>) = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)

lemma sat_sq_rw[simp]: "Formula.sat \<sigma> V v i (sq_rw \<phi>) = Formula.sat \<sigma> V v i \<phi>"
proof (induct \<phi> arbitrary: V v i rule: sq_rw.induct)
  case (1 p \<phi> \<psi>)
  have \<phi>: "Formula.sat \<sigma> V' v' i' (sq_rw \<phi>) = Formula.sat \<sigma> V' v' i' \<phi>" for V' v' i'
    by (rule 1(1))
  have \<psi>: "Formula.sat \<sigma> V' v' i' (sq_rw \<psi>) = Formula.sat \<sigma> V' v' i' \<psi>" for V' v' i'
    by (rule 1(2))
  have L: "letrec_sat (Formula.nfv \<phi>) (\<lambda>X u k. Formula.sat \<sigma> (V((p, Formula.nfv \<phi>) \<mapsto> X)) u k (sq_body p (sq_rw \<phi>))) =
    letrec_sat (Formula.nfv \<phi>) (\<lambda>X u k. Formula.sat \<sigma> (V((p, Formula.nfv \<phi>) \<mapsto> X)) u k \<phi>)"
    using letrec_sat_sq_body[of "sq_rw \<phi>" \<sigma> V p] by (simp only: nfv_sq_rw \<phi>)
  show ?case
    by (simp only: sq_rw.simps Formula.sat.simps Let_def nfv_sq_body nfv_sq_rw L \<psi>)
qed (auto split: nat.splits)

lemma progress_sq_rw[simp]: "progress \<sigma> P (sq_rw \<phi>) j = progress \<sigma> P \<phi> j"
  by (induct \<phi> arbitrary: P rule: sq_rw.induct) (auto simp: o_def letrec_progress_def cong: map_cong)

lemma wty_sq_rw: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> sq_rw \<phi>"
proof (induct \<phi> arbitrary: S E rule: sq_rw.induct)
  case (1 p \<phi> \<psi>)
  let ?S = "\<lambda>E'. S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>))"
  from 1(3) obtain E' where \<phi>: "?S E', E' \<turnstile> \<phi>" and \<psi>: "?S E', E \<turnstile> \<psi>"
    by (cases rule: wty_formula.cases) auto
  have "?S E', E' \<turnstile> sq_body p (sq_rw \<phi>)"
    by (rule wty_sq_body[OF 1(1)[OF \<phi>]])
  then show ?case
    using wty_formula.LetRec[of S p "sq_body p (sq_rw \<phi>)" E' E "sq_rw \<psi>"] 1(2)[OF \<psi>] by simp
next
  case (2 p \<phi> \<psi>)
  from 2(3) obtain E' where \<phi>: "S, E' \<turnstile> \<phi>" and \<psi>: "S((p, Formula.nfv \<phi>) \<mapsto> tabulate E' 0 (Formula.nfv \<phi>)), E \<turnstile> \<psi>"
    by (cases rule: wty_formula.cases) auto
  show ?case
    unfolding sq_rw.simps by (rule wty_formula.Let[OF 2(1)[OF \<phi>]]) (simp only: nfv_sq_rw 2(2)[OF \<psi>])
next
  case (6 l)
  show ?case
    using 6(1) wty_formula_AndsD[OF 6(2)] by (auto intro!: wty_formula.Ands)
qed (erule wty_formula.cases; auto intro: wty_formula.intros)+

lemma fvi_sq_opt[simp]: "Formula.fvi b (sq_opt \<phi>) = Formula.fvi b \<phi>"
  by (simp add: sq_opt_def Let_def)

lemma nfv_sq_opt[simp]: "Formula.nfv (sq_opt \<phi>) = Formula.nfv \<phi>"
  by (simp add: sq_opt_def Let_def)

lemma sat_sq_opt[simp]: "Formula.sat \<sigma> V v i (sq_opt \<phi>) = Formula.sat \<sigma> V v i \<phi>"
  by (simp add: sq_opt_def Let_def)

lemma progress_sq_opt[simp]: "progress \<sigma> P (sq_opt \<phi>) j = progress \<sigma> P \<phi> j"
  by (simp add: sq_opt_def Let_def)

lemma wty_sq_opt: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> sq_opt \<phi>"
  by (simp add: sq_opt_def Let_def wty_sq_rw)

lemma mmonitorable_sq_opt: "mmonitorable \<phi> \<Longrightarrow> mmonitorable (sq_opt \<phi>)"
  by (simp add: sq_opt_def Let_def)

text \<open>The rewrite fires on the closure by squaring in both forms, and its result is linear.\<close>

lemma sq_body_tc_square: "tc \<noteq> sq_name \<Longrightarrow> e \<noteq> tc \<Longrightarrow>
  sq_body tc (Formula.Or (Formula.Pred e [Formula.Var 0, Formula.Var 1])
    (Formula.Exists t (Formula.And (Formula.Pred tc [Formula.Var 1, Formula.Var 0])
      (Formula.Pred tc [Formula.Var 0, Formula.Var 2])))) =
  sq_lin tc (t, False) (Formula.Pred e [Formula.Var 0, Formula.Var 1])"
  by (simp add: sq_body_def sq_step_def sq_pair_def is_pv_def sq_ok_def Formula.nfv_def)

lemma sq_body_tc_square_mw: "tc \<noteq> sq_name \<Longrightarrow> e \<noteq> tc \<Longrightarrow>
  sq_body tc (Formula.Or (Formula.Pred e [Formula.Var 0, Formula.Var 1])
    (Formula.Exists t (Formula.Ands [Formula.Pred tc [Formula.Var 1, Formula.Var 0],
      Formula.Pred tc [Formula.Var 0, Formula.Var 2]]))) =
  sq_lin tc (t, True) (Formula.Pred e [Formula.Var 0, Formula.Var 1])"
  by (simp add: sq_body_def sq_step_def sq_pair_def is_pv_def sq_ok_def Formula.nfv_def)

lemma letrec_linear_sq_lin:
  assumes "sq_ok p c"
  shows "letrec_linear (p, 2) (sq_lin p tm c)"
proof -
  have nfv: "Formula.nfv c = 2" and pn: "p \<noteq> sq_name"
    and c0: "ldeg [(p, 2)] [] c = 0"
    using assms by (auto simp: sq_ok_def ldeg_eq_0_iff lconst_def)
  let ?a = "Formula.Pred p [Formula.Var 1, Formula.Var 0] :: 'a Formula.formula"
  let ?b = "Formula.Pred sq_name [Formula.Var 0, Formula.Var 2] :: 'a Formula.formula"
  let ?bxy = "Formula.Pred sq_name [Formula.Var 0, Formula.Var 1] :: 'a Formula.formula"
  have body: "ldeg [(p, 2)] [(sq_name, 2)] (Formula.Or ?bxy (Formula.Exists t (Formula.Ands [?a, ?b]))) \<le> 1"
    "ldeg [(p, 2)] [(sq_name, 2)] (Formula.Or ?bxy (Formula.Exists t (Formula.And ?a ?b))) \<le> 1" for t
    using pn by (simp_all add: lguard_def lconst_def lmul_def numeral_2_eq_2)
  show ?thesis
    unfolding letrec_linear_def sq_lin_def Let_def
    using body by (subst ldeg.simps) (simp add: lguard_le_1_iff c0 nfv Let_def pn[symmetric] del: ldeg.simps)
qed

(*<*)
end
(*>*)
