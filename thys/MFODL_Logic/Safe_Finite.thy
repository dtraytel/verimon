(*<*)
theory Safe_Finite
  imports
    Safety
begin
(*>*)

section \<open>Finiteness of safe formulas\<close>

text \<open>A safe, future-bounded formula has finitely many satisfying valuations at each time point
  if the trace's databases and the interpretations of the predicates are finite.\<close>

unbundle MFODL_notation

subsection \<open>Partial valuations\<close>

text \<open>The finiteness proof uses partial valuations, defined exactly at a set of variables,
  rather than the monitor's tuples.\<close>

definition pwf_tuple :: "nat \<Rightarrow> nat set \<Rightarrow> 'a option list \<Rightarrow> bool" where
  "pwf_tuple n V x \<longleftrightarrow> length x = n \<and> (\<forall>i<n. x!i = None \<longleftrightarrow> i \<notin> V)"

lemma pwf_tuple_length: "pwf_tuple n V x \<Longrightarrow> length x = n"
  unfolding pwf_tuple_def by simp

lemma pwf_tuple_Nil[simp]: "pwf_tuple n A [] = (n = 0)"
  unfolding pwf_tuple_def by auto

lemma Suc_pred_case: "Suc (x - Suc 0) = (case x of 0 \<Rightarrow> Suc 0 | _ \<Rightarrow> x)"
  by (auto split: nat.splits)

lemma pwf_tuple_Cons[simp]:
  "pwf_tuple n A (x # xs) \<longleftrightarrow> ((if x = None then 0 \<notin> A else 0 \<in> A) \<and>
   (\<exists>m. n = Suc m \<and> pwf_tuple m ((\<lambda>x. x - 1) ` (A - {0})) xs))"
  unfolding pwf_tuple_def
  by (auto 0 3 simp: nth_Cons image_iff Ball_def gr0_conv_Suc Suc_pred_case split: nat.splits)

lemma pwf_tuple_empty_iff: "pwf_tuple n {} v \<longleftrightarrow> v = replicate n None"
  by (auto simp: pwf_tuple_def intro!: nth_equalityI)

definition "unit_ptable n = {replicate n None}"

lemma in_unit_ptable: "v \<in> unit_ptable n \<longleftrightarrow> pwf_tuple n {} v"
  unfolding unit_ptable_def pwf_tuple_def by (auto intro!: nth_equalityI)

definition prestrict :: "nat set \<Rightarrow> 'a option list \<Rightarrow> 'a option list" where
  "prestrict A v = map (\<lambda>i. if i \<in> A then v ! i else None) [0 ..< length v]"

lemma prestrict_Nil[simp]: "prestrict A [] = []"
  unfolding prestrict_def by auto

lemma prestrict_Cons[simp]: "prestrict A (x # xs) =
  (if 0 \<in> A then x # prestrict ((\<lambda>x. x - 1) ` (A - {0})) xs else None # prestrict ((\<lambda>x. x - 1) ` A) xs)"
  unfolding prestrict_def
  by (auto simp: map_upt_Suc image_iff Suc_pred_case Ball_def simp del: upt_Suc split: nat.splits)

lemma prestrict_prestrict: "prestrict A (prestrict B v) = prestrict (A \<inter> B) v"
  by (simp add: prestrict_def)

lemma prestrict_idle: "pwf_tuple n A v \<Longrightarrow> prestrict A v = v"
  by (induct v arbitrary: n A) (auto split: if_splits)

lemma length_prestrict[simp]: "length (prestrict A v) = length v"
  unfolding prestrict_def by auto

lemma map_the_prestrict: "i \<in> A \<Longrightarrow> map the (prestrict A v) ! i = map the v ! i"
  by (induct v arbitrary: A i) (auto simp: nth_Cons' gr0_conv_Suc split: option.splits)

lemma pwf_tuple_prestrict: "pwf_tuple n B v \<Longrightarrow> A \<inter> B = C \<Longrightarrow> pwf_tuple n C (prestrict A v)"
  unfolding prestrict_def pwf_tuple_def by auto

lemma pwf_tuple_prestrict_simple: "pwf_tuple n B v \<Longrightarrow> A \<subseteq> B \<Longrightarrow> pwf_tuple n A (prestrict A v)"
  unfolding prestrict_def pwf_tuple_def by auto

lemma prestrict_eq_Nil[simp]: "prestrict A v = [] \<longleftrightarrow> v = []"
  unfolding prestrict_def by auto

subsection \<open>Joins of partial valuations\<close>

fun pjoin1 :: "'a option list \<times> 'a option list \<Rightarrow> 'a option list option" where
  "pjoin1 ([], []) = Some []"
| "pjoin1 (None # xs, None # ys) = map_option (Cons None) (pjoin1 (xs, ys))"
| "pjoin1 (Some x # xs, None # ys) = map_option (Cons (Some x)) (pjoin1 (xs, ys))"
| "pjoin1 (None # xs, Some y # ys) = map_option (Cons (Some y)) (pjoin1 (xs, ys))"
| "pjoin1 (Some x # xs, Some y # ys) = (if x = y
    then map_option (Cons (Some x)) (pjoin1 (xs, ys))
    else None)"
| "pjoin1 _ = None"

lemma pjoin1_Some_prestrict:
  fixes x y :: "'a option list"
  assumes "pwf_tuple n A x" "pwf_tuple n B y"
  shows "pjoin1 (x, y) = Some z \<longleftrightarrow> pwf_tuple n (A \<union> B) z \<and> prestrict A z = x \<and> prestrict B z = y"
  using assms
proof (induct "(x, y)" arbitrary: n x y z A B rule: pjoin1.induct)
  case (2 xs ys)
  then show ?case
    by (cases z) (auto 4 0 simp: image_Un Un_Diff)+
next
  case (3 x xs ys)
  then show ?case
    by (cases z) (auto 4 0 simp: image_Un Un_Diff)+
next
  case (4 xs y ys)
  then show ?case
    by (cases z) (auto 4 0 simp: image_Un Un_Diff)+
next
  case (5 x xs y ys)
  then show ?case
    by (cases z) (auto 4 0 simp: image_Un Un_Diff)+
qed auto

definition pjoin :: "'a option list set \<Rightarrow> bool \<Rightarrow> 'a option list set \<Rightarrow> 'a option list set" where
  "pjoin A pos B = (if pos then Option.these (pjoin1 ` (A \<times> B))
    else A - Option.these (pjoin1 ` (A \<times> B)))"

lemma pjoin_prestrict:
  fixes X Y :: "'a option list set"
  assumes "\<And>v. v \<in> X \<Longrightarrow> pwf_tuple n A v" "\<And>v. v \<in> Y \<Longrightarrow> pwf_tuple n B v" "\<not> b \<Longrightarrow> B \<subseteq> A"
  shows "v \<in> pjoin X b Y \<longleftrightarrow>
    pwf_tuple n (A \<union> B) v \<and> prestrict A v \<in> X \<and> (if b then prestrict B v \<in> Y else prestrict B v \<notin> Y)"
  by (auto 4 4 simp: pjoin_def Option.these_def image_iff assms pwf_tuple_prestrict sup_absorb1 prestrict_idle
    prestrict_idle[OF assms(1)] elim: assms
    dest: pjoin1_Some_prestrict[OF assms(1,2), THEN iffD1, rotated -1]
    dest!: spec[of _ "Some v"]
    intro!: exI[of _ "Some v"] pjoin1_Some_prestrict[THEN iffD2, symmetric] bexI[rotated])

lemma finite_listset: "(\<And>A. A \<in> set xs \<Longrightarrow> finite A) \<Longrightarrow> finite (listset xs)"
  by (induct xs) (simp_all add: set_Cons_def finite_image_set2)

fun pjoinN :: "'a option list list \<Rightarrow> 'a option list option" where
"pjoinN [] = Some []"
|"pjoinN (a#b#cs) =  (case (pjoin1 (a, b)) of None \<Rightarrow> None| Some x \<Rightarrow> pjoinN (x#cs))"
|"pjoinN (a#[]) = Some a"

lemma in_listset_conv_list_all2: "xs \<in> listset ys \<longleftrightarrow> list_all2 (\<in>) xs ys"
  by (induct ys arbitrary: xs) (auto simp: set_Cons_def list_all2_Cons2)

lemma pjoinN_Some_prestrict:
  fixes as :: "'a option list list"
  fixes bs :: "nat set list"
  assumes "list_all2 (pwf_tuple n) bs as"
  assumes "as\<noteq>[]"
  shows "pjoinN (as) = Some z \<longleftrightarrow> pwf_tuple n (\<Union> (set bs)) z \<and> list_all2 (\<lambda>b a. prestrict b z = a) bs as"
  using assms
proof (induct "as" arbitrary: n bs z rule: pjoinN.induct)
  case 1
  then show ?case
    by(auto)
next
  case (2 a b cs)
  from "2.prems"(1) obtain A B Cs where bs: "bs = A # B # Cs"
    and wf: "pwf_tuple n A a" "pwf_tuple n B b" "list_all2 (pwf_tuple n) Cs cs"
    by (auto simp: list_all2_Cons2)
  have pjoin_prestrict: "pjoin1 (a, b) = Some (prestrict (A \<union> B) z) \<longleftrightarrow> prestrict A z = a \<and> prestrict B z = b"
    if "pwf_tuple n (\<Union> (set bs)) z"
  proof -
    have "pwf_tuple n (A \<union> B) (prestrict (A \<union> B) z)"
      using that by (auto simp: bs intro: pwf_tuple_prestrict_simple)
    then show ?thesis
      using pjoin1_Some_prestrict[OF wf(1,2)] by (simp add: prestrict_prestrict)
  qed
  show ?case
  proof (cases "pjoin1 (a, b)")
    case None
    then have "pjoinN (a # b # cs) \<noteq> Some z"
      by simp
    moreover have "\<not> (pwf_tuple n (\<Union> (set bs)) z \<and> list_all2 (\<lambda>b a. prestrict b z = a) bs (a # b # cs))"
      using pjoin_prestrict None by (auto simp: bs)
    ultimately show ?thesis
      by blast
  next
    case (Some c)
    with pjoin1_Some_prestrict[OF wf(1,2), of c] have c: "pwf_tuple n (A \<union> B) c"
      by simp
    have IH: "pjoinN (c # cs) = Some z \<longleftrightarrow> pwf_tuple n (A \<union> B \<union> \<Union> (set Cs)) z
      \<and> prestrict (A \<union> B) z = c \<and> list_all2 (\<lambda>b a. prestrict b z = a) Cs cs"
      using "2.hyps"[of c n "(A \<union> B) # Cs" z] Some c wf(3) by simp
    have "prestrict (A \<union> B) z = c \<longleftrightarrow> prestrict A z = a \<and> prestrict B z = b"
      if "pwf_tuple n (\<Union> (set bs)) z"
      using pjoin_prestrict[OF that] Some by auto
    with Some IH show ?thesis
      by (auto simp: bs Un_assoc)
  qed
next
  case (3 a)
  from "3.prems"(1) obtain b where bs: "bs = [b]" and wf: "pwf_tuple n b a"
    by (metis list_all2_Cons2 list_all2_Nil2)
  show ?case
  proof
    assume "pjoinN [a] = Some z"
    then have "z = a"
      by simp
    with wf show "pwf_tuple n (\<Union> (set bs)) z \<and> list_all2 (\<lambda>b a. prestrict b z = a) bs [a]"
      by (simp add: bs prestrict_idle)
  next
    assume "pwf_tuple n (\<Union> (set bs)) z \<and> list_all2 (\<lambda>b a. prestrict b z = a) bs [a]"
    then have "pwf_tuple n b z" and "prestrict b z = a"
      by (simp_all add: bs)
    then show "pjoinN [a] = Some z"
      by (simp add: prestrict_idle)
  qed
qed

lemma Collect_singleton_tuple_eq_image: "i < n \<Longrightarrow> {v. pwf_tuple n {i} v \<and> P (map the v ! i)} =
  (\<lambda>x. (replicate n None)[i := Some x]) ` Collect P"
  unfolding pwf_tuple_def
  by (auto simp add: list_eq_iff_nth_eq nth_list_update intro: rev_image_eqI)


subsection \<open>Finiteness for predicates and LetPast\<close>

lemma sat_the_prestrict: "fv \<phi> \<subseteq> A \<Longrightarrow>
  Formula.sat \<sigma> V (map the (prestrict A v)) i \<phi> = Formula.sat \<sigma> V (map the v) i \<phi>"
  by (rule sat_fv_cong) (auto intro!: map_the_prestrict)

lemma inj_eval: " \<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow>
    inj_on (\<lambda>v. map (Formula.eval_trm (map the v)) ts) {v. pwf_tuple n (\<Union> (fv_trm ` set ts)) v}"
proof (intro inj_onI)
  fix x y
  assume vars: "\<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t"
    and x: "x \<in> {v. pwf_tuple n (\<Union> (fv_trm ` set ts)) v}"
    and y: "y \<in> {v. pwf_tuple n (\<Union> (fv_trm ` set ts)) v}"
    and eq: "map (Formula.eval_trm (map the x)) ts = map (Formula.eval_trm (map the y)) ts"
  show "x = y"
  proof (rule nth_equalityI)
    show "length x = length y"
      using x y by (simp add: pwf_tuple_def)
  next
    fix i
    assume "i < length x"
    with x y have i: "i < n" "i < length y"
      by (simp_all add: pwf_tuple_def)
    show "x ! i = y ! i"
    proof (cases "i \<in> \<Union> (fv_trm ` set ts)")
      case True
      with vars have "\<^bold>v i \<in> set ts"
        by (auto simp: Formula.is_Var_def Formula.is_Const_def)
      moreover from eq have "\<forall>t\<in>set ts. Formula.eval_trm (map the x) t = Formula.eval_trm (map the y) t"
        by simp
      ultimately have "map the x ! i = map the y ! i"
        by fastforce
      with \<open>i < length x\<close> i have "the (x ! i) = the (y ! i)"
        by simp
      moreover have "x ! i \<noteq> None" "y ! i \<noteq> None"
        using True x y i by (simp_all add: pwf_tuple_def)
      ultimately show ?thesis
        by (metis option.expand)
    next
      case False
      with x y i have "x ! i = None" "y ! i = None"
        by (auto simp: pwf_tuple_def)
      then show ?thesis
        by simp
    qed
  qed
qed

lemma inj_eval2: " \<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow>
    inj_on (\<lambda>v. (e, map (Formula.eval_trm (map the v)) ts)) {v. pwf_tuple n (\<Union> (fv_trm ` set ts)) v}"
  using inj_eval[of ts n] by (simp add: inj_on_def)

lemma finite_letpast:
  assumes fv: "{0..<Formula.nfv \<phi>} \<subseteq> fv \<phi>"
  assumes V: "\<forall>pn\<in>dom V. \<forall>i. finite {v. length v = snd pn \<and> the (V pn) v i}"
  assumes IH: "\<And>V i.
    \<forall>pn\<in>dom V. \<forall>i. finite {v. length v = snd pn \<and> the (V pn) v i} \<Longrightarrow>
    finite {v. pwf_tuple (Formula.nfv \<phi>) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
  shows "finite {v. length v = Formula.nfv \<phi> \<and>
    letpast_sat (\<lambda>X u k. Formula.sat \<sigma> (V((p, Formula.nfv \<phi>) \<mapsto> X)) u k \<phi>) v i}"
proof (induction i rule: less_induct)
  case (less i)
  let ?F = "\<lambda>X u k. Formula.sat \<sigma> (V((p, Formula.nfv \<phi>) \<mapsto> X)) u k \<phi>"
  define X where "X = (\<lambda>w j. j < i \<and> letpast_sat ?F w j)"
  let ?V = "V((p, Formula.nfv \<phi>) \<mapsto> X)"
  have "\<forall>pn\<in>dom ?V. \<forall>k. finite {v. length v = snd pn \<and> the (?V pn) v k}"
  proof (intro ballI allI)
    fix pn k
    assume "pn \<in> dom ?V"
    show "finite {v. length v = snd pn \<and> the (?V pn) v k}"
    proof (cases "pn = (p, Formula.nfv \<phi>)")
      case True
      then show ?thesis
        using less[of k] by (cases "k < i") (simp_all add: X_def fun_upd_same del: fun_upd_apply)
    next
      case False
      with \<open>pn \<in> dom ?V\<close> V show ?thesis
        by simp
    qed
  qed
  then have "finite {v. pwf_tuple (Formula.nfv \<phi>) (fv \<phi>) v \<and> Formula.sat \<sigma> ?V (map the v) i \<phi>}"
    by (rule IH)
  moreover have "{v. length v = Formula.nfv \<phi> \<and> letpast_sat ?F v i}
    \<subseteq> map the ` {v. pwf_tuple (Formula.nfv \<phi>) (fv \<phi>) v \<and> Formula.sat \<sigma> ?V (map the v) i \<phi>}"
  proof
    fix v
    assume "v \<in> {v. length v = Formula.nfv \<phi> \<and> letpast_sat ?F v i}"
    then have len: "length v = Formula.nfv \<phi>" and "letpast_sat ?F v i"
      by simp_all
    then have "Formula.sat \<sigma> ?V v i \<phi>"
      unfolding X_def by (subst (asm) letpast_sat.simps)
    moreover have "pwf_tuple (Formula.nfv \<phi>) (fv \<phi>) (map Some v)"
      using fv len by (auto simp: pwf_tuple_def)
    ultimately show "v \<in> map the ` {v. pwf_tuple (Formula.nfv \<phi>) (fv \<phi>) v \<and> Formula.sat \<sigma> ?V (map the v) i \<phi>}"
      by (intro image_eqI[where x = "map Some v"]) simp_all
  qed
  ultimately show ?case
    by (rule finite_surj)
qed

subsection \<open>Finiteness for regular expressions\<close>

lemma safe_regex_Past_finite: "Regex.safe_regex fv rgx_safe_pred Past Strict r \<Longrightarrow>
  (\<And>i \<phi>. \<phi> \<in> safe_atms r \<Longrightarrow> finite {v. pwf_tuple n (fv \<phi>) v \<and> test v i \<phi>}) \<Longrightarrow>
  finite {v. pwf_tuple n (fv_regex r) v \<and> (\<exists>j\<le>i. Regex.match (test v) r j i)}"
proof (induct Past Strict r arbitrary: i rule: safe_regex_induct)
  case (Skip k)
  have "{v. pwf_tuple n (fv_regex (Regex.Skip k)) v \<and> (\<exists>j\<le>i. Regex.match (test v) (Regex.Skip k) j i)}
    \<subseteq> unit_ptable n"
    by (auto simp flip: in_unit_ptable)
  then show ?case
    by (rule finite_subset) (simp add: unit_ptable_def)
next
  case (Test \<phi>)
  then have "\<phi> \<in> safe_atms (Regex.Test \<phi>)"
    by simp
  moreover have "{v. pwf_tuple n (fv_regex (Regex.Test \<phi>)) v \<and> (\<exists>j\<le>i. Regex.match (test v) (Regex.Test \<phi>) j i)}
    = {v. pwf_tuple n (fv \<phi>) v \<and> test v i \<phi>}"
    by auto
  ultimately show ?case
    using Test(2) by simp
next
  case (Plus r s)
  have "finite {v. pwf_tuple n (fv_regex r) v \<and> (\<exists>j\<le>i. Regex.match (test v) r j i)}"
    by (rule Plus.hyps(1)) (use Plus.prems in auto)
  moreover have "finite {v. pwf_tuple n (fv_regex s) v \<and> (\<exists>j\<le>i. Regex.match (test v) s j i)}"
    by (rule Plus.hyps(2)) (use Plus.prems in auto)
  moreover have "{v. pwf_tuple n (fv_regex (Regex.Plus r s)) v \<and> (\<exists>j\<le>i. Regex.match (test v) (Regex.Plus r s) j i)}
    \<subseteq> {v. pwf_tuple n (fv_regex r) v \<and> (\<exists>j\<le>i. Regex.match (test v) r j i)}
      \<union> {v. pwf_tuple n (fv_regex s) v \<and> (\<exists>j\<le>i. Regex.match (test v) s j i)}"
    using Plus.prems(1) by auto
  ultimately show ?case
    by (simp add: finite_subset)
next
  case (TimesP r s)
  have fv: "fv_regex (Regex.Times r s) = fv_regex r"
    using TimesP.prems(1) by auto
  have r: "finite {v. pwf_tuple n (fv_regex r) v \<and> (\<exists>j\<le>k. Regex.match (test v) r j k)}" for k
    by (rule TimesP.hyps) (use TimesP.prems in auto)
  have "{v. pwf_tuple n (fv_regex (Regex.Times r s)) v \<and> (\<exists>j\<le>i. Regex.match (test v) (Regex.Times r s) j i)}
    \<subseteq> (\<Union>k\<in>{0..i}. {v. pwf_tuple n (fv_regex r) v \<and> (\<exists>j\<le>k. Regex.match (test v) r j k)})"
  proof
    fix v
    assume "v \<in> {v. pwf_tuple n (fv_regex (Regex.Times r s)) v \<and> (\<exists>j\<le>i. Regex.match (test v) (Regex.Times r s) j i)}"
    then obtain j k where "pwf_tuple n (fv_regex r) v" "j \<le> i"
      "Regex.match (test v) r j k" "Regex.match (test v) s k i"
      unfolding fv by auto
    moreover from \<open>Regex.match (test v) s k i\<close> have "k \<le> i"
      by (rule match_le)
    ultimately show "v \<in> (\<Union>k\<in>{0..i}. {v. pwf_tuple n (fv_regex r) v \<and> (\<exists>j\<le>k. Regex.match (test v) r j k)})"
      using match_le by fastforce
  qed
  moreover have "finite (\<Union>k\<in>{0..i}. {v. pwf_tuple n (fv_regex r) v \<and> (\<exists>j\<le>k. Regex.match (test v) r j k)})"
    using r by simp
  ultimately show ?case
    by (rule finite_subset)
next
  case (Star r)
  then have "{v. pwf_tuple n (fv_regex (Regex.Star r)) v \<and> (\<exists>j\<le>i. Regex.match (test v) (Regex.Star r) j i)}
    \<subseteq> unit_ptable n"
    by (auto simp flip: in_unit_ptable)
  then show ?case
    by (rule finite_subset) (simp add: unit_ptable_def)
qed

lemma safe_regex_Future_finite: "Regex.safe_regex fv rgx_safe_pred Futu Strict r \<Longrightarrow>
  (\<And>i \<phi>. \<phi> \<in> safe_atms r \<Longrightarrow> finite {v. pwf_tuple n (fv \<phi>) v \<and> test v i \<phi>}) \<Longrightarrow>
  finite {v. pwf_tuple n (fv_regex r) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) r i j)}"
proof (induct Futu Strict r arbitrary: i rule: safe_regex_induct)
  case (Skip k)
  have "{v. pwf_tuple n (fv_regex (Regex.Skip k)) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) (Regex.Skip k) i j)}
    \<subseteq> unit_ptable n"
    by (auto simp flip: in_unit_ptable)
  then show ?case
    by (rule finite_subset) (simp add: unit_ptable_def)
next
  case (Test \<phi>)
  then have "\<phi> \<in> safe_atms (Regex.Test \<phi>)"
    by simp
  moreover have "{v. pwf_tuple n (fv_regex (Regex.Test \<phi>)) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) (Regex.Test \<phi>) i j)}
    \<subseteq> {v. pwf_tuple n (fv \<phi>) v \<and> test v i \<phi>}"
    by auto
  ultimately show ?case
    using Test(2) by (blast intro: finite_subset)
next
  case (Plus r s)
  have "finite {v. pwf_tuple n (fv_regex r) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) r i j)}"
    by (rule Plus.hyps(1)) (use Plus.prems in auto)
  moreover have "finite {v. pwf_tuple n (fv_regex s) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) s i j)}"
    by (rule Plus.hyps(2)) (use Plus.prems in auto)
  moreover have "{v. pwf_tuple n (fv_regex (Regex.Plus r s)) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) (Regex.Plus r s) i j)}
    \<subseteq> {v. pwf_tuple n (fv_regex r) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) r i j)}
      \<union> {v. pwf_tuple n (fv_regex s) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) s i j)}"
    using Plus.prems(1) by auto
  ultimately show ?case
    by (simp add: finite_subset)
next
  case (TimesF r s)
  have fv: "fv_regex (Regex.Times r s) = fv_regex s"
    using TimesF.prems(1) by auto
  have s: "finite {v. pwf_tuple n (fv_regex s) v \<and> (\<exists>j\<in>{k..thr}. Regex.match (test v) s k j)}" for k
    by (rule TimesF.hyps) (use TimesF.prems in auto)
  have "{v. pwf_tuple n (fv_regex (Regex.Times r s)) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) (Regex.Times r s) i j)}
    \<subseteq> (\<Union>k\<in>{i..thr}. {v. pwf_tuple n (fv_regex s) v \<and> (\<exists>j\<in>{k..thr}. Regex.match (test v) s k j)})"
  proof
    fix v
    assume "v \<in> {v. pwf_tuple n (fv_regex (Regex.Times r s)) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) (Regex.Times r s) i j)}"
    then obtain j k where "pwf_tuple n (fv_regex s) v" "j \<le> thr"
      "Regex.match (test v) r i k" "Regex.match (test v) s k j"
      unfolding fv by auto
    moreover from this(3,4) have "i \<le> k" "k \<le> j"
      by (simp_all add: match_le)
    ultimately show "v \<in> (\<Union>k\<in>{i..thr}. {v. pwf_tuple n (fv_regex s) v \<and> (\<exists>j\<in>{k..thr}. Regex.match (test v) s k j)})"
      by fastforce
  qed
  moreover have "finite (\<Union>k\<in>{i..thr}. {v. pwf_tuple n (fv_regex s) v \<and> (\<exists>j\<in>{k..thr}. Regex.match (test v) s k j)})"
    using s by simp
  ultimately show ?case
    by (rule finite_subset)
next
  case (Star r)
  then have "{v. pwf_tuple n (fv_regex (Regex.Star r)) v \<and> (\<exists>j\<in>{i..thr}. Regex.match (test v) (Regex.Star r) i j)}
    \<subseteq> unit_ptable n"
    by (auto simp flip: in_unit_ptable)
  then show ?case
    by (rule finite_subset) (simp add: unit_ptable_def)
qed

subsection \<open>Boundedness of recursive definitions\<close>

text \<open>The analysis @{const bst} is sound: if a variable of a safe, future-bounded subformula of a
  recursive definition's body has status @{const GGen} or @{const GCopy}, its values lie in a finite
  set that does not depend on the current table @{term S} of the defined predicate, or among the
  components of @{term S}'s tuples.  The proof uses the finiteness of smaller safe formulas, which
  the theorem below provides by induction on their size.\<close>

abbreviation fin_env :: "(Formula.name \<times> nat \<rightharpoonup> Formula.env \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "fin_env V \<equiv> \<forall>pn\<in>dom V. \<forall>i. finite {v. length v = snd pn \<and> the (V pn) v i}"

definition fin_below :: "Formula.trace \<Rightarrow> nat \<Rightarrow> bool" where
  "fin_below \<sigma> N \<longleftrightarrow> (\<forall>(\<chi> :: ty Formula.formula) i n V. size' \<chi> < N \<longrightarrow> safe_formula \<chi> \<longrightarrow>
     Safety.future_bounded \<chi> \<longrightarrow> Formula.nfv \<chi> \<le> n \<longrightarrow> fin_env V \<longrightarrow>
     finite {v. pwf_tuple n (fv \<chi>) v \<and> Formula.sat \<sigma> V (map the v) i \<chi>})"

lemma fin_belowD: "fin_below \<sigma> N \<Longrightarrow> size' \<chi> < N \<Longrightarrow> safe_formula \<chi> \<Longrightarrow> Safety.future_bounded \<chi> \<Longrightarrow>
    Formula.nfv \<chi> \<le> n \<Longrightarrow> fin_env V \<Longrightarrow> finite {v. pwf_tuple n (fv \<chi>) v \<and> Formula.sat \<sigma> V (map the v) i \<chi>}"
  unfolding fin_below_def by blast

lemma finite_proj:
  assumes "finite {v. pwf_tuple m (fv \<chi>) v \<and> Formula.sat \<sigma> W (map the v) j \<chi>}" "Formula.nfv \<chi> \<le> m" "x \<in> fv \<chi>"
  shows "finite {v ! x | v. Formula.sat \<sigma> W v j \<chi>}"
proof (rule finite_subset[OF _ finite_imageI[OF assms(1), of "\<lambda>u. the (u ! x)"]])
  have lt: "k < m" if "k \<in> fv \<chi>" for k
    using that fvi_less_nfv[of \<chi>] assms(2) by fastforce
  show "{v ! x | v. Formula.sat \<sigma> W v j \<chi>} \<subseteq> (\<lambda>u. the (u ! x)) ` {v. pwf_tuple m (fv \<chi>) v \<and> Formula.sat \<sigma> W (map the v) j \<chi>}"
  proof
    fix a
    assume "a \<in> {v ! x | v. Formula.sat \<sigma> W v j \<chi>}"
    then obtain v where a: "a = v ! x" and sat: "Formula.sat \<sigma> W v j \<chi>"
      by blast
    define u where "u = map (\<lambda>k. if k \<in> fv \<chi> then Some (v ! k) else None) [0..<m]"
    have "pwf_tuple m (fv \<chi>) u"
      by (auto simp: pwf_tuple_def u_def)
    moreover have "Formula.sat \<sigma> W (map the u) j \<chi>"
      using sat by (subst sat_fv_cong[where v' = v]) (auto simp: u_def lt)
    moreover have "the (u ! x) = a"
      using assms(3) lt[OF assms(3)] by (simp add: u_def a)
    ultimately show "a \<in> (\<lambda>u. the (u ! x)) ` {v. pwf_tuple m (fv \<chi>) v \<and> Formula.sat \<sigma> W (map the v) j \<chi>}"
      by blast
  qed
qed

lemma fin_values: "fin_below \<sigma> N \<Longrightarrow> size' \<chi> < N \<Longrightarrow> safe_formula \<chi> \<Longrightarrow> Safety.future_bounded \<chi> \<Longrightarrow>
    fin_env V \<Longrightarrow> x \<in> fv \<chi> \<Longrightarrow> finite {v ! x | v. Formula.sat \<sigma> V v j \<chi>}"
  by (rule finite_proj[OF fin_belowD[of \<sigma> N \<chi> "Formula.nfv \<chi>"]]) simp_all

lemma finite_full_tuples:
  assumes "{0..<Formula.nfv \<chi>} \<subseteq> fv \<chi>"
    and "finite {v. pwf_tuple (Formula.nfv \<chi>) (fv \<chi>) v \<and> Formula.sat \<sigma> V (map the v) j \<chi>}"
  shows "finite {v. length v = Formula.nfv \<chi> \<and> Formula.sat \<sigma> V v j \<chi>}"
proof -
  have "{v. length v = Formula.nfv \<chi> \<and> Formula.sat \<sigma> V v j \<chi>}
    = map the ` {v. pwf_tuple (Formula.nfv \<chi>) (fv \<chi>) v \<and> Formula.sat \<sigma> V (map the v) j \<chi>}"
    using assms(1) by (auto simp: pwf_tuple_def intro!: image_eqI[where x="map Some _"])
  then show ?thesis
    using assms(2) by simp
qed

lemma finite_eval_trm:
  assumes "finite D"
  shows "finite {Formula.eval_trm v t | v. \<forall>y\<in>Formula.fv_trm t. v ! y \<in> D}"
proof -
  define m where "m = Suc (Max (insert 0 (Formula.fv_trm t)))"
  have lt: "y < m" if "y \<in> Formula.fv_trm t" for y
    using that by (simp add: m_def less_Suc_eq_le)
  obtain c :: event_data where True
    by blast
  let ?W = "{w. length w = m \<and> set w \<subseteq> insert c D}"
  have "finite ?W"
    using finite_lists_length_eq[of "insert c D" m] assms by (simp add: conj_commute)
  moreover have "{Formula.eval_trm v t | v. \<forall>y\<in>Formula.fv_trm t. v ! y \<in> D} \<subseteq> (\<lambda>w. Formula.eval_trm w t) ` ?W"
  proof
    fix a
    assume "a \<in> {Formula.eval_trm v t | v. \<forall>y\<in>Formula.fv_trm t. v ! y \<in> D}"
    then obtain v where a: "a = Formula.eval_trm v t" and v: "\<forall>y\<in>Formula.fv_trm t. v ! y \<in> D"
      by blast
    define w where "w = map (\<lambda>k. if k \<in> Formula.fv_trm t then v ! k else c) [0..<m]"
    have "w \<in> ?W"
      using v by (auto simp: w_def)
    moreover have "Formula.eval_trm w t = a"
      unfolding a by (rule eval_trm_fv_cong) (auto simp: w_def lt)
    ultimately show "a \<in> (\<lambda>w. Formula.eval_trm w t) ` ?W"
      by blast
  qed
  ultimately show ?thesis
    by (rule finite_surj)
qed

lemma gmin_cases: "gmin a b = a \<or> gmin a b = b"
  by (simp add: gmin_def)

lemma gmax_GNone_iff: "gmax a b \<noteq> GNone \<longleftrightarrow> a \<noteq> GNone \<and> b \<noteq> GNone"
  by (cases a; cases b) (simp_all add: gmax_def)

lemma gmax_GCopy: "a \<noteq> GNone \<Longrightarrow> b \<noteq> GNone \<Longrightarrow> a = GCopy \<or> b = GCopy \<Longrightarrow> gmax a b = GCopy"
  by (cases a; cases b) (simp_all add: gmax_def)

lemma bst_fv: "bst G \<chi> x \<noteq> GNone \<Longrightarrow> x \<in> fv \<chi>"
proof (induction "size \<chi>" arbitrary: \<chi> x G rule: less_induct)
  case less
  note IH = less.hyps
  show ?case
  proof (cases \<chi>)
    case (Pred e ts)
    show ?thesis
    proof (cases "genv_ok RPast G \<chi> \<and> x \<in> fv \<chi>")
      case False
      with less.prems obtain d gs where "pstat gs ts x \<noteq> GNone"
        by (auto simp: Pred bleaf_def split: option.splits)
      then obtain c where "c < length ts" "ts ! c = Formula.Var x"
        using pstat_GNoneD by blast
      then have "Formula.Var x \<in> set ts"
        by (metis nth_mem)
      then show ?thesis
        by (force simp: Pred)
    qed simp
  next
    case (Or \<phi> \<psi>)
    with less.prems IH[of \<phi> _ x] show ?thesis
      by (auto simp: bleaf_def gmax_GNone_iff split: if_splits)
  next
    case (And \<phi> \<psi>)
    show ?thesis
    proof (cases "bst G \<phi> x = GNone")
      case False
      with IH[of \<phi> _ x] show ?thesis
        by (simp add: And)
    next
      case True
      with less.prems have r: "(case \<psi> of Formula.Eq t1 t2 \<Rightarrow> eq_stat (\<lambda>y. bst G \<phi> y) t1 t2 x
        | Formula.Less t1 t2 \<Rightarrow> GNone
        | Formula.LessEq t1 t2 \<Rightarrow> GNone
        | Formula.Neg \<psi>' \<Rightarrow> GNone
        | Formula.Trigger \<phi>' I \<psi>' \<Rightarrow> (if mem I 0 then bst G \<psi>' x else GNone)
        | Formula.Release \<phi>' I \<psi>' \<Rightarrow> (if mem I 0 then bst G \<psi> x else GNone)
        | _ \<Rightarrow> bst G \<psi> x) \<noteq> GNone"
        by (auto simp: And gmin_def split: if_splits)
      have "x \<in> fv \<psi>"
      proof (cases \<psi>)
        case (Eq t1 t2)
        with r show ?thesis
          by (auto simp: eq_stat_def gmin_def split: if_splits)
      next
        case (Trigger \<phi>' I \<psi>')
        with r IH[of \<psi>' _ x] show ?thesis
          by (auto simp: And split: if_splits)
      qed (use r IH[of \<psi> _ x] in \<open>auto simp: And split: if_splits\<close>)
      then show ?thesis
        by (simp add: And)
    qed
  next
    case (Ands l)
    with less.prems obtain \<chi>' where "\<chi>' \<in> set l" "bst G \<chi>' x \<noteq> GNone"
      using foldr_gmin_mem[of "map (\<lambda>\<phi>. bst G \<phi> x) l"] by auto
    moreover have "size \<chi>' < size \<chi>"
      using \<open>\<chi>' \<in> set l\<close> by (simp add: Ands less_Suc_eq_le size_list_estimation')
    ultimately show ?thesis
      using IH[of \<chi>' _ x] by (auto simp: Ands)
  next
    case (Exists t \<phi>)
    with less.prems IH[of \<phi> _ "Suc x"] show ?thesis
      by (auto simp: bleaf_def fvi_Suc split: if_splits)
  next
    case (Since \<phi> I \<psi>)
    with less.prems IH[of \<psi> _ x] show ?thesis
      by (auto simp: bleaf_def split: if_splits)
  next
    case (Trigger \<phi> I \<psi>)
    with less.prems IH[of \<psi> _ x] show ?thesis
      by (auto simp: bleaf_def split: if_splits)
  next
    case (Release \<phi> I \<psi>)
    with less.prems IH[of \<psi> _ x] show ?thesis
      by (auto simp: bleaf_def split: if_splits)
  next
    case (Let q \<alpha> \<beta>)
    with less.prems IH[of \<beta> _ x] show ?thesis
      by (auto simp: bleaf_def split: if_splits)
  next
    case (Frz q \<alpha> \<beta>)
    with less.prems IH[of \<beta> _ x] show ?thesis
      by (auto simp: bleaf_def split: if_splits)
  next
    case (LetPast q \<alpha> \<beta>)
    with less.prems IH[of \<beta> _ x] show ?thesis
      by (auto simp: bleaf_def split: if_splits)
  next
    case (LetRec q \<alpha> \<beta>)
    with less.prems IH[of \<beta> _ x] show ?thesis
      by (auto simp: bleaf_def split: if_splits)
  qed (use less.prems in \<open>auto simp: bleaf_def split: if_splits\<close>)
qed

text \<open>The soundness of the analysis is stated for a family of interpretations @{term "W k"}, indexed
  by the tables @{term k} of the predicates being defined, with @{term "D k"} the values that a
  status @{const GCopy} admits.  The predicates outside the environment do not depend on the index,
  those that are not marked do not depend on it at earlier time points, and the parameters of each
  predicate of the environment are bounded as their statuses say.\<close>

type_synonym idx = "nat \<Rightarrow> Formula.env set"

type_synonym renv = "Formula.name \<times> nat \<rightharpoonup> Formula.env \<Rightarrow> nat \<Rightarrow> bool"

definition genv_rel :: "nat \<Rightarrow> genv \<Rightarrow> ('k \<Rightarrow> renv) \<Rightarrow> bool" where
  "genv_rel i G W \<longleftrightarrow> (\<forall>q k k'. map_of G q = None \<longrightarrow> W k q = W k' q) \<and>
     (\<forall>q e k. map_of G q = Some e \<longrightarrow> W k q \<noteq> None) \<and>
     (\<forall>q gs k k' u j. map_of G q = Some (False, gs) \<longrightarrow> length u = snd q \<longrightarrow> j < i \<longrightarrow>
        the (W k q) u j = the (W k' q) u j)"

definition genv_inv :: "nat \<Rightarrow> genv \<Rightarrow> ('k \<Rightarrow> renv) \<Rightarrow> ('k \<Rightarrow> event_data set) \<Rightarrow> bool" where
  "genv_inv i G W D \<longleftrightarrow> genv_rel i G W \<and> (\<exists>k0. fin_env (W k0)) \<and>
     (\<forall>q d gs c. map_of G q = Some (d, gs) \<longrightarrow> c < snd q \<longrightarrow> gget gs c \<noteq> GNone \<longrightarrow>
       (\<exists>C. finite C \<and> (\<forall>k u. length u = snd q \<longrightarrow> the (W k q) u i \<longrightarrow>
          u ! c \<in> C \<union> (if gget gs c = GCopy then D k else {}))))"

text \<open>Changing the interpretations of finitely many predicates, each in a symmetric mode in which
  the formula refers to it, preserves the formula's satisfaction.\<close>

lemma sat_change_preds:
  assumes "finite Q" "\<forall>q. q \<notin> Q \<longrightarrow> V q = V' q" "\<forall>q\<in>Q. V q \<noteq> None \<and> V' q \<noteq> None"
    "\<forall>q\<in>Q. rec_sym (b q) \<and> safe_letrec q \<chi> \<le> b q \<and>
      rec_pre (\<lambda>u. length u = snd q) (b q) i (the (V q)) (the (V' q))"
  shows "Formula.sat \<sigma> V v i \<chi> = Formula.sat \<sigma> V' v i \<chi>"
  using assms(1-4)
proof (induction Q arbitrary: V rule: finite_induct)
  case empty
  then have "V = V'"
    by auto
  then show ?case
    by simp
next
  case (insert q Q)
  let ?V1 = "V(q \<mapsto> the (V' q))"
  have Vq: "V(q \<mapsto> the (V q)) = V"
    using insert.prems(2) by auto
  have "Formula.sat \<sigma> (V(q \<mapsto> the (V q))) v i \<chi> = Formula.sat \<sigma> ?V1 v i \<chi>"
    using rec_rel_symD[OF safe_letrec_rel[of q \<chi> \<sigma> V], where b = "b q" and X = "the (V q)" and Y = "the (V' q)"]
      insert.prems(3) by simp
  also have "\<dots> = Formula.sat \<sigma> V' v i \<chi>"
  proof (rule insert.IH)
    show "\<forall>r. r \<notin> Q \<longrightarrow> ?V1 r = V' r"
      using insert.prems(1,2) by auto
    show "\<forall>r\<in>Q. ?V1 r \<noteq> None \<and> V' r \<noteq> None"
      using insert.prems(2) insert.hyps(2) by auto
    show "\<forall>r\<in>Q. rec_sym (b r) \<and> safe_letrec r \<chi> \<le> b r \<and>
        rec_pre (\<lambda>u. length u = snd r) (b r) i (the (?V1 r)) (the (V' r))"
      using insert.prems(3) insert.hyps(2) by auto
  qed
  finally show ?case
    unfolding Vq .
qed

lemma genv_relI:
  assumes "\<And>q k k'. map_of G q = None \<Longrightarrow> W k q = W k' q"
    "\<And>q e k. map_of G q = Some e \<Longrightarrow> W k q \<noteq> None"
    "\<And>q gs k k' u j. map_of G q = Some (False, gs) \<Longrightarrow> length u = snd q \<Longrightarrow> j < i \<Longrightarrow>
      the (W k q) u j = the (W k' q) u j"
  shows "genv_rel i G W"
  using assms unfolding genv_rel_def by blast

lemma genv_relD:
  assumes "genv_rel i G W"
  shows genv_relD_None: "map_of G q = None \<Longrightarrow> W k q = W k' q"
    and genv_relD_Some: "map_of G q = Some e \<Longrightarrow> W k q \<noteq> None"
    and genv_relD_past: "map_of G q = Some (False, gs) \<Longrightarrow> length u = snd q \<Longrightarrow> j < i \<Longrightarrow>
      the (W k q) u j = the (W k' q) u j"
  using assms unfolding genv_rel_def by blast+

lemma genv_invD:
  assumes "genv_inv i G W D"
  shows genv_invD_rel: "genv_rel i G W"
    and genv_invD_fin: "\<exists>k0. fin_env (W k0)"
    and genv_invD_cols: "map_of G q = Some (d, gs) \<Longrightarrow> c < snd q \<Longrightarrow> gget gs c \<noteq> GNone \<Longrightarrow>
      \<exists>C. finite C \<and> (\<forall>k u. length u = snd q \<longrightarrow> the (W k q) u i \<longrightarrow>
        u ! c \<in> C \<union> (if gget gs c = GCopy then D k else {}))"
  using assms unfolding genv_inv_def by blast+

lemma genv_invI:
  assumes "genv_rel i G W" "\<exists>k0. fin_env (W k0)"
    "\<And>q d gs c. map_of G q = Some (d, gs) \<Longrightarrow> c < snd q \<Longrightarrow> gget gs c \<noteq> GNone \<Longrightarrow>
      \<exists>C. finite C \<and> (\<forall>k u. length u = snd q \<longrightarrow> the (W k q) u i \<longrightarrow>
        u ! c \<in> C \<union> (if gget gs c = GCopy then D k else {}))"
  shows "genv_inv i G W D"
  using assms unfolding genv_inv_def by blast

lemma genv_agree:
  assumes R: "genv_rel i G W" and ok: "genv_ok m G \<chi>"
    and m: "m = RPast \<and> j = i \<or> m = RNonFutu \<and> j < i \<or> m = RUnused"
  shows "Formula.sat \<sigma> (W k) v j \<chi> = Formula.sat \<sigma> (W k') v j \<chi>"
proof (rule sat_change_preds[where Q = "dom (map_of G)" and b = "\<lambda>q. lmode m (fst (the (map_of G q)))"])
  show "finite (dom (map_of G))"
    by (rule finite_dom_map_of)
  show "\<forall>q. q \<notin> dom (map_of G) \<longrightarrow> W k q = W k' q"
    using genv_relD_None[OF R] by blast
  show "\<forall>q\<in>dom (map_of G). W k q \<noteq> None \<and> W k' q \<noteq> None"
    using genv_relD_Some[OF R] by blast
  show "\<forall>q\<in>dom (map_of G). rec_sym (lmode m (fst (the (map_of G q)))) \<and>
      safe_letrec q \<chi> \<le> lmode m (fst (the (map_of G q))) \<and>
      rec_pre (\<lambda>u. length u = snd q) (lmode m (fst (the (map_of G q)))) j (the (W k q)) (the (W k' q))"
  proof
    fix q
    assume "q \<in> dom (map_of G)"
    then obtain d gs where q: "map_of G q = Some (d, gs)"
      by auto
    have "safe_letrec q \<chi> \<le> lmode m d"
      by (rule genv_okD[OF ok q])
    moreover have "rec_sym (lmode m d)"
      using m by (auto simp: lmode_def rec_sym_def)
    moreover have "rec_pre (\<lambda>u. length u = snd q) (lmode m d) j (the (W k q)) (the (W k' q))"
    proof (cases d)
      case False
      have eq: "the (W k q) u j' = the (W k' q) u j'" if "length u = snd q" "j' < i" for u j'
        using genv_relD_past[OF R, of q gs] q False that by simp
      from m show ?thesis
      proof (elim disjE conjE)
        assume "m = RNonFutu" "j < i"
        then show ?thesis
          using eq by (auto simp: lmode_def False)
      qed (use eq in \<open>auto simp: lmode_def False\<close>)
    qed (simp add: lmode_def)
    ultimately show "rec_sym (lmode m (fst (the (map_of G q)))) \<and>
      safe_letrec q \<chi> \<le> lmode m (fst (the (map_of G q))) \<and>
      rec_pre (\<lambda>u. length u = snd q) (lmode m (fst (the (map_of G q)))) j (the (W k q)) (the (W k' q))"
      using q by simp
  qed
qed

lemma genv_rel_upd:
  assumes "genv_rel i G W"
  shows "genv_rel i (genv_del q G) (\<lambda>k. (W k)(q \<mapsto> X))"
proof (rule genv_relI)
  show "((W k)(q \<mapsto> X)) r = ((W k')(q \<mapsto> X)) r" if "map_of (genv_del q G) r = None" for r k k'
    using that genv_relD_None[OF assms, of r k k'] by (auto simp: map_of_genv_del split: if_splits)
  show "((W k)(q \<mapsto> X)) r \<noteq> None" if "map_of (genv_del q G) r = Some e" for r e k
    using that genv_relD_Some[OF assms, of r e k] by (auto simp: map_of_genv_del split: if_splits)
  show "the (((W k)(q \<mapsto> X)) r) u j = the (((W k')(q \<mapsto> X)) r) u j"
    if "map_of (genv_del q G) r = Some (False, gs)" "length u = snd r" "j < i" for r gs k k' u j
    using that genv_relD_past[OF assms, of r gs u j k k'] by (auto simp: map_of_genv_del split: if_splits)
qed

lemma fin_env_upd: "fin_env V \<Longrightarrow> (\<And>j. finite {u. length u = snd q \<and> F u j}) \<Longrightarrow> fin_env (V(q \<mapsto> F))"
  by auto

text \<open>A predicate defined from the family enters the environment, or leaves it if it does not
  depend on the index.\<close>

lemma genv_inv_ext:
  assumes inv: "genv_inv i G W D" and W': "\<And>k. W' k = (W (h k))(q \<mapsto> F k)"
    and D': "\<And>k. D (h k) \<subseteq> D' k" and fin: "\<exists>k0. fin_env (W' k0)"
    and indep: "\<And>k k'. u \<Longrightarrow> F k = F k'"
    and past: "\<And>k k' w j. \<not> u \<Longrightarrow> \<not> d \<Longrightarrow> length w = snd q \<Longrightarrow> j < i \<Longrightarrow> F k w j = F k' w j"
    and cols: "\<And>c. \<not> u \<Longrightarrow> c < snd q \<Longrightarrow> gget gs c \<noteq> GNone \<Longrightarrow> \<exists>C. finite C \<and>
      (\<forall>k w. length w = snd q \<longrightarrow> F k w i \<longrightarrow> w ! c \<in> C \<union> (if gget gs c = GCopy then D' k else {}))"
  shows "genv_inv i (genv_ext q u d gs G) W' D'"
proof (rule genv_invI)
  have R: "genv_rel i G W"
    by (rule genv_invD_rel[OF inv])
  show "genv_rel i (genv_ext q u d gs G) W'"
  proof (rule genv_relI)
    show "W' k r = W' k' r" if "map_of (genv_ext q u d gs G) r = None" for r k k'
    proof (cases "r = q")
      case True
      with that have "u"
        by (auto simp: map_of_genv_ext split: if_splits)
      with True show ?thesis
        using indep by (simp add: W')
    next
      case False
      with that show ?thesis
        using genv_relD_None[OF R, of r "h k" "h k'"] by (simp add: W' map_of_genv_ext)
    qed
    show "W' k r \<noteq> None" if "map_of (genv_ext q u d gs G) r = Some e" for r e k
      using that genv_relD_Some[OF R, of r e "h k"] by (auto simp: W' map_of_genv_ext split: if_splits)
    show "the (W' k r) w j = the (W' k' r) w j"
      if "map_of (genv_ext q u d gs G) r = Some (False, gs')" "length w = snd r" "j < i" for r gs' k k' w j
    proof (cases "r = q")
      case True
      with that have "\<not> u" "\<not> d"
        by (auto simp: map_of_genv_ext split: if_splits)
      with True that show ?thesis
        using past by (simp add: W')
    next
      case False
      with that show ?thesis
        using genv_relD_past[OF R, of r gs' w j "h k" "h k'"] by (simp add: W' map_of_genv_ext)
    qed
  qed
  show "\<exists>k0. fin_env (W' k0)"
    by (fact fin)
  show "\<exists>C. finite C \<and> (\<forall>k w. length w = snd r \<longrightarrow> the (W' k r) w i \<longrightarrow>
      w ! c \<in> C \<union> (if gget gs' c = GCopy then D' k else {}))"
    if r: "map_of (genv_ext q u d gs G) r = Some (d', gs')" and c: "c < snd r" "gget gs' c \<noteq> GNone" for r d' gs' c
  proof (cases "r = q")
    case True
    with r have "\<not> u" "gs' = gs"
      by (auto simp: map_of_genv_ext split: if_splits)
    with cols c True show ?thesis
      by (simp add: W')
  next
    case False
    with r have "map_of G r = Some (d', gs')"
      by (simp add: map_of_genv_ext)
    from genv_invD_cols[OF inv this c] obtain C where C: "finite C" "\<forall>k w. length w = snd r \<longrightarrow> the (W k r) w i \<longrightarrow>
        w ! c \<in> C \<union> (if gget gs' c = GCopy then D k else {})"
      by blast
    show ?thesis
    proof (intro exI[of _ C] conjI allI impI)
      fix k w
      assume "length w = snd r" "the (W' k r) w i"
      then have "w ! c \<in> C \<union> (if gget gs' c = GCopy then D (h k) else {})"
        using C(2) False by (simp add: W')
      then show "w ! c \<in> C \<union> (if gget gs' c = GCopy then D' k else {})"
        using D'[of k] by auto
    qed (fact C(1))
  qed
qed

text \<open>The interpretations of a bound predicate at earlier time points depend only on its body at
  earlier time points.\<close>

lemma letpast_sat_past_cong:
  assumes "\<And>X u j. j < i \<Longrightarrow> F X u j = G X u j" "j < i"
  shows "letpast_sat F w j = letpast_sat G w j"
  using assms(2)
proof (induction j arbitrary: w rule: less_induct)
  case (less j)
  have "(\<lambda>w' j'. j' < j \<and> letpast_sat F w' j') = (\<lambda>w' j'. j' < j \<and> letpast_sat G w' j')"
    using less by (auto simp: fun_eq_iff)
  then show ?case
    using assms(1)[OF less.prems] by (subst (1 2) letpast_sat.simps) simp
qed

lemma letrec_sat_past_cong:
  assumes "\<And>X u j. j < i \<Longrightarrow> F X u j = G X u j" "j < i"
  shows "letrec_sat n F w j = letrec_sat n G w j"
  using assms(2)
proof (induction j arbitrary: w rule: less_induct)
  case (less j)
  have "(\<lambda>u k. if k < j then letrec_sat n F u k else u \<in> S) = (\<lambda>u k. if k < j then letrec_sat n G u k else u \<in> S)" for S
    using less by (auto simp: fun_eq_iff)
  then have "(\<lambda>S. {w. length w = n \<and> F (\<lambda>u k. if k < j then letrec_sat n F u k else u \<in> S) w j}) =
      (\<lambda>S. {w. length w = n \<and> G (\<lambda>u k. if k < j then letrec_sat n G u k else u \<in> S) w j})"
    using assms(1)[OF less.prems] by (auto simp: fun_eq_iff)
  then show ?case
    by (subst (1 2) letrec_sat.simps) simp
qed

lemma lfp_tuples_bound:
  assumes "\<And>Y w. w \<in> g Y \<Longrightarrow> length w = m \<and> (\<forall>c<m. w ! c \<in> E \<union> \<Union>(set ` Y))"
  shows "lfp g \<subseteq> {w. length w = m \<and> set w \<subseteq> E}"
proof (rule lfp_lowerbound, rule subsetI)
  fix w
  assume "w \<in> g {w. length w = m \<and> set w \<subseteq> E}"
  then have "length w = m" "\<forall>c<m. w ! c \<in> E \<union> \<Union>(set ` {w. length w = m \<and> set w \<subseteq> E})"
    using assms by blast+
  moreover from this(2) have "\<forall>c<m. w ! c \<in> E"
    by blast
  ultimately show "w \<in> {w. length w = m \<and> set w \<subseteq> E}"
    by (auto simp: in_set_conv_nth)
qed

lemma lfp_sub_all: "(\<And>Y. g Y \<subseteq> A) \<Longrightarrow> lfp g \<subseteq> A"
  by (rule lfp_lowerbound) blast

lemma gget_replicate: "c < m \<Longrightarrow> gget (replicate m g) c = g"
  by (simp add: gget_def)

lemma gget_map_upt: "c < m \<Longrightarrow> gget (map f [0..<m]) c = f c"
  by (simp add: gget_def)

lemma comp_case_nat_Suc[simp]: "case_nat Y k \<circ> Suc = k"
  by (simp add: fun_eq_iff)

context
  fixes \<sigma> :: Formula.trace and N i :: nat
  assumes FIN: "fin_below \<sigma> N"
begin

lemma leaf_bound:
  assumes "size' \<chi> < N" "safe_formula \<chi>" "Safety.future_bounded \<chi>" "genv_inv i G W D"
    and lf: "genv_ok RPast G \<chi>" and x: "x \<in> fv \<chi>"
  shows "\<exists>C. finite C \<and> (\<forall>k v. Formula.sat \<sigma> (W k) v i \<chi> \<longrightarrow> v ! x \<in> C)"
proof -
  obtain k0 where k0: "fin_env (W k0)"
    using genv_invD_fin[OF assms(4)] by blast
  have R: "genv_rel i G W"
    by (rule genv_invD_rel[OF assms(4)])
  have eq: "Formula.sat \<sigma> (W k) v i \<chi> = Formula.sat \<sigma> (W k0) v i \<chi>" for k v
    by (rule genv_agree[OF R lf]) simp
  have "finite {v ! x | v. Formula.sat \<sigma> (W k0) v i \<chi>}"
    by (rule fin_values[OF FIN assms(1-3) k0 x])
  then show ?thesis
    using eq by blast
qed

lemma past_bound:
  assumes "size' \<psi> < N" "safe_formula \<psi>" "Safety.future_bounded \<psi>" "genv_inv i G W D"
    and lf: "genv_ok RNonFutu G \<psi>" and x: "x \<in> fv \<psi>"
  shows "\<exists>C. finite C \<and> (\<forall>k v j. j < i \<longrightarrow> Formula.sat \<sigma> (W k) v j \<psi> \<longrightarrow> v ! x \<in> C)"
proof -
  obtain k0 where k0: "fin_env (W k0)"
    using genv_invD_fin[OF assms(4)] by blast
  have R: "genv_rel i G W"
    by (rule genv_invD_rel[OF assms(4)])
  have eq: "Formula.sat \<sigma> (W k) v j \<psi> = Formula.sat \<sigma> (W k0) v j \<psi>" if "j < i" for k v j
    by (rule genv_agree[OF R lf]) (simp add: that)
  have fin: "finite (\<Union>j<i. {v ! x | v. Formula.sat \<sigma> (W k0) v j \<psi>})"
    using fin_values[OF FIN assms(1-3) k0 x] by blast
  show ?thesis
  proof (intro exI[of _ "\<Union>j<i. {v ! x | v. Formula.sat \<sigma> (W k0) v j \<psi>}"] conjI allI impI)
    fix k v j
    assume j: "j < i" and "Formula.sat \<sigma> (W k) v j \<psi>"
    then have "Formula.sat \<sigma> (W k0) v j \<psi>"
      using eq[OF j] by blast
    with j show "v ! x \<in> (\<Union>j<i. {v ! x | v. Formula.sat \<sigma> (W k0) v j \<psi>})"
      by blast
  qed (fact fin)
qed

lemma sat_Trigger_0: "mem I 0 \<Longrightarrow> Formula.sat \<sigma> W v i (Formula.Trigger \<phi> I \<psi>) \<Longrightarrow> Formula.sat \<sigma> W v i \<psi>"
  by auto

lemma sat_Release_0: "mem I 0 \<Longrightarrow> Formula.sat \<sigma> W v i (Formula.Release \<phi> I \<psi>) \<Longrightarrow> Formula.sat \<sigma> W v i \<psi>"
  by auto

lemma remove_neg_id: "\<forall>\<phi>'. \<chi> \<noteq> Formula.Neg \<phi>' \<Longrightarrow> remove_neg \<chi> = \<chi>"
  by (cases \<chi>) simp_all

lemma transfer_bound:
  assumes "\<And>k v. Formula.sat \<sigma> (W k) v i \<chi> \<Longrightarrow> Formula.sat \<sigma> (W k) v i \<chi>'" "b = b'" "finite C"
    "\<forall>k v. Formula.sat \<sigma> (W k) v i \<chi>' \<longrightarrow> v ! x \<in> C \<union> (if b' = GCopy then D k else {})"
  shows "\<exists>C. finite C \<and> (\<forall>k v. Formula.sat \<sigma> (W k) v i \<chi> \<longrightarrow> v ! x \<in> C \<union> (if b = GCopy then D k else {}))"
  using assms by blast

lemma nfv_Pred_upt: "Formula.nfv (Formula.Pred q (map Formula.Var [0..<m]) :: ty Formula.formula) = m"
proof -
  have "fv (Formula.Pred q (map Formula.Var [0..<m]) :: ty Formula.formula) = {0..<m}"
    by auto
  moreover have "Max (Suc ` {0..<m}) = m" if "m > 0"
    using that by (intro Max_eqI) auto
  ultimately show ?thesis
    by (cases m) (simp_all add: Formula.nfv_def)
qed

lemma bst_sound:
  fixes W :: "idx \<Rightarrow> renv" and D :: "idx \<Rightarrow> event_data set"
  shows "size' \<chi> < N \<Longrightarrow> safe_formula \<chi> \<Longrightarrow> Safety.future_bounded \<chi> \<Longrightarrow> genv_inv i G W D \<Longrightarrow>
    bst G \<chi> x \<noteq> GNone \<Longrightarrow> \<exists>C. finite C \<and> (\<forall>k v. Formula.sat \<sigma> (W k) v i \<chi> \<longrightarrow>
      v ! x \<in> C \<union> (if bst G \<chi> x = GCopy then D k else {}))"
proof (induction "size' \<chi>" arbitrary: \<chi> G W D x rule: less_induct)
  case less
  note prems = less.prems
  have IH: "\<exists>C. finite C \<and> (\<forall>k v. Formula.sat \<sigma> (W' k) v i \<chi>' \<longrightarrow>
      v ! y \<in> C \<union> (if bst G' \<chi>' y = GCopy then D' k else {}))"
    if "size' \<chi>' < size' \<chi>" "safe_formula \<chi>'" "Safety.future_bounded \<chi>'" "genv_inv i G' W' D'"
      "bst G' \<chi>' y \<noteq> GNone"
    for \<chi>' G' and W' :: "idx \<Rightarrow> renv" and D' :: "idx \<Rightarrow> event_data set" and y
    using less.hyps[OF that(1) _ that(2-5)] that(1) prems(1) by simp
  have R: "genv_rel i G W"
    by (rule genv_invD_rel[OF prems(4)])
  obtain k0 where k0: "fin_env (W k0)"
    using genv_invD_fin[OF prems(4)] by blast
  have leaf: ?case if "genv_ok RPast G \<chi>" "x \<in> fv \<chi>"
    using leaf_bound[OF prems(1-4) that] by blast
  have gen: ?case if "bst G \<chi> x = bleaf G \<chi> x GNone"
    using prems(5) leaf that by (auto simp: bleaf_def split: if_splits)
  have via_bleaf: ?case if st: "bst G \<chi> x = bleaf G \<chi> x r"
    and rest: "r \<noteq> GNone \<Longrightarrow> bst G \<chi> x = r \<Longrightarrow> ?case" for r
  proof (cases "genv_ok RPast G \<chi> \<and> x \<in> fv \<chi>")
    case True
    then show ?thesis
      using leaf by blast
  next
    case False
    with st prems(5) show ?thesis
      by (intro rest) (simp_all add: bleaf_def)
  qed
  show ?case
  proof (cases \<chi>)
    case (Pred e ts)
    let ?r = "case map_of G (e, length ts) of None \<Rightarrow> GNone | Some (d, gs) \<Rightarrow> pstat gs ts x"
    show ?thesis
    proof (rule via_bleaf)
      show "bst G \<chi> x = bleaf G \<chi> x ?r"
        by (simp add: Pred)
    next
      assume ne: "?r \<noteq> GNone" and st: "bst G \<chi> x = ?r"
      from ne obtain d gs where q: "map_of G (e, length ts) = Some (d, gs)" and ps: "pstat gs ts x \<noteq> GNone"
        by (auto split: option.splits)
      obtain c where c: "c < length ts" "ts ! c = Formula.Var x" "pstat gs ts x = gget gs c"
        using pstat_GNoneD[OF ps] by blast
      have stc: "bst G \<chi> x = gget gs c"
        using st q c(3) by simp
      have "gget gs c \<noteq> GNone"
        using ps c(3) by simp
      from genv_invD_cols[OF prems(4) q, of c] c(1) this obtain C where C: "finite C" "\<forall>k u. length u = length ts \<longrightarrow>
          the (W k (e, length ts)) u i \<longrightarrow> u ! c \<in> C \<union> (if gget gs c = GCopy then D k else {})"
        by auto
      have dom: "W k (e, length ts) \<noteq> None" for k
        by (rule genv_relD_Some[OF R q])
      show ?thesis
      proof (intro exI[of _ C] conjI allI impI)
        fix k v
        assume "Formula.sat \<sigma> (W k) v i \<chi>"
        then have "the (W k (e, length ts)) (map (Formula.eval_trm v) ts) i"
          using dom[of k] by (auto simp: Pred split: option.splits)
        then have "map (Formula.eval_trm v) ts ! c \<in> C \<union> (if gget gs c = GCopy then D k else {})"
          using C(2) by simp
        then show "v ! x \<in> C \<union> (if bst G \<chi> x = GCopy then D k else {})"
          using c by (simp add: stc)
      qed (fact C(1))
    qed
  next
    case (Or \<phi> \<psi>)
    have sz: "size' \<phi> < size' \<chi>" "size' \<psi> < size' \<chi>"
      by (simp_all add: Or)
    have safe: "safe_formula \<phi>" "safe_formula \<psi>" and fb: "Safety.future_bounded \<phi>" "Safety.future_bounded \<psi>"
      using prems(2,3) by (simp_all add: Or)
    show ?thesis
    proof (rule via_bleaf)
      show "bst G \<chi> x = bleaf G \<chi> x (gmax (bst G \<phi> x) (bst G \<psi> x))"
        by (simp add: Or)
    next
      assume ne': "gmax (bst G \<phi> x) (bst G \<psi> x) \<noteq> GNone"
        and st: "bst G \<chi> x = gmax (bst G \<phi> x) (bst G \<psi> x)"
      from ne' have ne: "bst G \<phi> x \<noteq> GNone" "bst G \<psi> x \<noteq> GNone"
        by (simp_all add: gmax_GNone_iff)
      obtain C1 where C1: "finite C1" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<phi> \<longrightarrow>
          v ! x \<in> C1 \<union> (if bst G \<phi> x = GCopy then D k else {})"
        using IH[OF sz(1) safe(1) fb(1) prems(4) ne(1)] by blast
      obtain C2 where C2: "finite C2" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<psi> \<longrightarrow>
          v ! x \<in> C2 \<union> (if bst G \<psi> x = GCopy then D k else {})"
        using IH[OF sz(2) safe(2) fb(2) prems(4) ne(2)] by blast
      show ?thesis
      proof (intro exI[of _ "C1 \<union> C2"] conjI allI impI)
        fix k v
        assume "Formula.sat \<sigma> (W k) v i \<chi>"
        then have "Formula.sat \<sigma> (W k) v i \<phi> \<or> Formula.sat \<sigma> (W k) v i \<psi>"
          by (simp add: Or)
        then show "v ! x \<in> C1 \<union> C2 \<union> (if bst G \<chi> x = GCopy then D k else {})"
          using C1(2)[rule_format, of k v] C2(2)[rule_format, of k v] gmax_GCopy[OF ne] unfolding st
          by (auto split: if_splits)
      qed (use C1 C2 in simp)
    qed
  next
    case (And \<phi> \<psi>)
    let ?A = "\<lambda>y. bst G \<phi> y"
    let ?R = "(case \<psi> of Formula.Eq t1 t2 \<Rightarrow> eq_stat ?A t1 t2 x
        | Formula.Less t1 t2 \<Rightarrow> GNone
        | Formula.LessEq t1 t2 \<Rightarrow> GNone
        | Formula.Neg \<psi>' \<Rightarrow> GNone
        | Formula.Trigger \<phi>' I \<psi>' \<Rightarrow> (if mem I 0 then bst G \<psi>' x else GNone)
        | Formula.Release \<phi>' I \<psi>' \<Rightarrow> (if mem I 0 then bst G \<psi> x else GNone)
        | _ \<Rightarrow> bst G \<psi> x)"
    have st: "bst G \<chi> x = gmin (bst G \<phi> x) ?R"
      by (simp add: And)
    have sz: "size' \<phi> < size' \<chi>" "size' \<psi> < size' \<chi>"
      by (auto simp: And split: formula.splits)
    have safe\<phi>: "safe_formula \<phi>" and fb: "Safety.future_bounded \<phi>" "Safety.future_bounded \<psi>"
      using prems(2,3) by (simp_all add: And)
    have sat_And: "Formula.sat \<sigma> W v i \<chi> \<longleftrightarrow> Formula.sat \<sigma> W v i \<phi> \<and> Formula.sat \<sigma> W v i \<psi>" for W v
      by (simp add: And)
    have IH\<phi>: "\<exists>C. finite C \<and> (\<forall>k v. Formula.sat \<sigma> (W k) v i \<phi> \<longrightarrow>
        v ! y \<in> C \<union> (if bst G \<phi> y = GCopy then D k else {}))" if "bst G \<phi> y \<noteq> GNone" for y
      by (rule IH[OF sz(1) safe\<phi> fb(1) prems(4) that])
    show ?thesis
    proof (cases "gmin (bst G \<phi> x) ?R = bst G \<phi> x")
      case True
      with prems(5) st obtain C where "finite C" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<phi> \<longrightarrow>
        v ! x \<in> C \<union> (if bst G \<phi> x = GCopy then D k else {})"
        using IH\<phi>[of x] by auto
      then show ?thesis
        using True st by (intro exI[of _ C]) (auto simp: sat_And)
    next
      case False
      with gmin_cases[of "bst G \<phi> x" ?R] have stR: "bst G \<chi> x = ?R"
        by (simp add: st)
      with prems(5) have neR: "?R \<noteq> GNone"
        by simp
      have tterm: "\<exists>C. finite C \<and> (\<forall>k v. Formula.sat \<sigma> (W k) v i \<chi> \<longrightarrow>
          v ! x \<in> C \<union> (if tstat ?A u = GCopy then D k else {}))"
        if eq: "\<And>W v. Formula.sat \<sigma> W v i \<chi> \<Longrightarrow> v ! x = Formula.eval_trm v u"
          and ne: "tstat ?A u \<noteq> GNone" for u
      proof (cases "\<exists>y. u = Formula.Var y")
        case True
        then obtain y where u: "u = Formula.Var y"
          by blast
        with ne have "bst G \<phi> y \<noteq> GNone"
          by (simp add: tstat_def)
        then obtain C where "finite C" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<phi> \<longrightarrow>
          v ! y \<in> C \<union> (if bst G \<phi> y = GCopy then D k else {})"
          using IH\<phi> by blast
        then show ?thesis
          using eq by (intro exI[of _ C]) (auto simp: u tstat_def sat_And)
      next
        case False
        then have tst: "tstat ?A u = (if \<forall>y\<in>Formula.fv_trm u. ?A y = GGen then GGen else GNone)"
          by (cases u) (simp_all add: tstat_def)
        with ne have gen: "\<forall>y\<in>Formula.fv_trm u. bst G \<phi> y = GGen"
          by (simp split: if_splits)
        have "\<forall>y\<in>Formula.fv_trm u. \<exists>C. finite C \<and> (\<forall>k v. Formula.sat \<sigma> (W k) v i \<phi> \<longrightarrow> v ! y \<in> C)"
        proof
          fix y
          assume "y \<in> Formula.fv_trm u"
          with gen have g: "bst G \<phi> y = GGen"
            by blast
          then obtain C where "finite C" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<phi> \<longrightarrow>
            v ! y \<in> C \<union> (if bst G \<phi> y = GCopy then D k else {})"
            using IH\<phi>[of y] by auto
          with g show "\<exists>C. finite C \<and> (\<forall>k v. Formula.sat \<sigma> (W k) v i \<phi> \<longrightarrow> v ! y \<in> C)"
            by auto
        qed
        then obtain f where f: "\<forall>y\<in>Formula.fv_trm u. finite (f y) \<and>
          (\<forall>k v. Formula.sat \<sigma> (W k) v i \<phi> \<longrightarrow> v ! y \<in> f y)"
          by metis
        let ?D = "\<Union>(f ` Formula.fv_trm u)"
        have "finite ?D"
          using f by auto
        then have fin: "finite {Formula.eval_trm v u | v. \<forall>y\<in>Formula.fv_trm u. v ! y \<in> ?D}"
          by (rule finite_eval_trm)
        show ?thesis
          using f eq by (intro exI[of _ "{Formula.eval_trm v u | v. \<forall>y\<in>Formula.fv_trm u. v ! y \<in> ?D}"] conjI fin)
            (fastforce simp: tst gen sat_And)
      qed
      consider (eq) t1 t2 where "\<psi> = Formula.Eq t1 t2"
        | (trig) \<phi>' I \<psi>' where "\<psi> = Formula.Trigger \<phi>' I \<psi>'"
        | (rel) \<phi>' I \<psi>' where "\<psi> = Formula.Release \<phi>' I \<psi>'"
        | (none) "?R = GNone"
        | (dflt) "?R = bst G \<psi> x" "safe_formula \<psi>"
        using prems(2) by (cases \<psi>) (auto simp: And safe_assignment_def is_constraint_iff)
      then show ?thesis
      proof cases
        case (eq t1 t2)
        have R: "?R = gmin (if t1 = Formula.Var x then tstat ?A t2 else GNone) (if t2 = Formula.Var x then tstat ?A t1 else GNone)"
          by (simp add: eq eq_stat_def)
        consider "t1 = Formula.Var x" "?R = tstat ?A t2" | "t2 = Formula.Var x" "?R = tstat ?A t1"
          using neR gmin_cases[of "if t1 = Formula.Var x then tstat ?A t2 else GNone" "if t2 = Formula.Var x then tstat ?A t1 else GNone"]
          unfolding R by (auto split: if_splits)
        then show ?thesis
        proof cases
          case 1
          from tterm[of t2] 1 neR stR show ?thesis
            by (auto simp: sat_And eq)
        next
          case 2
          from tterm[of t1] 2 neR stR show ?thesis
            by (auto simp: sat_And eq)
        qed
      next
        case (trig \<phi>' I \<psi>')
        with neR have m: "mem I 0" and ne: "bst G \<psi>' x \<noteq> GNone"
          by (auto split: if_splits)
        have "safe_formula \<psi>'"
          using prems(2) m by (auto simp: And trig safe_dual_def safe_assignment_def is_constraint_iff)
        moreover have "size' \<psi>' < size' \<chi>" "Safety.future_bounded \<psi>'"
          using sz(2) fb(2) by (simp_all add: trig)
        ultimately obtain C where C: "finite C" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<psi>' \<longrightarrow>
          v ! x \<in> C \<union> (if bst G \<psi>' x = GCopy then D k else {})"
          using IH[of \<psi>' G W D x] prems(4) ne by blast
        show ?thesis
        proof (rule transfer_bound[OF _ _ C])
          show "Formula.sat \<sigma> (W k) v i \<chi> \<Longrightarrow> Formula.sat \<sigma> (W k) v i \<psi>'" for k v
            unfolding sat_And trig by (blast dest: sat_Trigger_0[OF m])
        qed (use stR m in \<open>simp add: trig\<close>)
      next
        case (rel \<phi>' I \<psi>')
        with neR have m: "mem I 0" and ne: "bst G \<psi> x \<noteq> GNone"
          by (auto split: if_splits)
        have "safe_formula \<psi>"
          using prems(2) m by (auto simp: And rel safe_assignment_def is_constraint_iff)
        then obtain C where "finite C" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<psi> \<longrightarrow>
          v ! x \<in> C \<union> (if bst G \<psi> x = GCopy then D k else {})"
          using IH[OF sz(2) _ fb(2) prems(4) ne] by blast
        then show ?thesis
          using stR m by (intro exI[of _ C]) (auto simp: sat_And rel)
      next
        case none
        with neR show ?thesis
          by simp
      next
        case dflt
        with neR have ne: "bst G \<psi> x \<noteq> GNone"
          by simp
        obtain C where "finite C" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<psi> \<longrightarrow>
          v ! x \<in> C \<union> (if bst G \<psi> x = GCopy then D k else {})"
          using IH[OF sz(2) dflt(2) fb(2) prems(4) ne] by blast
        then show ?thesis
          using stR dflt(1) by (intro exI[of _ C]) (auto simp: sat_And)
      qed
    qed
  next
    case (Ands l)
    have st: "bst G \<chi> x = foldr gmin (map (\<lambda>\<phi>. bst G \<phi> x) l) GNone"
      by (simp add: Ands)
    with prems(5) obtain \<chi>' where \<chi>': "\<chi>' \<in> set l" "bst G \<chi> x = bst G \<chi>' x"
      using foldr_gmin_mem[of "map (\<lambda>\<phi>. bst G \<phi> x) l"] by auto
    with prems(5) have ne: "bst G \<chi>' x \<noteq> GNone"
      by simp
    have notneg: "\<forall>\<phi>'. \<chi>' \<noteq> Formula.Neg \<phi>'"
      using ne by auto
    have "safe_formula \<chi>'"
    proof (rule ccontr)
      assume "\<not> safe_formula \<chi>'"
      with \<chi>'(1) prems(2) have "safe_formula (remove_neg \<chi>')"
        by (auto simp: Ands list_all_iff split: prod.splits)
      with \<open>\<not> safe_formula \<chi>'\<close> notneg show False
        by (simp add: remove_neg_id)
    qed
    moreover have "Safety.future_bounded \<chi>'"
      using prems(3) \<chi>'(1) by (simp add: Ands list_all_iff)
    moreover have "size' \<chi>' < size' \<chi>"
      using \<chi>'(1) sum_list_mem_leq[of \<chi>' l size'] by (simp add: Ands)
    ultimately obtain C where "finite C" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<chi>' \<longrightarrow>
      v ! x \<in> C \<union> (if bst G \<chi>' x = GCopy then D k else {})"
      using IH[OF _ _ _ prems(4) ne] by blast
    then show ?thesis
      using \<chi>' by (intro exI[of _ C]) (auto simp: Ands)
  next
    case (Exists t \<phi>)
    show ?thesis
    proof (rule via_bleaf)
      show "bst G \<chi> x = bleaf G \<chi> x (bst G \<phi> (Suc x))"
        by (simp add: Exists)
    next
      assume ne: "bst G \<phi> (Suc x) \<noteq> GNone" and st: "bst G \<chi> x = bst G \<phi> (Suc x)"
      have "size' \<phi> < size' \<chi>" "safe_formula \<phi>" "Safety.future_bounded \<phi>"
        using prems(2,3) by (simp_all add: Exists)
      then obtain C where "finite C" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<phi> \<longrightarrow>
        v ! Suc x \<in> C \<union> (if bst G \<phi> (Suc x) = GCopy then D k else {})"
        using IH[OF _ _ _ prems(4) ne] by blast
      then show ?thesis
        using st by (intro exI[of _ C]) (fastforce simp: Exists)
    qed
  next
    case (Since \<phi> I \<psi>)
    have sz: "size' \<psi> < size' \<chi>" "size' \<psi> < N" and safe: "safe_formula \<psi>" and fb: "Safety.future_bounded \<psi>"
      using prems(1-3) by (simp_all add: Since)
    show ?thesis
    proof (rule via_bleaf)
      show "bst G \<chi> x = bleaf G \<chi> x (if genv_ok RNonFutu G \<psi> then
          (if memL I 0 then bst G \<psi> x else if x \<in> fv \<psi> then GGen else GNone) else GNone)"
        by (simp add: Since)
    next
      assume ne: "(if genv_ok RNonFutu G \<psi> then
          (if memL I 0 then bst G \<psi> x else if x \<in> fv \<psi> then GGen else GNone) else GNone) \<noteq> GNone"
        and st: "bst G \<chi> x = (if genv_ok RNonFutu G \<psi> then
          (if memL I 0 then bst G \<psi> x else if x \<in> fv \<psi> then GGen else GNone) else GNone)"
      from ne have lf: "genv_ok RNonFutu G \<psi>" and x: "x \<in> fv \<psi>"
        by (auto split: if_splits dest: bst_fv)
      obtain C0 where C0: "finite C0" "\<forall>k v j. j < i \<longrightarrow> Formula.sat \<sigma> (W k) v j \<psi> \<longrightarrow> v ! x \<in> C0"
        using past_bound[OF sz(2) safe fb prems(4) lf x] by blast
      show ?thesis
      proof (cases "memL I 0")
        case True
        with ne lf have ne\<psi>: "bst G \<psi> x \<noteq> GNone"
          by simp
        obtain C1 where C1: "finite C1" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<psi> \<longrightarrow>
          v ! x \<in> C1 \<union> (if bst G \<psi> x = GCopy then D k else {})"
          using IH[OF sz(1) safe fb prems(4) ne\<psi>] by blast
        show ?thesis
        proof (intro exI[of _ "C0 \<union> C1"] conjI allI impI)
          fix k v
          assume "Formula.sat \<sigma> (W k) v i \<chi>"
          then obtain j where j: "j \<le> i" "Formula.sat \<sigma> (W k) v j \<psi>"
            by (auto simp: Since)
          then show "v ! x \<in> C0 \<union> C1 \<union> (if bst G \<chi> x = GCopy then D k else {})"
            using C0 C1 st True lf by (cases "j < i") auto
        qed (use C0 C1 in simp)
      next
        case False
        show ?thesis
        proof (intro exI[of _ C0] conjI allI impI)
          fix k v
          assume "Formula.sat \<sigma> (W k) v i \<chi>"
          then obtain j where j: "j \<le> i" "mem I (\<tau> \<sigma> i - \<tau> \<sigma> j)" "Formula.sat \<sigma> (W k) v j \<psi>"
            by (auto simp: Since)
          with False have "j < i"
            by (cases "j = i") auto
          with j C0 show "v ! x \<in> C0 \<union> (if bst G \<chi> x = GCopy then D k else {})"
            by blast
        qed (use C0 in simp)
      qed
    qed
  next
    case (Trigger \<phi> I \<psi>)
    show ?thesis
    proof (rule via_bleaf)
      show "bst G \<chi> x = bleaf G \<chi> x (if mem I 0 then bst G \<psi> x else GNone)"
        by (simp add: Trigger)
    next
      assume ne: "(if mem I 0 then bst G \<psi> x else GNone) \<noteq> GNone"
        and st: "bst G \<chi> x = (if mem I 0 then bst G \<psi> x else GNone)"
      from ne have m: "mem I 0" and ne\<psi>: "bst G \<psi> x \<noteq> GNone"
        by (simp_all split: if_splits)
      have "size' \<psi> < size' \<chi>" "safe_formula \<psi>" "Safety.future_bounded \<psi>"
        using prems(2,3) m by (simp_all add: Trigger safe_dual_def)
      then obtain C where C: "finite C" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<psi> \<longrightarrow>
        v ! x \<in> C \<union> (if bst G \<psi> x = GCopy then D k else {})"
        using IH[OF _ _ _ prems(4) ne\<psi>] by blast
      show ?thesis
      proof (rule transfer_bound[OF _ _ C])
        show "Formula.sat \<sigma> (W k) v i \<chi> \<Longrightarrow> Formula.sat \<sigma> (W k) v i \<psi>" for k v
          unfolding Trigger by (rule sat_Trigger_0[OF m])
      qed (use st m in simp)
    qed
  next
    case (Release \<phi> I \<psi>)
    have m: "mem I 0"
      using prems(5) by (simp add: Release split: if_splits)
    show ?thesis
    proof (rule via_bleaf)
      show "bst G \<chi> x = bleaf G \<chi> x (bst G \<psi> x)"
        using m by (simp add: Release)
    next
      assume ne\<psi>: "bst G \<psi> x \<noteq> GNone" and st: "bst G \<chi> x = bst G \<psi> x"
      have "size' \<psi> < size' \<chi>" "safe_formula \<psi>" "Safety.future_bounded \<psi>"
        using prems(2,3) by (simp_all add: Release)
      then obtain C where C: "finite C" "\<forall>k v. Formula.sat \<sigma> (W k) v i \<psi> \<longrightarrow>
        v ! x \<in> C \<union> (if bst G \<psi> x = GCopy then D k else {})"
        using IH[OF _ _ _ prems(4) ne\<psi>] by blast
      show ?thesis
      proof (rule transfer_bound[OF _ _ C])
        show "Formula.sat \<sigma> (W k) v i \<chi> \<Longrightarrow> Formula.sat \<sigma> (W k) v i \<psi>" for k v
          unfolding Release by (rule sat_Release_0[OF m])
      qed (use st in simp)
    qed
  next
    case (Let q \<alpha> \<beta>)
    let ?q = "(q, Formula.nfv \<alpha>)"
    let ?u = "genv_ok RUnused G \<alpha>" and ?d = "\<not> genv_ok RNonFutu G \<alpha>"
    let ?gs = "map (\<lambda>c. bst G \<alpha> c) [0..<Formula.nfv \<alpha>]"
    let ?G' = "genv_ext ?q ?u ?d ?gs G"
    let ?F = "\<lambda>k w j. Formula.sat \<sigma> (W k) w j \<alpha>"
    let ?W' = "\<lambda>k. (W k)(?q \<mapsto> ?F k)"
    show ?thesis
    proof (rule via_bleaf)
      show "bst G \<chi> x = bleaf G \<chi> x (bst ?G' \<beta> x)"
        by (simp add: Let)
    next
      assume ne\<beta>: "bst ?G' \<beta> x \<noteq> GNone" and st: "bst G \<chi> x = bst ?G' \<beta> x"
      have s\<alpha>: "size' \<alpha> < size' \<chi>" "size' \<alpha> < N" "safe_formula \<alpha>" "Safety.future_bounded \<alpha>"
        "{0..<Formula.nfv \<alpha>} \<subseteq> fv \<alpha>"
        using prems(1-3) by (simp_all add: Let)
      have inv': "genv_inv i ?G' ?W' D"
      proof (rule genv_inv_ext[OF prems(4), where h = id and q = ?q and F = ?F and u = ?u and d = ?d
            and gs = ?gs and W' = ?W' and D' = D])
        have "finite {u. length u = Formula.nfv \<alpha> \<and> ?F k0 u j}" for j
          by (rule finite_full_tuples[OF s\<alpha>(5) fin_belowD[OF FIN s\<alpha>(2-4) order_refl k0]])
        then show "\<exists>k0. fin_env (?W' k0)"
          using k0 by (intro exI[of _ k0] fin_env_upd) auto
        show "?F k = ?F k'" if ?u for k k'
          using genv_agree[OF R that] by (auto simp: fun_eq_iff)
        show "?F k w j = ?F k' w j" if "\<not> ?d" "j < i" for k k' w j
          using genv_agree[OF R, of RNonFutu \<alpha> j] that by simp
        show "\<exists>C. finite C \<and> (\<forall>k w. length w = snd ?q \<longrightarrow> ?F k w i \<longrightarrow>
            w ! c \<in> C \<union> (if gget ?gs c = GCopy then D k else {}))"
          if "c < snd ?q" "gget ?gs c \<noteq> GNone" for c
        proof -
          have g: "gget ?gs c = bst G \<alpha> c"
            using that(1) by (simp add: gget_map_upt)
          from IH[OF s\<alpha>(1,3,4) prems(4), of c] that(2) obtain C where C: "finite C"
            "\<forall>k v. Formula.sat \<sigma> (W k) v i \<alpha> \<longrightarrow> v ! c \<in> C \<union> (if bst G \<alpha> c = GCopy then D k else {})"
            unfolding g by blast
          show ?thesis
            unfolding g using C by blast
        qed
      qed simp_all
      obtain C where C: "finite C" "\<forall>k v. Formula.sat \<sigma> (?W' k) v i \<beta> \<longrightarrow>
          v ! x \<in> C \<union> (if bst ?G' \<beta> x = GCopy then D k else {})"
        using IH[OF _ _ _ inv' ne\<beta>] prems(2,3) by (auto simp: Let)
      show ?thesis
        using C st by (intro exI[of _ C]) (simp add: Let)
    qed
  next
    case (Frz q \<alpha> \<beta>)
    let ?q = "(q, Formula.nfv \<alpha>)"
    let ?u = "genv_ok RPast G \<alpha>"
    let ?gs = "map (\<lambda>c. bst G \<alpha> c) [0..<Formula.nfv \<alpha>]"
    let ?G' = "genv_ext ?q ?u True ?gs G"
    let ?F = "\<lambda>k w j. Formula.sat \<sigma> (W k) w i \<alpha>"
    let ?W' = "\<lambda>k. (W k)(?q \<mapsto> ?F k)"
    show ?thesis
    proof (rule via_bleaf)
      show "bst G \<chi> x = bleaf G \<chi> x (bst ?G' \<beta> x)"
        by (simp add: Frz)
    next
      assume ne\<beta>: "bst ?G' \<beta> x \<noteq> GNone" and st: "bst G \<chi> x = bst ?G' \<beta> x"
      have s\<alpha>: "size' \<alpha> < size' \<chi>" "size' \<alpha> < N" "safe_formula \<alpha>" "Safety.future_bounded \<alpha>"
        "{0..<Formula.nfv \<alpha>} \<subseteq> fv \<alpha>"
        using prems(1-3) by (simp_all add: Frz)
      have inv': "genv_inv i ?G' ?W' D"
      proof (rule genv_inv_ext[OF prems(4), where h = id and q = ?q and F = ?F and u = ?u and d = True
            and gs = ?gs and W' = ?W' and D' = D])
        have "finite {u. length u = Formula.nfv \<alpha> \<and> Formula.sat \<sigma> (W k0) u i \<alpha>}"
          by (rule finite_full_tuples[OF s\<alpha>(5) fin_belowD[OF FIN s\<alpha>(2-4) order_refl k0]])
        then show "\<exists>k0. fin_env (?W' k0)"
          using k0 by (intro exI[of _ k0] fin_env_upd) auto
        show "?F k = ?F k'" if ?u for k k'
          using genv_agree[OF R that] by (auto simp: fun_eq_iff)
        show "\<exists>C. finite C \<and> (\<forall>k w. length w = snd ?q \<longrightarrow> ?F k w i \<longrightarrow>
            w ! c \<in> C \<union> (if gget ?gs c = GCopy then D k else {}))"
          if "c < snd ?q" "gget ?gs c \<noteq> GNone" for c
        proof -
          have g: "gget ?gs c = bst G \<alpha> c"
            using that(1) by (simp add: gget_map_upt)
          from IH[OF s\<alpha>(1,3,4) prems(4), of c] that(2) obtain C where C: "finite C"
            "\<forall>k v. Formula.sat \<sigma> (W k) v i \<alpha> \<longrightarrow> v ! c \<in> C \<union> (if bst G \<alpha> c = GCopy then D k else {})"
            unfolding g by blast
          show ?thesis
            unfolding g using C by blast
        qed
      qed simp_all
      obtain C where C: "finite C" "\<forall>k v. Formula.sat \<sigma> (?W' k) v i \<beta> \<longrightarrow>
          v ! x \<in> C \<union> (if bst ?G' \<beta> x = GCopy then D k else {})"
        using IH[OF _ _ _ inv' ne\<beta>] prems(2,3) by (auto simp: Frz)
      show ?thesis
        using C st by (intro exI[of _ C]) (simp add: Frz)
    qed
  next
    case (LetPast q \<alpha> \<beta>)
    let ?m = "Formula.nfv \<alpha>"
    let ?q = "(q, ?m)"
    let ?G0 = "genv_del ?q G"
    let ?u = "genv_ok RUnused ?G0 \<alpha>" and ?d = "\<not> genv_ok RNonFutu ?G0 \<alpha>"
    let ?G\<alpha> = "(?q, ?d, replicate ?m GNone) # ?G0"
    let ?gs = "map (\<lambda>c. bst ?G\<alpha> \<alpha> c) [0..<?m]"
    let ?G' = "genv_ext ?q ?u ?d ?gs G"
    let ?B = "\<lambda>k X u j. Formula.sat \<sigma> ((W k)(?q \<mapsto> X)) u j \<alpha>"
    let ?F = "\<lambda>k. letpast_sat (?B k)"
    let ?W\<alpha> = "\<lambda>k. (W k)(?q \<mapsto> \<lambda>w j. j < i \<and> ?F k w j)"
    let ?W' = "\<lambda>k. (W k)(?q \<mapsto> ?F k)"
    show ?thesis
    proof (rule via_bleaf)
      show "bst G \<chi> x = bleaf G \<chi> x (bst ?G' \<beta> x)"
        by (simp add: LetPast)
    next
      assume ne\<beta>: "bst ?G' \<beta> x \<noteq> GNone" and st: "bst G \<chi> x = bst ?G' \<beta> x"
      have s\<alpha>: "size' \<alpha> < size' \<chi>" "size' \<alpha> < N" "safe_formula \<alpha>" "Safety.future_bounded \<alpha>"
        "{0..<Formula.nfv \<alpha>} \<subseteq> fv \<alpha>"
        using prems(1-3) by (simp_all add: LetPast)
      have RX: "genv_rel i ?G0 (\<lambda>k. (W k)(?q \<mapsto> X))" for X
        by (rule genv_rel_upd[OF R])
      have finF: "finite {u. length u = ?m \<and> ?F k u j}" if "fin_env (W k)" for k j
        using fin_belowD[OF FIN s\<alpha>(2-4) order_refl] by (intro finite_letpast[OF s\<alpha>(5) that]) blast
      have indep: "?F k = ?F k'" if ?u for k k'
      proof -
        have "?B k = ?B k'"
          using genv_agree[OF RX that] by (auto simp: fun_eq_iff)
        then show ?thesis
          by simp
      qed
      have past: "?F k w j = ?F k' w j" if "\<not> ?d" "j < i" for k k' w j
        by (rule letpast_sat_past_cong[OF _ that(2)]) (use genv_agree[OF RX, of RNonFutu \<alpha>] that(1) in simp)
      have "genv_inv i (genv_ext ?q False ?d (replicate ?m GNone) G) ?W\<alpha> D"
      proof (rule genv_inv_ext[OF prems(4), where h = id and q = ?q and F = "\<lambda>k w j. j < i \<and> ?F k w j"
            and u = False and d = ?d and gs = "replicate ?m GNone" and W' = ?W\<alpha> and D' = D])
        have "finite {u. length u = ?m \<and> (j < i \<and> ?F k0 u j)}" for j
          using finF[OF k0, of j] by (rule finite_subset[rotated]) blast
        then show "\<exists>k0. fin_env (?W\<alpha> k0)"
          using k0 by (intro exI[of _ k0] fin_env_upd) auto
      qed (use past in \<open>simp_all add: gget_replicate\<close>)
      then have inv\<alpha>: "genv_inv i ?G\<alpha> ?W\<alpha> D"
        by (simp add: genv_ext_def)
      have IH\<alpha>: "\<exists>C. finite C \<and> (\<forall>k w. Formula.sat \<sigma> (?W\<alpha> k) w i \<alpha> \<longrightarrow>
          w ! c \<in> C \<union> (if bst ?G\<alpha> \<alpha> c = GCopy then D k else {}))" if "bst ?G\<alpha> \<alpha> c \<noteq> GNone" for c
        by (rule IH[OF s\<alpha>(1,3,4) inv\<alpha> that])
      have unf: "?F k w i = Formula.sat \<sigma> (?W\<alpha> k) w i \<alpha>" for k w
        by (subst letpast_sat.simps) simp
      have inv': "genv_inv i ?G' ?W' D"
      proof (rule genv_inv_ext[OF prems(4), where h = id and q = ?q and F = ?F and u = ?u and d = ?d
            and gs = ?gs and W' = ?W' and D' = D])
        show "\<exists>k0. fin_env (?W' k0)"
          using k0 finF[OF k0] by (intro exI[of _ k0] fin_env_upd) auto
        show "\<exists>C. finite C \<and> (\<forall>k w. length w = snd ?q \<longrightarrow> ?F k w i \<longrightarrow>
            w ! c \<in> C \<union> (if gget ?gs c = GCopy then D k else {}))"
          if "c < snd ?q" "gget ?gs c \<noteq> GNone" for c
        proof -
          have g: "gget ?gs c = bst ?G\<alpha> \<alpha> c"
            using that(1) by (simp add: gget_map_upt)
          from IH\<alpha>[of c] that(2) obtain C where C: "finite C"
            "\<forall>k w. Formula.sat \<sigma> (?W\<alpha> k) w i \<alpha> \<longrightarrow> w ! c \<in> C \<union> (if bst ?G\<alpha> \<alpha> c = GCopy then D k else {})"
            unfolding g by blast
          show ?thesis
            unfolding g unf using C by blast
        qed
      qed (use indep past in simp_all)
      obtain C where C: "finite C" "\<forall>k v. Formula.sat \<sigma> (?W' k) v i \<beta> \<longrightarrow>
          v ! x \<in> C \<union> (if bst ?G' \<beta> x = GCopy then D k else {})"
        using IH[OF _ _ _ inv' ne\<beta>] prems(2,3) by (auto simp: LetPast)
      show ?thesis
        using C st by (intro exI[of _ C]) (simp add: LetPast Let_def)
    qed
  next
    case (LetRec q \<alpha> \<beta>)
    let ?m = "Formula.nfv \<alpha>"
    let ?q = "(q, ?m)"
    let ?G0 = "genv_del ?q G"
    let ?u = "genv_ok RUnused ?G0 \<alpha>" and ?d = "\<not> genv_ok RNonFutu ?G0 \<alpha>"
    let ?G\<alpha> = "(?q, ?d, replicate ?m GCopy) # ?G0"
    let ?gs = "map (\<lambda>c. bst ?G\<alpha> \<alpha> c) [0..<?m]"
    let ?G' = "genv_ext ?q ?u ?d (rec_stats ?gs) G"
    let ?B = "\<lambda>k X u j. Formula.sat \<sigma> ((W k)(?q \<mapsto> X)) u j \<alpha>"
    let ?F = "\<lambda>k. letrec_sat ?m (?B k)"
    let ?X = "\<lambda>k Y u j. if j < i then ?F k u j else u \<in> Y"
    let ?W\<alpha> = "\<lambda>K. (W (K \<circ> Suc))(?q \<mapsto> ?X (K \<circ> Suc) (K 0))"
    let ?D\<alpha> = "\<lambda>K. D (K \<circ> Suc) \<union> \<Union>(set ` K 0)"
    let ?W' = "\<lambda>k. (W k)(?q \<mapsto> ?F k)"
    show ?thesis
    proof (rule via_bleaf)
      show "bst G \<chi> x = bleaf G \<chi> x (bst ?G' \<beta> x)"
        by (simp add: LetRec)
    next
      assume ne\<beta>: "bst ?G' \<beta> x \<noteq> GNone" and st: "bst G \<chi> x = bst ?G' \<beta> x"
      have s\<alpha>: "size' \<alpha> < size' \<chi>" "safe_formula \<alpha>" "Safety.future_bounded \<alpha>"
        using prems(1-3) by (simp_all add: LetRec)
      have RX: "genv_rel i ?G0 (\<lambda>k. (W k)(?q \<mapsto> X))" for X
        by (rule genv_rel_upd[OF R])
      let ?\<chi> = "Formula.LetRec q \<alpha> (Formula.Pred q (map Formula.Var [0..<?m]))"
      have fv\<chi>: "fv ?\<chi> = {0..<?m}" and nfv\<chi>: "Formula.nfv ?\<chi> = ?m"
        using nfv_Pred_upt[of q ?m] by auto
      have s\<chi>: "size' ?\<chi> < N" "safe_formula ?\<chi>" "Safety.future_bounded ?\<chi>"
        using prems(1-3) by (auto simp: LetRec)
      have finF: "finite {u. length u = ?m \<and> ?F k u j}" if V: "fin_env (W k)" for k j
      proof -
        have sat\<chi>: "Formula.sat \<sigma> (W k) w j ?\<chi> = ?F k w j" if "length w = ?m" for w
        proof -
          have "map (Formula.eval_trm w) (map Formula.Var [0..<?m]) = w"
            using that by (simp add: list_eq_iff_nth_eq)
          then show ?thesis
            by (simp add: Let_def)
        qed
        have "finite {v. pwf_tuple ?m (fv ?\<chi>) v \<and> Formula.sat \<sigma> (W k) (map the v) j ?\<chi>}"
          by (rule fin_belowD[OF FIN s\<chi> eq_imp_le[OF nfv\<chi>] V])
        then have "finite (map the ` {v. pwf_tuple ?m (fv ?\<chi>) v \<and> Formula.sat \<sigma> (W k) (map the v) j ?\<chi>})"
          by simp
        moreover have "{u. length u = ?m \<and> ?F k u j} \<subseteq>
            map the ` {v. pwf_tuple ?m (fv ?\<chi>) v \<and> Formula.sat \<sigma> (W k) (map the v) j ?\<chi>}"
          using sat\<chi> by (auto simp: fv\<chi> pwf_tuple_def intro!: image_eqI[where x="map Some _"])
        ultimately show ?thesis
          by (rule finite_subset[rotated])
      qed
      have indep: "?F k = ?F k'" if ?u for k k'
      proof -
        have "?B k = ?B k'"
          using genv_agree[OF RX that] by (auto simp: fun_eq_iff)
        then show ?thesis
          by simp
      qed
      have past: "?F k w j = ?F k' w j" if "\<not> ?d" "j < i" for k k' w j
        by (rule letrec_sat_past_cong[OF _ that(2)]) (use genv_agree[OF RX, of RNonFutu \<alpha>] that(1) in simp)
      have "genv_inv i (genv_ext ?q False ?d (replicate ?m GCopy) G) ?W\<alpha> ?D\<alpha>"
      proof (rule genv_inv_ext[OF prems(4), where h = "\<lambda>K. K \<circ> Suc" and q = ?q and F = "\<lambda>K. ?X (K \<circ> Suc) (K 0)"
            and u = False and d = ?d and gs = "replicate ?m GCopy" and W' = ?W\<alpha> and D' = ?D\<alpha>])
        show "\<exists>K0. fin_env (?W\<alpha> K0)"
          using k0 finF[OF k0]
          by (intro exI[of _ "case_nat {} k0"] fin_env_upd) (auto elim: finite_subset[rotated])
        show "?X (K \<circ> Suc) (K 0) w j = ?X (K' \<circ> Suc) (K' 0) w j" if "\<not> ?d" "j < i" for K K' w j
          using past[OF that] that(2) by simp
        show "\<exists>C. finite C \<and> (\<forall>K w. length w = snd ?q \<longrightarrow> ?X (K \<circ> Suc) (K 0) w i \<longrightarrow>
            w ! c \<in> C \<union> (if gget (replicate ?m GCopy) c = GCopy then ?D\<alpha> K else {}))" if "c < snd ?q" for c
        proof (intro exI[of _ "{}"] conjI allI impI)
          fix K w
          assume "length w = snd ?q" "?X (K \<circ> Suc) (K 0) w i"
          then have "w \<in> K 0" "c < length w"
            using that by simp_all
          then have "w ! c \<in> \<Union>(set ` K 0)"
            by (meson UN_I nth_mem)
          then show "w ! c \<in> {} \<union> (if gget (replicate ?m GCopy) c = GCopy then ?D\<alpha> K else {})"
            using that by (simp add: gget_replicate)
        qed simp
      qed simp_all
      then have inv\<alpha>: "genv_inv i ?G\<alpha> ?W\<alpha> ?D\<alpha>"
        by (simp add: genv_ext_def)
      have IH\<alpha>: "\<exists>C. finite C \<and> (\<forall>K w. Formula.sat \<sigma> (?W\<alpha> K) w i \<alpha> \<longrightarrow>
          w ! c \<in> C \<union> (if bst ?G\<alpha> \<alpha> c = GCopy then ?D\<alpha> K else {}))" if "bst ?G\<alpha> \<alpha> c \<noteq> GNone" for c
        by (rule IH[OF s\<alpha> inv\<alpha> that])
      then have "\<forall>c. \<exists>C. bst ?G\<alpha> \<alpha> c \<noteq> GNone \<longrightarrow> finite C \<and> (\<forall>K w. Formula.sat \<sigma> (?W\<alpha> K) w i \<alpha> \<longrightarrow>
          w ! c \<in> C \<union> (if bst ?G\<alpha> \<alpha> c = GCopy then ?D\<alpha> K else {}))"
        by blast
      from choice[OF this] obtain f where f: "\<And>c. bst ?G\<alpha> \<alpha> c \<noteq> GNone \<Longrightarrow> finite (f c) \<and> (\<forall>K w. Formula.sat \<sigma> (?W\<alpha> K) w i \<alpha> \<longrightarrow>
          w ! c \<in> f c \<union> (if bst ?G\<alpha> \<alpha> c = GCopy then ?D\<alpha> K else {}))"
        by blast
      define g where "g k Y = {w. length w = ?m \<and> Formula.sat \<sigma> (?W\<alpha> (case_nat Y k)) w i \<alpha>}" for k Y
      have Fi: "?F k w i \<longleftrightarrow> w \<in> lfp (g k)" for k w
        by (subst letrec_sat.simps) (simp add: g_def[abs_def])
      have cols: "\<exists>C. finite C \<and> (\<forall>k w. length w = ?m \<longrightarrow> ?F k w i \<longrightarrow>
          w ! c \<in> C \<union> (if gget (rec_stats ?gs) c = GCopy then D k else {}))"
        if c: "c < ?m" "gget (rec_stats ?gs) c \<noteq> GNone" for c
      proof -
        have rs: "gget (rec_stats ?gs) c = (if bst ?G\<alpha> \<alpha> c = GGen then GGen
            else if \<forall>c'<?m. bst ?G\<alpha> \<alpha> c' \<noteq> GNone then GCopy else GNone)"
          using c(1) by (auto simp: gget_def rec_stats_def list_all_iff)
        show ?thesis
        proof (cases "bst ?G\<alpha> \<alpha> c = GGen")
          case True
          then have fc: "finite (f c)" "\<forall>K w. Formula.sat \<sigma> (?W\<alpha> K) w i \<alpha> \<longrightarrow> w ! c \<in> f c"
            using f[of c] by auto
          have "lfp (g k) \<subseteq> {w. w ! c \<in> f c}" for k
          proof (rule lfp_sub_all)
            fix Y
            show "g k Y \<subseteq> {w. w ! c \<in> f c}"
              using fc(2)[rule_format, of "case_nat Y k"] by (auto simp: g_def)
          qed
          then show ?thesis
            using fc(1) rs True by (intro exI[of _ "f c"]) (auto simp: Fi)
        next
          case False
          with c(2) rs have all: "\<forall>c'<?m. bst ?G\<alpha> \<alpha> c' \<noteq> GNone" and cp: "gget (rec_stats ?gs) c = GCopy"
            by (auto split: if_splits)
          let ?CC = "\<Union>c'<?m. f c'"
          have lfpb: "lfp (g k) \<subseteq> {w. length w = ?m \<and> set w \<subseteq> ?CC \<union> D k}" for k
          proof (rule lfp_tuples_bound)
            fix Y w
            assume "w \<in> g k Y"
            then have len: "length w = ?m" and sat: "Formula.sat \<sigma> (?W\<alpha> (case_nat Y k)) w i \<alpha>"
              by (simp_all add: g_def)
            have "w ! c' \<in> ?CC \<union> D k \<union> \<Union>(set ` Y)" if "c' < ?m" for c'
            proof -
              have "w ! c' \<in> f c' \<union> (if bst ?G\<alpha> \<alpha> c' = GCopy then ?D\<alpha> (case_nat Y k) else {})"
                using f[of c'] all that sat by blast
              moreover have "f c' \<subseteq> ?CC"
                using that by blast
              ultimately show ?thesis
                by (auto split: if_splits)
            qed
            with len show "length w = ?m \<and> (\<forall>c'<?m. w ! c' \<in> ?CC \<union> D k \<union> \<Union>(set ` Y))"
              by blast
          qed
          have "finite ?CC"
            using f all by blast
          then show ?thesis
          proof (intro exI[of _ ?CC] conjI allI impI)
            fix k w
            assume len: "length w = ?m" and "?F k w i"
            then have "w \<in> lfp (g k)"
              by (simp add: Fi)
            with lfpb[of k] have "set w \<subseteq> ?CC \<union> D k"
              by blast
            moreover have "w ! c \<in> set w"
              using c(1) len by simp
            ultimately show "w ! c \<in> ?CC \<union> (if gget (rec_stats ?gs) c = GCopy then D k else {})"
              using cp by auto
          qed
        qed
      qed
      have inv': "genv_inv i ?G' ?W' D"
      proof (rule genv_inv_ext[OF prems(4), where h = id and q = ?q and F = ?F and u = ?u and d = ?d
            and gs = "rec_stats ?gs" and W' = ?W' and D' = D])
        show "\<exists>k0. fin_env (?W' k0)"
          using k0 finF[OF k0] by (intro exI[of _ k0] fin_env_upd) auto
      qed (use indep past cols in simp_all)
      obtain C where C: "finite C" "\<forall>k v. Formula.sat \<sigma> (?W' k) v i \<beta> \<longrightarrow>
          v ! x \<in> C \<union> (if bst ?G' \<beta> x = GCopy then D k else {})"
        using IH[OF _ _ _ inv' ne\<beta>] prems(2,3) by (auto simp: LetRec)
      show ?thesis
        using C st by (intro exI[of _ C]) (simp add: LetRec Let_def)
    qed
  next
    case (Neg \<phi>)
    with prems(5) show ?thesis
      by simp
  qed (rule gen, simp)+
qed

end

text \<open>A recursive definition whose body passes the analysis defines finite relations.\<close>

definition XS :: "nat \<Rightarrow> (Formula.env \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> Formula.env set \<Rightarrow> Formula.env \<Rightarrow> nat \<Rightarrow> bool" where
  "XS i L S u k = (if k < i then L u k else u \<in> S)"

lemma letrec_bounded_finite:
  fixes \<phi> :: "ty Formula.formula"
  assumes FIN: "fin_below \<sigma> N" and sz: "size' \<phi> < N" and safe: "safe_formula \<phi>" and fb: "Safety.future_bounded \<phi>"
    and V: "fin_env V" and bd: "letrec_bounded (p, n) \<phi>"
  shows "finite {v. letrec_sat n (\<lambda>X u k. Formula.sat \<sigma> (V((p, n) \<mapsto> X)) u k \<phi>) v i}"
proof (induction i rule: less_induct)
  case (less i)
  define F where "F = (\<lambda>X u k. Formula.sat \<sigma> (V((p, n) \<mapsto> X)) u k \<phi>)"
  define L where "L = letrec_sat n F"
  have L: "\<forall>k<i. finite {u. length u = n \<and> L u k}"
  proof (intro allI impI)
    fix k
    assume "k < i"
    then have "finite {v. letrec_sat n F v k}"
      using less[OF \<open>k < i\<close>] by (simp add: F_def fun_upd_def)
    then show "finite {u. length u = n \<and> L u k}"
      by (rule finite_subset[rotated]) (auto simp: L_def)
  qed
  let ?G = "[((p, n), False, replicate n GCopy)]"
  let ?W = "\<lambda>K :: idx. V((p, n) \<mapsto> XS i L (K 0))"
  let ?D = "\<lambda>K :: idx. \<Union>(set ` K 0)"
  have inv: "genv_inv i ?G ?W ?D"
  proof (rule genv_invI)
    show "genv_rel i ?G ?W"
      by (rule genv_relI) (auto simp: XS_def split: if_splits)
    show "\<exists>k0. fin_env (?W k0)"
      using V L by (intro exI[of _ "\<lambda>_. {}"]) (auto simp: XS_def)
    show "\<exists>C. finite C \<and> (\<forall>k u. length u = snd q \<longrightarrow> the (?W k q) u i \<longrightarrow>
        u ! c \<in> C \<union> (if gget gs c = GCopy then ?D k else {}))"
      if "map_of ?G q = Some (d, gs)" "c < snd q" "gget gs c \<noteq> GNone" for q d gs c
      using that by (intro exI[of _ "{}"]) (auto simp: XS_def gget_replicate in_set_conv_nth split: if_splits)
  qed
  have ex: "\<forall>c<n. \<exists>C. finite C \<and> (\<forall>S v. Formula.sat \<sigma> (V((p, n) \<mapsto> XS i L S)) v i \<phi> \<longrightarrow>
      v ! c \<in> C \<union> \<Union>(set ` S))"
  proof (intro allI impI)
    fix c
    assume "c < n"
    with bd have "bst ?G \<phi> c \<noteq> GNone"
      by (simp add: letrec_bounded_def)
    from bst_sound[OF FIN sz safe fb inv this] obtain C where "finite C" "\<forall>k v. Formula.sat \<sigma> (?W k) v i \<phi> \<longrightarrow>
      v ! c \<in> C \<union> (if bst ?G \<phi> c = GCopy then ?D k else {})"
      by blast
    then have C: "finite C" "\<forall>k v. Formula.sat \<sigma> (?W k) v i \<phi> \<longrightarrow> v ! c \<in> C \<union> ?D k"
      by (auto split: if_splits)
    show "\<exists>C. finite C \<and> (\<forall>S v. Formula.sat \<sigma> (V((p, n) \<mapsto> XS i L S)) v i \<phi> \<longrightarrow>
      v ! c \<in> C \<union> \<Union>(set ` S))"
    proof (intro exI[of _ C] conjI allI impI)
      fix S v
      assume "Formula.sat \<sigma> (V((p, n) \<mapsto> XS i L S)) v i \<phi>"
      then show "v ! c \<in> C \<union> \<Union>(set ` S)"
        using C(2)[rule_format, of "\<lambda>_. S" v] by simp
    qed (fact C(1))
  qed
  define f where "f c = (SOME C. finite C \<and> (\<forall>S v. Formula.sat \<sigma> (V((p, n) \<mapsto> XS i L S)) v i \<phi> \<longrightarrow>
      v ! c \<in> C \<union> \<Union>(set ` S)))" for c
  have f: "\<forall>c<n. finite (f c) \<and> (\<forall>S v. Formula.sat \<sigma> (V((p, n) \<mapsto> XS i L S)) v i \<phi> \<longrightarrow>
      v ! c \<in> f c \<union> \<Union>(set ` S))"
  proof (intro allI impI)
    fix c
    assume "c < n"
    then show "finite (f c) \<and> (\<forall>S v. Formula.sat \<sigma> (V((p, n) \<mapsto> XS i L S)) v i \<phi> \<longrightarrow>
      v ! c \<in> f c \<union> \<Union>(set ` S))"
      unfolding f_def by (rule someI_ex[OF ex[rule_format]])
  qed
  let ?W = "\<Union>c<n. f c"
  let ?G = "{w. length w = n \<and> set w \<subseteq> ?W}"
  have finG: "finite ?G"
    using f finite_lists_length_eq[of ?W n] by (simp add: conj_commute)
  have F: "F X w j = Formula.sat \<sigma> (V((p, n) \<mapsto> X)) w j \<phi>" for X w j
    by (simp add: F_def)
  have XS_eq: "XS i L S = (\<lambda>u k. if k < i then letrec_sat n F u k else u \<in> S)" for S
    by (simp add: XS_def L_def fun_eq_iff)
  let ?g = "\<lambda>S. {w. length w = n \<and> F (\<lambda>u k. if k < i then letrec_sat n F u k else u \<in> S) w i}"
  have "?g ?G \<subseteq> ?G"
  proof
    fix w
    assume "w \<in> ?g ?G"
    then have len: "length w = n" and sat: "Formula.sat \<sigma> (V((p, n) \<mapsto> XS i L ?G)) w i \<phi>"
      by (simp_all add: F XS_eq)
    have "w ! c \<in> ?W" if "c < n" for c
    proof -
      have "w ! c \<in> f c \<union> \<Union>(set ` ?G)"
        using f that sat by blast
      then show ?thesis
        using that by auto
    qed
    with len show "w \<in> ?G"
      by (auto simp: in_set_conv_nth)
  qed
  then have "lfp ?g \<subseteq> ?G"
    by (rule lfp_lowerbound)
  moreover have "{v. letrec_sat n F v i} = lfp ?g"
    by (auto simp: letrec_sat.simps[of n F _ i])
  ultimately have "{v. letrec_sat n F v i} \<subseteq> ?G"
    by (rule ord_eq_le_trans[rotated])
  then have "finite {v. letrec_sat n F v i}"
    using finG by (rule finite_subset)
  then show ?case
    unfolding F_def .
qed

subsection \<open>Finiteness of the satisfying valuations\<close>

lemma safe_formula_finite: "safe_formula \<phi> \<Longrightarrow> Safety.future_bounded \<phi> \<Longrightarrow> n\<ge> (Formula.nfv \<phi>) \<Longrightarrow> \<forall> i. finite (\<Gamma> \<sigma> i) \<Longrightarrow>
  \<forall>pn\<in>dom V. \<forall>i. finite {v. length v = snd pn \<and> the (V pn) v i} \<Longrightarrow>
  finite {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
proof(induct \<phi> arbitrary: i n V rule: safe_formula_induct)
  case (Eq_Const c d)
  then show ?case
    by(simp flip: in_unit_ptable add: unit_ptable_def)
next
  case (Eq_Var1 c x)
  then have "x < n"
    by (simp add: Formula.nfv_def)
  then show ?case
    using Collect_singleton_tuple_eq_image[of x n "\<lambda>y. c = y"] by simp
next
  case (Eq_Var2 c x)
  then have "x < n"
    by (simp add: Formula.nfv_def)
  then show ?case
    using Collect_singleton_tuple_eq_image[of x n "\<lambda>y. y = c"] by simp
next
  case (Pred e ts)
  then have vars: "\<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t"
    by simp
  show ?case
  proof (cases "V (e, length ts)")
    case None
    then have "{v. pwf_tuple n (fv (e \<dagger> ts)) v \<and> Formula.sat \<sigma> V (map the v) i (e \<dagger> ts)}
      = (\<lambda>v. (e, map (Formula.eval_trm (map the v)) ts)) -` \<Gamma> \<sigma> i
        \<inter> {v. pwf_tuple n (\<Union> (fv_trm ` set ts)) v}"
      by auto
    moreover have "finite ((\<lambda>v. (e, map (Formula.eval_trm (map the v)) ts)) -` \<Gamma> \<sigma> i
        \<inter> {v. pwf_tuple n (\<Union> (fv_trm ` set ts)) v})"
      using Pred.prems inj_eval2[OF vars] by (intro finite_vimage_IntI) simp_all
    ultimately show ?thesis
      by simp
  next
    case (Some a)
    then have "{v. pwf_tuple n (fv (e \<dagger> ts)) v \<and> Formula.sat \<sigma> V (map the v) i (e \<dagger> ts)}
      = (\<lambda>v. map (Formula.eval_trm (map the v)) ts) -` {v. length v = length ts \<and> a v i}
        \<inter> {v. pwf_tuple n (\<Union> (fv_trm ` set ts)) v}"
      by auto
    moreover from Pred.prems Some have "finite {v. length v = length ts \<and> a v i}"
      by (auto dest!: bspec[OF _ domI])
    then have "finite ((\<lambda>v. map (Formula.eval_trm (map the v)) ts) -` {v. length v = length ts \<and> a v i}
        \<inter> {v. pwf_tuple n (\<Union> (fv_trm ` set ts)) v})"
      using inj_eval[OF vars] by (rule finite_vimage_IntI)
    ultimately show ?thesis
      by simp
  qed
next
  case (Let p \<phi> \<psi>)
  let ?V = "V((p, Formula.nfv \<phi>) \<mapsto> \<lambda>w j. Formula.sat \<sigma> V w j \<phi>)"
  have "{v. length v = Formula.nfv \<phi> \<and> Formula.sat \<sigma> V v j \<phi>}
    = map the ` {v. pwf_tuple (Formula.nfv \<phi>) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) j \<phi>}" for j
    using Let.hyps(1) by (auto simp: pwf_tuple_def intro!: image_eqI[where x="map Some _"])
  moreover have "finite {v. pwf_tuple (Formula.nfv \<phi>) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) j \<phi>}" for j
    using Let by auto
  ultimately have "\<forall>pn\<in>dom ?V. \<forall>j. finite {v. length v = snd pn \<and> the (?V pn) v j}"
    using Let.prems by simp
  then have "finite {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> ?V (map the v) i \<psi>}"
    using Let by auto
  then show ?case
    by simp
next
  case (Frz p \<phi> \<psi>)
  let ?V = "V((p, Formula.nfv \<phi>) \<mapsto> \<lambda>w j. Formula.sat \<sigma> V w i \<phi>)"
  have "{v. length v = Formula.nfv \<phi> \<and> Formula.sat \<sigma> V v i \<phi>}
    = map the ` {v. pwf_tuple (Formula.nfv \<phi>) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    using Frz.hyps(1) by (auto simp: pwf_tuple_def intro!: image_eqI[where x="map Some _"])
  moreover have "finite {v. pwf_tuple (Formula.nfv \<phi>) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    using Frz by auto
  ultimately have "\<forall>pn\<in>dom ?V. \<forall>j. finite {v. length v = snd pn \<and> the (?V pn) v j}"
    using Frz.prems by simp
  then have "finite {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> ?V (map the v) i \<psi>}"
    using Frz by auto
  then show ?case
    by simp
next
  case (LetPast p \<phi> \<psi>)
  let ?F = "\<lambda>X u k. Formula.sat \<sigma> (V((p, Formula.nfv \<phi>) \<mapsto> X)) u k \<phi>"
  let ?V = "V((p, Formula.nfv \<phi>) \<mapsto> letpast_sat ?F)"
  have dom_V: "\<forall>pn\<in>dom ?V. \<forall>j. finite {v. length v = snd pn \<and> the (?V pn) v j}"
  proof (intro ballI allI)
    fix pn j
    assume "pn \<in> dom ?V"
    show "finite {v. length v = snd pn \<and> the (?V pn) v j}"
    proof (cases "pn = (p, Formula.nfv \<phi>)")
      case True
      have "finite {v. length v = Formula.nfv \<phi> \<and> letpast_sat ?F v j}"
      proof (rule finite_letpast)
        show "{0..<Formula.nfv \<phi>} \<subseteq> fv \<phi>" "\<forall>pn\<in>dom V. \<forall>i. finite {v. length v = snd pn \<and> the (V pn) v i}"
          using LetPast by auto
        show "finite {v. pwf_tuple (Formula.nfv \<phi>) (fv \<phi>) v \<and> Formula.sat \<sigma> V' (map the v) k \<phi>}"
          if "\<forall>pn\<in>dom V'. \<forall>i. finite {v. length v = snd pn \<and> the (V' pn) v i}" for V' k
          using LetPast that by (intro LetPast.hyps(5)) auto
      qed
      with True show ?thesis
        by simp
    next
      case False
      with \<open>pn \<in> dom ?V\<close> LetPast.prems show ?thesis
        by auto
    qed
  qed
  have "finite {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> ?V (map the v) i \<psi>}"
    by (rule LetPast.hyps(6)[OF _ _ _ dom_V]) (use LetPast.prems in \<open>simp_all add: Formula.nfv_def\<close>)
  then show ?case
    by (simp add: Let_def)
next
  case (LetRec p \<phi> \<psi>)
  let ?pn = "(p, Formula.nfv \<phi>)"
  let ?F = "\<lambda>X u k. Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k \<phi>"
  let ?V = "V(?pn \<mapsto> letrec_sat (Formula.nfv \<phi>) ?F)"
  have FIN: "fin_below \<sigma> (size' (Formula.LetRec p \<phi> \<psi>))"
    unfolding fin_below_def using LetRec.prems(3) by (blast intro: LetRec.hyps(8))
  have fb: "Safety.future_bounded \<phi>" "Safety.future_bounded \<psi>"
    using LetRec.prems(1) by simp_all
  have dom_V: "\<forall>pn\<in>dom ?V. \<forall>j. finite {v. length v = snd pn \<and> the (?V pn) v j}"
  proof (intro ballI allI)
    fix pn j
    assume "pn \<in> dom ?V"
    show "finite {v. length v = snd pn \<and> the (?V pn) v j}"
    proof (cases "pn = ?pn")
      case True
      have "finite {v. letrec_sat (Formula.nfv \<phi>) ?F v j}"
        by (rule letrec_bounded_finite[OF FIN _ LetRec.hyps(4) fb(1) LetRec.prems(4) LetRec.hyps(3)]) simp
      with True show ?thesis
        by (auto elim!: finite_subset[rotated])
    next
      case False
      with \<open>pn \<in> dom ?V\<close> LetRec.prems show ?thesis
        by auto
    qed
  qed
  have "finite {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> ?V (map the v) i \<psi>}"
    by (rule LetRec.hyps(7)[OF fb(2) _ _ dom_V]) (use LetRec.prems in \<open>simp_all add: Formula.nfv_def\<close>)
  then show ?case
    by (simp add: Let_def)
next
  case (And_assign \<phi> \<psi>)
  then have IH: " finite {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    by simp
  have fv_\<psi>_n: "\<forall>z\<in>fv \<psi>. z < n"
    using fvi_less_nfv[of \<psi>] And_assign(5) by fastforce
  have assign: ?case
    if x: "x < n" "x \<notin> fv \<phi>" and t: "fv_trm t \<subseteq> fv \<phi>" and fv_\<psi>: "fv \<psi> = insert x (fv_trm t)"
      and sat_\<psi>: "\<And>v. Formula.sat \<sigma> V v i \<psi> \<longleftrightarrow> v ! x = Formula.eval_trm v t" for x t
  proof (rule finite_subset)
    let ?f = "\<lambda>v. v[x := Some (Formula.eval_trm (map the v) t)]"
    let ?A = "{v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    show "finite (?f ` ?A)"
      using IH by (rule finite_imageI)
    show "{v. pwf_tuple n (fv (\<phi> \<and>\<^sub>F \<psi>)) v \<and> Formula.sat \<sigma> V (map the v) i (\<phi> \<and>\<^sub>F \<psi>)} \<subseteq> ?f ` ?A"
    proof
      fix v
      assume "v \<in> {v. pwf_tuple n (fv (\<phi> \<and>\<^sub>F \<psi>)) v \<and> Formula.sat \<sigma> V (map the v) i (\<phi> \<and>\<^sub>F \<psi>)}"
      with t fv_\<psi> sat_\<psi> have wf: "pwf_tuple n (insert x (fv \<phi>)) v"
        and sat: "Formula.sat \<sigma> V (map the v) i \<phi>" and eq: "map the v ! x = Formula.eval_trm (map the v) t"
        by (simp_all add: Un_absorb2)
      let ?u = "v[x := None]"
      from wf x have "pwf_tuple n (fv \<phi>) ?u"
        by (auto simp: pwf_tuple_def nth_list_update)
      moreover from sat x(2) have "Formula.sat \<sigma> V (map the ?u) i \<phi>"
        by (simp add: sat_the_update)
      ultimately have "?u \<in> ?A"
        by simp
      moreover have "v = ?f ?u"
      proof (rule sym)
        from x(2) t have "\<forall>z\<in>fv_trm t. map the ?u ! z = map the v ! z"
          by (auto simp: map_update intro!: nth_list_update_neq)
        then have "Formula.eval_trm (map the ?u) t = Formula.eval_trm (map the v) t"
          by (rule eval_trm_fv_cong)
        moreover from wf x(1) have "v ! x = Some (map the v ! x)"
          by (auto simp: pwf_tuple_def)
        ultimately show "?f ?u = v"
          using eq x(1) pwf_tuple_length[OF wf] by (simp add: list_update_same_conv)
      qed
      ultimately show "v \<in> ?f ` ?A"
        by (rule rev_image_eqI)
    qed
  qed
  consider x y where "\<psi> = \<^bold>v x =\<^sub>F (\<^bold>v y)" and  "(x \<notin> fv \<phi> \<longleftrightarrow> y \<in> fv \<phi>)"
    |x t where "\<psi> = \<^bold>v x =\<^sub>F t" and "\<not> Formula.is_Var t" and "(x \<notin> fv \<phi> \<and> fv_trm t \<subseteq> fv \<phi>)"
    |x t where "\<psi> = t =\<^sub>F (\<^bold>v x)" and "\<not> Formula.is_Var t" and "(x \<notin> fv \<phi> \<and> fv_trm t \<subseteq> fv \<phi>)"
    using And_assign(2)
    by(simp add: safe_assignment_def Formula.is_Var_def split: Formula.formula.splits trm.splits)
  then show ?case
  proof cases
    case 1
    with fv_\<psi>_n have "x < n" "y < n"
      by simp_all
    show ?thesis
    proof (cases "x \<in> fv \<phi>")
      case True
      with 1 \<open>y < n\<close> show ?thesis
        by (intro assign[of y "\<^bold>v x"]) auto
    next
      case False
      with 1 \<open>x < n\<close> show ?thesis
        by (intro assign[of x "\<^bold>v y"]) auto
    qed
  next
    case 2
    with fv_\<psi>_n show ?thesis
      by (intro assign[of x t]) auto
  next
    case 3
    with fv_\<psi>_n show ?thesis
      by (intro assign[of x t]) auto
  qed
next
  case (And_safe \<phi> \<psi>)
  let ?A = "\<lambda>\<phi>. {v | v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
  let ?p = "\<lambda>v. (prestrict (fv \<phi>) v, prestrict (fv \<psi>) v)"
  let ?test = "(?A \<phi> \<times> ?A \<psi>)"
  have "finite (?A \<phi>)" and "finite (?A \<psi>)" using And_safe by auto
  then have "finite (?A \<phi> \<times> ?A \<psi>)" ..
  then have "finite (Option.these (pjoin1 ` (?A \<phi> \<times> ?A \<psi>)))"
    by (auto simp: Option.these_def)
  moreover have "{v. pwf_tuple n (fv \<phi> \<union> fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi> \<and> Formula.sat \<sigma> V (map the v) i \<psi>}
      \<subseteq> Option.these (pjoin1 ` (?A \<phi> \<times> ?A \<psi>))" (is "?B \<subseteq> ?B'")
  proof
    fix v
    assume "v \<in> ?B"
    then have wf: "pwf_tuple n (fv \<phi> \<union> fv \<psi>) v"
      by simp
    from \<open>v \<in> ?B\<close> have "(prestrict (fv \<phi>) v, prestrict (fv \<psi>) v) \<in> ?A \<phi> \<times> ?A \<psi>"
      by (auto simp: pwf_tuple_prestrict_simple sat_the_prestrict)
    moreover have "pjoin1 (prestrict (fv \<phi>) v, prestrict (fv \<psi>) v) = Some v"
    proof -
      from wf have "pwf_tuple n (fv \<phi>) (prestrict (fv \<phi>) v)" "pwf_tuple n (fv \<psi>) (prestrict (fv \<psi>) v)"
        by (auto intro: pwf_tuple_prestrict_simple)
      with wf show ?thesis
        by (simp add: pjoin1_Some_prestrict)
    qed
    ultimately have "Some v \<in> pjoin1 ` (?A \<phi> \<times> ?A \<psi>)"
      by (rule rev_image_eqI[OF _ sym])
    then show "v \<in> ?B'"
      by (simp add: in_these_eq)
  qed
  ultimately show ?case
    by (auto elim!: finite_subset)
next
  case (And_constraint \<phi> \<psi>)
  then have fin: "finite {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    by simp
  have "fv (\<phi> \<and>\<^sub>F \<psi>) = fv \<phi>"
    using And_constraint.hyps(4) by (simp add: Un_absorb2)
  then have "{v. pwf_tuple n (fv (\<phi> \<and>\<^sub>F \<psi>)) v \<and> Formula.sat \<sigma> V (map the v) i (\<phi> \<and>\<^sub>F \<psi>)}
    \<subseteq> {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    by (simp add: Collect_mono_iff)
  from this fin show ?case
    by (rule finite_subset)
next
  case (And_Trigger \<phi> \<phi>' I \<psi>')
  hence obs: "finite {v. pwf_tuple n (FV \<phi>) v \<and> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile>\<^sub>M \<phi>}"
    by simp
  have "FV (\<phi> \<and>\<^sub>F (\<phi>' \<^bold>T I \<psi>')) = FV \<phi>"
    using And_Trigger.hyps(4) by (simp add: Un_absorb2)
  then have "{v. pwf_tuple n (FV (\<phi> \<and>\<^sub>F (\<phi>' \<^bold>T I \<psi>'))) v \<and> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile>\<^sub>M (\<phi> \<and>\<^sub>F (\<phi>' \<^bold>T I \<psi>'))}
    \<subseteq> {v. pwf_tuple n (FV \<phi>) v \<and> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile>\<^sub>M \<phi>}"
    by (simp add: Collect_mono_iff)
  from this obs show ?case
    by (rule finite_subset)
next
  case (And_Release \<phi> \<phi>' I \<psi>')
  hence obs: "finite {v. pwf_tuple n (FV \<phi>) v \<and> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile>\<^sub>M \<phi>}"
    by simp
  have "FV (\<phi> \<and>\<^sub>F (\<phi>' \<^bold>R I \<psi>')) = FV \<phi>"
    using And_Release.hyps(7) by (simp add: Un_absorb2)
  then have "{v. pwf_tuple n (FV (\<phi> \<and>\<^sub>F (\<phi>' \<^bold>R I \<psi>'))) v \<and> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile>\<^sub>M (\<phi> \<and>\<^sub>F (\<phi>' \<^bold>R I \<psi>'))}
    \<subseteq> {v. pwf_tuple n (FV \<phi>) v \<and> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile>\<^sub>M \<phi>}"
    by (simp add: Collect_mono_iff)
  from this obs show ?case
    by (rule finite_subset)
next
  case (And_Not \<phi> \<psi>)
  then have fin: "finite {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    by simp
  have "fv (\<phi> \<and>\<^sub>F \<not>\<^sub>F \<psi>) = fv \<phi>"
    using And_Not.hyps(4) by (simp add: Un_absorb2)
  then have "{v. pwf_tuple n (fv (\<phi> \<and>\<^sub>F \<not>\<^sub>F \<psi>)) v \<and> Formula.sat \<sigma> V (map the v) i (\<phi> \<and>\<^sub>F \<not>\<^sub>F \<psi>)}
    \<subseteq> {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    by (simp add: Collect_mono_iff)
  from this fin show ?case
    by (rule finite_subset)
next
  case (Ands l pos neg)
  let ?A = "\<lambda>\<phi>. {v | v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
  let ?p = "\<lambda>v. (map (\<lambda> \<phi>.(prestrict (fv \<phi>) v)) pos)"
  let ?A_list = "listset (map (\<lambda> \<phi>. ?A \<phi>) pos)"
  from Ands.hyps(1) have pos: "set pos = {\<phi> \<in> set l. safe_formula \<phi>}"
    by simp
  have "finite (?A \<phi>)" if "\<phi> \<in> set pos" for \<phi>
  proof -
    from that pos have "\<phi> \<in> set l"
      by simp
    with Ands.prems(1) have "Safety.future_bounded \<phi>"
      by (simp add: list_all_iff)
    moreover from \<open>\<phi> \<in> set l\<close> Ands.prems(2) have "Formula.nfv \<phi> \<le> n"
      by (simp add: Max_ge_iff)
    ultimately show ?thesis
      using that Ands.hyps(6) Ands.prems(3,4) by (simp add: list_all_iff)
  qed
  then have "finite (?A_list)"
    by (intro finite_listset) auto
  then have "finite (Option.these (pjoinN ` (?A_list)))"
    by(auto simp: Option.these_def)
  moreover have "{v. pwf_tuple n (\<Union> (fv ` set l)) v \<and> (\<forall>x\<in>set l. Formula.sat \<sigma> V (map the v) i x)}
      \<subseteq> (Option.these (pjoinN ` (?A_list)))" (is "?B \<subseteq> ?B'")
  proof
    fix v
    assume "v \<in> ?B"
    then have wf: "pwf_tuple n (\<Union> (fv ` set l)) v"
      by simp
    from \<open>v \<in> ?B\<close> have "?p v \<in> ?A_list"
      using Ands(1)
      by (auto simp: sat_the_prestrict in_listset_conv_list_all2 list.rel_map intro!: list.rel_refl_strong pwf_tuple_prestrict_simple)
    moreover have "pjoinN (?p v) = Some v"
    proof -
      have "set l = set pos \<union> set neg"
        using Ands.hyps(1) by auto
      with Ands.hyps(5) have fv_pos: "\<Union> (fv ` set pos) = \<Union> (fv ` set l)"
        by blast
      with wf have all2: "list_all2 (pwf_tuple n) (map fv pos) (?p v)"
        by (auto simp: list.rel_map intro!: list.rel_refl_strong pwf_tuple_prestrict_simple)
      from Ands.hyps(2) have "?p v \<noteq> []"
        by simp
      with wf fv_pos show ?thesis
        by (auto simp: pjoinN_Some_prestrict[OF all2] list.rel_map intro!: list.rel_refl_strong)
    qed
    ultimately have "Some v \<in> pjoinN ` ?A_list"
      by (rule rev_image_eqI[OF _ sym])
    then show "v \<in> ?B'"
      by (simp add: in_these_eq)
  qed
  ultimately show ?case
    by (auto elim!: finite_subset)
next
  case (Neg \<phi>)
  then show ?case
   by(simp flip: in_unit_ptable add: unit_ptable_def)
next
  case (Or \<phi> \<psi>)
  then have "finite {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    by(simp)
  moreover from Or have "finite {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) i \<psi>}"
    by(simp)
  ultimately have "finite ({v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>} \<union> {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) i \<psi>})"
    (is "finite ?AB")
    by(simp)
  moreover have "{v. pwf_tuple n (fv (\<phi> \<or>\<^sub>F \<psi>)) v \<and> Formula.sat \<sigma> V (map the v) i (\<phi> \<or>\<^sub>F \<psi>)} \<subseteq> ?AB"
    using Or.hyps(1) by auto
  ultimately show ?case
    by (rule finite_subset[rotated])
next
  case (Exists t \<phi>)
  from Exists have IH: "finite {v. pwf_tuple (Suc n) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    by(simp add: Formula.nfv_def fvi_Suc_bound Suc_le_eq)
  have "{v. pwf_tuple n (fv (\<exists>\<^sub>F:t. \<phi>)) v \<and> Formula.sat \<sigma> V (map the v) i (\<exists>\<^sub>F:t. \<phi>)}
    \<subseteq> tl ` {v. pwf_tuple (Suc n) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
  proof
    fix v
    assume "v \<in> {v. pwf_tuple n (fv (\<exists>\<^sub>F:t. \<phi>)) v \<and> Formula.sat \<sigma> V (map the v) i (\<exists>\<^sub>F:t. \<phi>)}"
    then obtain z where wf: "pwf_tuple n (Formula.fvi (Suc 0) \<phi>) v"
      and sat: "Formula.sat \<sigma> V (z # map the v) i \<phi>"
      by auto
    from wf Exists.hyps(2) have "pwf_tuple (Suc n) (fv \<phi>) (Some z # v)"
      by (simp add: pwf_tuple_def All_less_Suc2 fvi_Suc)
    moreover from sat have "Formula.sat \<sigma> V (map the (Some z # v)) i \<phi>"
      by simp
    ultimately have "Some z # v \<in> {v. pwf_tuple (Suc n) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
      by simp
    then show "v \<in> tl ` {v. pwf_tuple (Suc n) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
      by (rule rev_image_eqI) simp
  qed
  from this finite_imageI[OF IH] show ?case
    by (rule finite_subset)
next
  case (Agg y \<omega> tys f \<phi>)
  define b where [simp]: "b= length tys"
  from Agg have IH: "finite {v. pwf_tuple (n+b) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
    by(auto 0 4 simp add: Suc_le_eq ball_Un Formula.nfv_def intro!: Agg(5)[where ?n="n+(length tys)"] dest!: fvi_plus_bound[where b=0 and c=b, simplified])
  then have IH_alt: "finite (drop b`{v. pwf_tuple (n+b) (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>})"
    by(auto)
  have drop_b: "finite (drop b`{v. pwf_tuple (n+b) (fv \<phi>) v \<and> fv \<phi> = {0..<b}})"
  proof (rule finite_subset)
    show "drop b`{v. pwf_tuple (n+b) (fv \<phi>) v \<and> fv \<phi> = {0..<b}} \<subseteq> {replicate n None}"
      by (auto simp add: pwf_tuple_def list_eq_iff_nth_eq[where ?ys="replicate n None"])
  qed simp
  have final_subset: "finite (drop b`{v. pwf_tuple (n+b) (fv \<phi>) v \<and> (Formula.sat \<sigma> V (map the v) i \<phi> \<or> fv \<phi> = {0..<b})})"
    using drop_b IH_alt
    by (simp add: conj_disj_distribL Collect_disj_eq image_Un)
  have upd_eq: "(zs @ map the (x[y := None])) ! j = (zs @ map the x) ! j"
    if "length zs = b" and "j \<in> fv \<phi>" for x and zs :: Formula.env and j
  proof (cases "j < b")
    case True
    with that(1) show ?thesis
      by (simp add: nth_append)
  next
    case False
    with that Agg.hyps(1) have "y \<noteq> j - b"
      by auto
    with False that(1) show ?thesis
      by (simp add: nth_append map_update)
  qed
  have sat_eq: "Formula.sat \<sigma> V (zs @ map the (x[y := None])) i \<phi> = Formula.sat \<sigma> V (zs @ map the (x)) i \<phi>" if "length zs = b" for x zs
    using that by (intro sat_fv_cong) (simp add: upd_eq)
  have eval_trm_eq: "Formula.eval_trm (zs @ map the (x[y := None])) f = Formula.eval_trm (zs @ map the (x)) f" if "length zs = b" for x zs
    using upd_eq[OF that] Agg.hyps(3) by (intro eval_trm_fv_cong) blast
  let ?M = "\<lambda>u. {(x, ecard Zs) | x Zs. Zs = {zs. length zs = b \<and> Formula.sat \<sigma> V (zs @ u) i \<phi> \<and> Formula.eval_trm (zs @ u) f = x} \<and> Zs \<noteq> {}}"
  have sat_Agg: "Formula.sat \<sigma> V u i (Formula.Agg y \<omega> tys f \<phi>) \<longleftrightarrow>
    (?M u = {} \<longrightarrow> fv \<phi> \<subseteq> {0..<b}) \<and> u ! y = eval_agg_op \<omega> (?M u)" for u
    by (simp only: Formula.sat.simps Let_def b_def)
  have M_upd: "?M (map the (v[y := None])) = ?M (map the v)" for v
    by (simp only: sat_eq eval_trm_eq cong: conj_cong)
  have fv_Agg: "fv (Formula.Agg y \<omega> tys f \<phi>) = insert y (Formula.fvi b \<phi>)"
    using Agg.hyps(3) by (auto simp: fvi_iff_fv[of _ "length tys"] fvi_trm_iff_fv_trm[of _ "length tys"])
  have y_notin: "y \<notin> Formula.fvi b \<phi>"
    using Agg.hyps(1) by (simp add: fvi_iff_fv[of _ "length tys"])
  have "y < n"
    using fvi_less_nfv[of "Formula.Agg y \<omega> tys f \<phi>"] Agg.prems(2) fv_Agg by fastforce
  \<comment> \<open>a satisfying tuple is determined by its group\<close>
  let ?G = "{w. pwf_tuple n (Formula.fvi b \<phi>) w \<and> (?M (map the w) = {} \<longrightarrow> fv \<phi> \<subseteq> {0..<b})}"
  let ?g = "\<lambda>w. w[y := Some (eval_agg_op \<omega> (?M (map the w)))]"
  have S_sub: "{v. pwf_tuple n (fv (Formula.Agg y \<omega> tys f \<phi>)) v \<and> Formula.sat \<sigma> V (map the v) i (Formula.Agg y \<omega> tys f \<phi>)}
    \<subseteq> ?g ` ?G"
  proof
    fix v
    assume "v \<in> {v. pwf_tuple n (fv (Formula.Agg y \<omega> tys f \<phi>)) v \<and> Formula.sat \<sigma> V (map the v) i (Formula.Agg y \<omega> tys f \<phi>)}"
    then have wf: "pwf_tuple n (insert y (Formula.fvi b \<phi>)) v"
      and sat: "(?M (map the v) = {} \<longrightarrow> fv \<phi> \<subseteq> {0..<b}) \<and> map the v ! y = eval_agg_op \<omega> (?M (map the v))"
      unfolding mem_Collect_eq fv_Agg sat_Agg by blast+
    let ?w = "v[y := None]"
    from wf y_notin \<open>y < n\<close> have "pwf_tuple n (Formula.fvi b \<phi>) ?w"
      by (auto simp: pwf_tuple_def nth_list_update)
    moreover from sat have "?M (map the ?w) = {} \<longrightarrow> fv \<phi> \<subseteq> {0..<b}"
      unfolding M_upd by blast
    ultimately have "?w \<in> ?G"
      by blast
    moreover have "?g ?w = v"
    proof -
      from wf \<open>y < n\<close> have "v ! y \<noteq> None"
        by (simp add: pwf_tuple_def)
      with sat pwf_tuple_length[OF wf] \<open>y < n\<close> have vy: "v ! y = Some (eval_agg_op \<omega> (?M (map the v)))"
        by (cases "v ! y") auto
      have "?g ?w = v[y := Some (eval_agg_op \<omega> (?M (map the v)))]"
        by (simp only: list_update_overwrite M_upd)
      also have "\<dots> = v"
        using vy pwf_tuple_length[OF wf] \<open>y < n\<close> by (simp add: list_update_same_conv)
      finally show ?thesis .
    qed
    ultimately show "v \<in> ?g ` ?G"
      by (rule rev_image_eqI[OF _ sym])
  qed
  have G_sub: "?G \<subseteq> drop b`{v. pwf_tuple (n+b) (fv \<phi>) v \<and> (Formula.sat \<sigma> V (map the v) i \<phi> \<or> fv \<phi> = {0..<b})}"
  proof
    fix w
    assume "w \<in> ?G"
    then have wf: "pwf_tuple n (Formula.fvi b \<phi>) w" and M: "?M (map the w) = {} \<longrightarrow> fv \<phi> \<subseteq> {0..<b}"
      unfolding mem_Collect_eq by blast+
    show "w \<in> drop b`{v. pwf_tuple (n+b) (fv \<phi>) v \<and> (Formula.sat \<sigma> V (map the v) i \<phi> \<or> fv \<phi> = {0..<b})}"
    proof (cases "?M (map the w) = {}")
      case False
      then obtain zs where zs: "length zs = b" "Formula.sat \<sigma> V (zs @ map the w) i \<phi>"
        by auto
      let ?u = "map2 (\<lambda>j z. if j \<in> fv \<phi> then Some z else None) [0..<b] zs @ w"
      have "pwf_tuple (n+b) (fv \<phi>) ?u"
        unfolding pwf_tuple_def
      proof (intro conjI allI impI)
        show "length ?u = n + b"
          using zs(1) pwf_tuple_length[OF wf] by simp
        fix j
        assume "j < n + b"
        show "?u ! j = None \<longleftrightarrow> j \<notin> fv \<phi>"
        proof (cases "j < b")
          case True
          with zs(1) show ?thesis
            by (simp add: nth_append)
        next
          case False
          with \<open>j < n + b\<close> wf have "w ! (j - b) = None \<longleftrightarrow> j - b \<notin> Formula.fvi b \<phi>"
            by (simp add: pwf_tuple_def)
          with False zs(1) show ?thesis
            by (simp add: nth_append fvi_iff_fv[of _ "length tys"])
        qed
      qed
      moreover have "Formula.sat \<sigma> V (map the ?u) i \<phi>"
      proof -
        have "\<forall>j\<in>fv \<phi>. map the ?u ! j = (zs @ map the w) ! j"
          using zs(1) by (auto simp: nth_append)
        then have "Formula.sat \<sigma> V (map the ?u) i \<phi> = Formula.sat \<sigma> V (zs @ map the w) i \<phi>"
          by (rule sat_fv_cong)
        with zs(2) show ?thesis
          by simp
      qed
      ultimately have "?u \<in> {v. pwf_tuple (n+b) (fv \<phi>) v \<and> (Formula.sat \<sigma> V (map the v) i \<phi> \<or> fv \<phi> = {0..<b})}"
        by blast
      moreover have "drop b ?u = w"
        using zs(1) by simp
      ultimately show ?thesis
        by (rule rev_image_eqI[OF _ sym])
    next
      case True
      with M Agg.hyps(2) have fv_\<phi>: "fv \<phi> = {0..<b}"
        by auto
      then have "Formula.fvi b \<phi> = {}"
        by (auto simp: fvi_iff_fv[of _ "length tys"])
      with wf have w: "w = replicate n None"
        by (simp add: pwf_tuple_empty_iff)
      let ?u = "replicate b (Some undefined) @ w"
      have "pwf_tuple (n+b) (fv \<phi>) ?u"
        using w fv_\<phi> by (auto simp: pwf_tuple_def nth_append)
      with fv_\<phi> have "?u \<in> {v. pwf_tuple (n+b) (fv \<phi>) v \<and> (Formula.sat \<sigma> V (map the v) i \<phi> \<or> fv \<phi> = {0..<b})}"
        by blast
      moreover have "drop b ?u = w"
        by simp
      ultimately show ?thesis
        by (rule rev_image_eqI[OF _ sym])
    qed
  qed
  from G_sub final_subset have "finite ?G"
    by (rule finite_subset)
  then have "finite (?g ` ?G)"
    by (rule finite_imageI)
  with S_sub show ?case
    by (rule finite_subset)
next
  case (Prev I \<phi>)
  then have fin: "finite
            {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) (i-1) \<phi>}"
    by simp
  have "{v. pwf_tuple n (fv (Formula.Prev I \<phi>)) v \<and> Formula.sat \<sigma> V (map the v) i (Formula.Prev I \<phi>)}
    \<subseteq> {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) (i-1) \<phi>}"
    by (cases i) auto
  from this fin show ?case
    by (rule finite_subset)
next
  case (Next I \<phi>)
  then have fin: "finite
     {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) (Suc i) \<phi>}"
    by simp
  have "{v. pwf_tuple n (fv (Formula.Next I \<phi>)) v \<and> Formula.sat \<sigma> V (map the v) i (Formula.Next I \<phi>)}
    \<subseteq> {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) (Suc i) \<phi>}"
    by auto
  from this fin show ?case
    by (rule finite_subset)
next
  case (Since \<phi> I \<psi>)
  then have "\<forall> j. finite {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j \<psi>}"
    by(simp)
  then have fin: "finite (\<Union> j\<le>i. {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j \<psi>})"
    by(auto)
  have "fv (Formula.Since \<phi> I \<psi>) = fv \<psi>"
    using Since.hyps(1) by (simp add: Un_absorb1)
  then have "{v. pwf_tuple n (fv (Formula.Since \<phi> I \<psi>)) v \<and> Formula.sat \<sigma> V (map the v) i (Formula.Since \<phi> I \<psi>)}
    \<subseteq> (\<Union> j\<le>i. {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j \<psi>})"
    by auto
  from this fin show ?case
    by (rule finite_subset)
next
  case (Not_Since \<phi> I \<psi>)
  then have "\<forall> j. finite {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j \<psi>}"
    by(simp)
  then have fin: "finite (\<Union> j\<le>i. {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j \<psi>})"
    by(auto)
  have "fv (Formula.Since (Formula.Neg \<phi>) I \<psi>) = fv \<psi>"
    using Not_Since.hyps(1) by (simp add: Un_absorb1)
  then have "{v. pwf_tuple n (fv (Formula.Since (Formula.Neg \<phi>) I \<psi>)) v
      \<and> Formula.sat \<sigma> V (map the v) i (Formula.Since (Formula.Neg \<phi>) I \<psi>)}
    \<subseteq> (\<Union> j\<le>i. {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j \<psi>})"
    by auto
  from this fin show ?case
    by (rule finite_subset)
next
  case (Until \<phi> I \<psi>)
  from Until.prems(1) obtain m where m: "\<not> memR I m"
    by (auto simp: bounded_memR)
  obtain j where j: "m + \<tau> \<sigma> i \<le> \<tau> \<sigma> j"
    using ex_le_\<tau> by blast
  have j2_le: "j2 \<le> j" if "memR I (\<tau> \<sigma> j2 - \<tau> \<sigma> i)" for j2
  proof (rule ccontr)
    assume "\<not> j2 \<le> j"
    then have "\<tau> \<sigma> j \<le> \<tau> \<sigma> j2"
      by (intro \<tau>_mono) simp
    with j have "m \<le> \<tau> \<sigma> j2 - \<tau> \<sigma> i"
      by linarith
    with that m show False
      using memR_antimono by blast
  qed
  from Until have "\<forall> j. finite {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j \<psi>}"
    by(simp)
  then have fin: "finite (\<Union> j'\<le>j. {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j' \<psi>})"
    by(auto)
  have "fv (Formula.Until \<phi> I \<psi>) = fv \<psi>"
    using Until.hyps(1) by (simp add: Un_absorb1)
  then have "{v. pwf_tuple n (fv (Formula.Until \<phi> I \<psi>)) v \<and> Formula.sat \<sigma> V (map the v) i (Formula.Until \<phi> I \<psi>)}
    \<subseteq> (\<Union> j'\<le>j. {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j' \<psi>})"
    using j2_le by auto
  from this fin show ?case
    by (rule finite_subset)
next
  case (Not_Until \<phi> I \<psi>)
  from Not_Until.prems(1) obtain m where m: "\<not> memR I m"
    by (auto simp: bounded_memR)
  obtain j where j: "m + \<tau> \<sigma> i \<le> \<tau> \<sigma> j"
    using ex_le_\<tau> by blast
  have j2_le: "j2 \<le> j" if "memR I (\<tau> \<sigma> j2 - \<tau> \<sigma> i)" for j2
  proof (rule ccontr)
    assume "\<not> j2 \<le> j"
    then have "\<tau> \<sigma> j \<le> \<tau> \<sigma> j2"
      by (intro \<tau>_mono) simp
    with j have "m \<le> \<tau> \<sigma> j2 - \<tau> \<sigma> i"
      by linarith
    with that m show False
      using memR_antimono by blast
  qed
  from Not_Until have "\<forall> j. finite {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j \<psi>}"
    by(simp)
  then have fin: "finite (\<Union> j'\<le>j. {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j' \<psi>})"
    by(auto)
  have "fv (Formula.Until (Formula.Neg \<phi>) I \<psi>) = fv \<psi>"
    using Not_Until.hyps(1) by (simp add: Un_absorb1)
  then have "{v. pwf_tuple n (fv (Formula.Until (Formula.Neg \<phi>) I \<psi>)) v
      \<and> Formula.sat \<sigma> V (map the v) i (Formula.Until (Formula.Neg \<phi>) I \<psi>)}
    \<subseteq> (\<Union> j'\<le>j. {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) j' \<psi>})"
    using j2_le by auto
  from this fin show ?case
    by (rule finite_subset)
next
  case (Trigger \<phi> I \<psi>)
  let ?sats = "{v. pwf_tuple n (FV (\<phi> \<^bold>T I \<psi>)) v \<and> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile>\<^sub>M \<phi> \<^bold>T I \<psi>}"
  have "finite (unit_ptable n)"
    by (auto simp: unit_ptable_def)
  have psi_prptys: "Safety.future_bounded \<psi>" "Formula.nfv \<psi> \<le> n"
    using Trigger.prems
    by (auto simp: Formula.nfv_def)
  have phi_prptys: "Safety.future_bounded \<phi>" "Formula.nfv \<phi> \<le> n"
    using Trigger.prems
    by (auto simp: Formula.nfv_def)
  hence "finite {v. pwf_tuple n (FV \<psi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<psi>}" 
    and "finite {v. pwf_tuple n (FV \<phi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<phi>}" 
    for j
    using Trigger.hyps(6)[OF phi_prptys Trigger.prems(3,4)]
    Trigger.hyps(7)[OF psi_prptys Trigger.prems(3,4)]
    by auto
  hence "finite ((\<Union>j\<le>i. {v. pwf_tuple n (FV \<psi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<psi>}) \<union> 
    (\<Union>j\<le>i. {v. pwf_tuple n (FV \<phi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<phi>}))" (is "finite ?bigU")
    by auto
  have False
    using Trigger(1) .
  thus ?case
    by blast
next
  case (Trigger_0 \<phi> I \<psi>)
  have psi_prptys: "Safety.future_bounded \<psi>" "Formula.nfv \<psi> \<le> n"
    using Trigger_0.prems
    by (auto simp: Formula.nfv_def)
  hence "finite {v. pwf_tuple n (FV \<psi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<psi>}" for j
    using Trigger_0.hyps(5)[OF psi_prptys Trigger_0.prems(3,4)]
    by force
  hence "finite (\<Union>j\<le>i. {v. pwf_tuple n (FV \<psi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<psi>})"
    by auto
  moreover have "{v. pwf_tuple n (FV (\<phi> \<^bold>T I \<psi>)) v \<and> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile>\<^sub>M \<phi> \<^bold>T I \<psi>}
    \<subseteq> (\<Union>j\<le>i. {v. pwf_tuple n (FV \<psi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<psi>})"
    using Trigger_0.hyps
    by (auto simp add: Un_absorb1)
  ultimately show ?case 
    by (elim finite_subset[rotated])
next
  case (Release \<phi> I \<psi>)
  let ?sats = "{v. pwf_tuple n (FV (\<phi> \<^bold>R I \<psi>)) v \<and> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile>\<^sub>M \<phi> \<^bold>R I \<psi>}"
  have "finite (unit_ptable n)"
    by (auto simp: unit_ptable_def)
  have psi_prptys: "Safety.future_bounded \<psi>" "Formula.nfv \<psi> \<le> n"
    using Release.prems
    by (auto simp: Formula.nfv_def)
  have phi_prptys: "Safety.future_bounded \<phi>" "Formula.nfv \<phi> \<le> n"
    using Release.prems
    by (auto simp: Formula.nfv_def)
  hence "finite {v. pwf_tuple n (FV \<psi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<psi>}" 
    and "finite {v. pwf_tuple n (FV \<phi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<phi>}" 
    for j
    using Release.hyps(6)[OF phi_prptys Release.prems(3,4)]
    Release.hyps(7)[OF psi_prptys Release.prems(3,4)]
    by auto
  hence "finite ((\<Union>j\<le>i. {v. pwf_tuple n (FV \<psi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<psi>}) \<union> 
    (\<Union>j\<le>i. {v. pwf_tuple n (FV \<phi>) v \<and> \<langle>\<sigma>, V, v, j\<rangle> \<Turnstile>\<^sub>M \<phi>}))" (is "finite ?bigU")
    by auto
  have False
    using Release(1) .
  thus ?case
    by blast
next
  case (Release_0 \<phi> I \<psi>)
  from Release_0 have fin: "finite {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) i \<psi>}"
    by (simp add: Formula.nfv_def)
  have "fv (Formula.Release \<phi> I \<psi>) = fv \<psi>"
    using Release_0.hyps(4) by (simp add: Un_absorb1)
  then have "{v. pwf_tuple n (fv (Formula.Release \<phi> I \<psi>)) v \<and> Formula.sat \<sigma> V (map the v) i (Formula.Release \<phi> I \<psi>)}
    \<subseteq> {v. pwf_tuple n (fv \<psi>) v \<and> Formula.sat \<sigma> V (map the v) i \<psi>}"
    using Release_0.hyps(1) by auto
  from this fin show ?case
    by (rule finite_subset)
next
  case (MatchP I r)
  have IH: "finite {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) k \<phi>}"
    if "\<phi> \<in> safe_atms r" for k \<phi>
  proof -
    from that obtain \<psi> where \<psi>: "\<psi> \<in> Regex.atms r"
      and \<phi>\<psi>: "\<phi> \<in> (if safe_formula \<psi> then {\<psi>} else case \<psi> of Formula.Neg \<phi>' \<Rightarrow> {\<phi>'} | _ \<Rightarrow> {})"
      unfolding safe_atms_def by blast
    from \<phi>\<psi> have "\<phi> = \<psi> \<or> \<psi> = Formula.Neg \<phi>"
      by (cases \<psi> rule: Formula.formula.exhaust) (simp_all split: if_splits)
    then have fv: "fv \<phi> = fv \<psi>" and fb: "Safety.future_bounded \<phi> = Safety.future_bounded \<psi>"
      by auto
    from MatchP.prems(1) \<psi> fb have "Safety.future_bounded \<phi>"
      by (simp add: regex.pred_set)
    moreover have "Formula.nfv \<phi> \<le> n"
    proof -
      have "\<forall>x\<in>fv \<phi>. x < n"
        using fvi_less_nfv_regex[of r] MatchP.prems(2) \<psi> fv by (fastforce simp: fv_regex_alt)
      then show ?thesis
        by (simp add: Formula.nfv_def Suc_le_eq)
    qed
    ultimately show ?thesis
      using MatchP.prems(3,4) by (intro MatchP.hyps(2)[rule_format, OF that]) simp_all
  qed
  from MatchP(3-) show ?case
    by (intro finite_subset[OF _ safe_regex_Past_finite[OF MatchP(1) IH, of i]]) auto
next
  case (MatchF I r)
  from MatchF.prems(1) obtain m where m: "\<not> memR I m"
    by (auto simp: bounded_memR)
  obtain j where j: "m + \<tau> \<sigma> i \<le> \<tau> \<sigma> j"
    using ex_le_\<tau> by blast
  have j2_le: "j2 \<le> j" if "memR I (\<tau> \<sigma> j2 - \<tau> \<sigma> i)" for j2
  proof (rule ccontr)
    assume "\<not> j2 \<le> j"
    then have "\<tau> \<sigma> j \<le> \<tau> \<sigma> j2"
      by (intro \<tau>_mono) simp
    with j have "m \<le> \<tau> \<sigma> j2 - \<tau> \<sigma> i"
      by linarith
    with that m show False
      using memR_antimono by blast
  qed
  have IH: "finite {v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) k \<phi>}"
    if "\<phi> \<in> safe_atms r" for k \<phi>
  proof -
    from that obtain \<psi> where \<psi>: "\<psi> \<in> Regex.atms r"
      and \<phi>\<psi>: "\<phi> \<in> (if safe_formula \<psi> then {\<psi>} else case \<psi> of Formula.Neg \<phi>' \<Rightarrow> {\<phi>'} | _ \<Rightarrow> {})"
      unfolding safe_atms_def by blast
    from \<phi>\<psi> have "\<phi> = \<psi> \<or> \<psi> = Formula.Neg \<phi>"
      by (cases \<psi> rule: Formula.formula.exhaust) (simp_all split: if_splits)
    then have fv: "fv \<phi> = fv \<psi>" and fb: "Safety.future_bounded \<phi> = Safety.future_bounded \<psi>"
      by auto
    from MatchF.prems(1) \<psi> fb have "Safety.future_bounded \<phi>"
      by (simp add: regex.pred_set)
    moreover have "Formula.nfv \<phi> \<le> n"
    proof -
      have "\<forall>x\<in>fv \<phi>. x < n"
        using fvi_less_nfv_regex[of r] MatchF.prems(2) \<psi> fv by (fastforce simp: fv_regex_alt)
      then show ?thesis
        by (simp add: Formula.nfv_def Suc_le_eq)
    qed
    ultimately show ?thesis
      using MatchF.prems(3,4) by (intro MatchF.hyps(2)[rule_format, OF that]) simp_all
  qed
  from MatchF(3-) show ?case
    using j2_le by (intro finite_subset[OF _ safe_regex_Future_finite[OF MatchF(1) IH, of i j]]) auto
next
  case (TP t)
  then show ?case
    unfolding Formula.is_Var_def Formula.is_Const_def Formula.nfv_def 
    by (auto simp add: pwf_tuple_empty_iff Collect_singleton_tuple_eq_image[where P="\<lambda>x. x = _"])
next
  case (TS t)
  then show ?case
    unfolding Formula.is_Var_def Formula.is_Const_def Formula.nfv_def
    by (auto simp add: pwf_tuple_empty_iff Collect_singleton_tuple_eq_image[where P="\<lambda>x. x = _"])
qed

subsection \<open>Finiteness for the monitor's tuples\<close>

lemma safe_formula_finite_dense:
  assumes "safe_formula \<phi>" "Safety.future_bounded \<phi>" "n \<ge> Formula.nfv \<phi>" "\<forall>i. finite (\<Gamma> \<sigma> i)"
    "\<forall>pn\<in>dom V. \<forall>i. finite {v. length v = snd pn \<and> the (V pn) v i}"
    and cs: "distinct cs" "set cs = fv \<phi>"
  shows "finite {v. wf_tuple cs v \<and> Formula.sat \<sigma> V (val n cs v) i \<phi>}"
    (is "finite ?D")
proof -
  let ?P = "{v. pwf_tuple n (fv \<phi>) v \<and> Formula.sat \<sigma> V (map the v) i \<phi>}"
  let ?p = "\<lambda>v. map (\<lambda>x. if x \<in> set cs then Some (tup_get cs v x) else None) [0..<n]"
  have lt: "x < n" if "x \<in> set cs" for x
    using that assms(3) cs(2) fvi_less_nfv[of \<phi>] by fastforce
  have "?p v \<in> ?P" if "v \<in> ?D" for v
  proof -
    have "pwf_tuple n (fv \<phi>) (?p v)"
      using cs(2) by (auto simp: pwf_tuple_def)
    moreover have "Formula.sat \<sigma> V (map the (?p v)) i \<phi> \<longleftrightarrow> Formula.sat \<sigma> V (val n cs v) i \<phi>"
      by (rule sat_fv_cong) (use cs(2) lt in auto)
    ultimately show ?thesis
      using that by simp
  qed
  moreover have "inj_on ?p ?D"
  proof (rule inj_onI)
    fix v w
    assume v: "v \<in> ?D" and w: "w \<in> ?D" and eq: "?p v = ?p w"
    have "tup_get cs v c = tup_get cs w c" if "c \<in> set cs" for c
      using arg_cong[OF eq, of "\<lambda>u. u ! c"] lt[OF that] that by simp
    with v w cs(1) show "v = w"
      by (auto intro: wf_tuple_cong)
  qed
  ultimately show ?thesis
    using inj_on_finite[of ?p ?D ?P] safe_formula_finite[OF assms(1-5)] by blast
qed

unbundle MFODL_no_notation


(*<*)
end
(*>*)
