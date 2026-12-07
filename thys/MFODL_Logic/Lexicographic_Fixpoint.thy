theory Lexicographic_Fixpoint
  imports Main
begin

section \<open>Fixpoints on lexicographically ordered traces\<close>

text \<open>Based on A. Charalambidis, G. Chatziagapis and P. Rondogiannis, "A Fixed Point Theorem on
Lexicographic Lattice Structures", LICS 2020.\<close>


subsection \<open>Lexicographic lattice structures for traces\<close>

text \<open>We consider a specific family of lexicographic lattice structures over infinite traces.
The structures are characterized by a weak ordering consistent with the usual order on the
natural numbers. This compatibility condition ensures that least fixpoints of stratified monotonic
functions (defined later) are independent of the lattice structure with respect to which "least" and
"monotonic" are determined.\<close>

locale lex_structure = preordering R R'
  for R R' :: \<open>nat \<Rightarrow> nat \<Rightarrow> bool\<close>
  +
  assumes le_imp_R: \<open>i \<le> j \<Longrightarrow> R i j\<close>
begin

text \<open>Intuitively, @{term \<open>R' i j\<close>} means that @{term i} is part of a strictly lower stratum than
@{term j}. Two time-points that are equivalent with respect to @{term R} are in the same stratum.\<close>

lemma R_iff_not_R': \<open>R i j \<longleftrightarrow> \<not> R' j i\<close>
  by (metis le_imp_R nat_le_linear strict_iff_not)

lemma R'_imp_less: \<open>R' i j \<Longrightarrow> i < j\<close>
  using R_iff_not_R' le_imp_R not_le_imp_less by blast

lemma R_cases[case_names less equiv greater]:
  assumes less: \<open>R' i j \<Longrightarrow> P\<close> and equiv: \<open>R i j \<Longrightarrow> R j i \<Longrightarrow> P\<close> and greater: \<open>R' j i \<Longrightarrow> P\<close>
  shows P
  using R_iff_not_R' assms by blast

definition lless :: \<open>(nat \<Rightarrow> 'a::complete_lattice) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> bool\<close> where
  \<open>lless x y \<longleftrightarrow> (\<exists>i. (\<forall>j. R' j i \<longrightarrow> x j = y j) \<and> (\<forall>j. R i j \<longrightarrow> R j i \<longrightarrow> x j \<le> y j) \<and> x i < y i)\<close>

lemma llessI: \<open>x i < y i \<Longrightarrow> (\<And>j. R' j i \<Longrightarrow> x j = y j) \<Longrightarrow>
  (\<And>j. R i j \<Longrightarrow> R j i \<Longrightarrow> x j \<le> y j) \<Longrightarrow> lless x y\<close>
  unfolding lless_def by blast

lemma llessE: \<open>lless x y \<Longrightarrow>
  (\<And>i. \<forall>j. R' j i \<longrightarrow> x j = y j \<Longrightarrow> \<forall>j. R i j \<longrightarrow> R j i \<longrightarrow> x j \<le> y j \<Longrightarrow> x i < y i \<Longrightarrow> P) \<Longrightarrow> P\<close>
  unfolding lless_def by blast

lemma lless_irrefl: \<open>\<not> lless x x\<close>
  unfolding lless_def by blast

lemma lless_asym: \<open>lless x y \<Longrightarrow> \<not> lless y x\<close>
  by (metis R_cases leD lless_def nless_le)

lemma lless_trans: \<open>lless x y \<Longrightarrow> lless y z \<Longrightarrow> lless x z\<close>
proof (elim llessE, goal_cases)
  case (1 i i')
  then show ?case
  proof (cases i i' rule: R_cases)
    case less
    show ?thesis
    proof (rule llessI[where i=i])
      show \<open>x i < z i\<close>
        using 1 less by auto
    next
      fix j assume \<open>R' j i\<close>
      then show \<open>x j = z j\<close>
        using 1 less by (metis strict_trans)
    next
      fix j assume \<open>R i j\<close> \<open>R j i\<close>
      then show \<open>x j \<le> z j\<close>
        using 1 less by (metis strict_trans1)
    qed
  next
    case equiv
    show ?thesis
    proof (rule llessI[where i=i])
      show \<open>x i < z i\<close>
        using 1 equiv by auto
    next
      fix j assume \<open>R' j i\<close>
      then show \<open>x j = z j\<close>
        using 1 equiv by (metis strict_trans2)
    next
      fix j assume \<open>R i j\<close> \<open>R j i\<close>
      then show \<open>x j \<le> z j\<close>
        using 1 equiv by (meson local.trans order_trans)
    qed
  next
    case greater
    show ?thesis
    proof (rule llessI[where i=i'])
      show \<open>x i' < z i'\<close>
        using 1 greater by auto
    next
      fix j assume \<open>R' j i'\<close>
      then show \<open>x j = z j\<close>
        using 1 greater by (metis strict_trans)
    next
      fix j assume \<open>R i' j\<close> \<open>R j i'\<close>
      then show \<open>x j \<le> z j\<close>
        using 1 greater by (metis strict_trans1)
    qed
  qed
qed

definition lle :: \<open>(nat \<Rightarrow> 'a::complete_lattice) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> bool\<close> where
  \<open>lle x y \<longleftrightarrow> lless x y \<or> x = y\<close>

lemma lleI_lless: \<open>(x \<noteq> y \<Longrightarrow> lless x y) \<Longrightarrow> lle x y\<close>
  unfolding lle_def by blast

lemma lleI:
  assumes \<open>\<And>i. (\<And>j. R' j i \<Longrightarrow> x j = y j) \<Longrightarrow> x i \<le> y i\<close>
  shows \<open>lle x y\<close>
proof (rule lleI_lless)
  define k where \<open>k = (LEAST k. x k \<noteq> y k)\<close>
  assume \<open>x \<noteq> y\<close>
  then have \<open>x k \<noteq> y k\<close>
    unfolding k_def by (blast intro!: LeastI_ex[of \<open>\<lambda>k. x k \<noteq> y k\<close>])
  moreover have \<open>\<forall>j<k. x j = y j\<close>
    unfolding k_def by (blast dest!: not_less_Least)
  then have \<open>\<forall>j. R' j k \<longrightarrow> x j = y j\<close>
    by (meson le_imp_R not_le_imp_less strict_iff_not)
  moreover have \<open>\<forall>j. R j k \<longrightarrow> R k j \<longrightarrow> x j \<le> y j\<close>
    using assms calculation strict_trans2 by blast
  moreover have \<open>x k < y k\<close>
    using assms calculation order_le_neq_trans by blast
  ultimately show \<open>lless x y\<close>
    by (auto intro!: llessI[where i=k])
qed

lemma lleD:
  assumes \<open>lle x y\<close> and \<open>\<And>j. R' j i \<Longrightarrow> x j = y j\<close>
  shows \<open>x i \<le> y i\<close>
  using assms(1) unfolding lle_def
proof (elim disjE llessE)
  fix k
  assume *: \<open>\<forall>j. R' j k \<longrightarrow> x j = y j\<close> \<open>\<forall>j. R k j \<longrightarrow> R j k \<longrightarrow> x j \<le> y j\<close> \<open>x k < y k\<close>
  consider (below) \<open>R' i k\<close> | (equiv) \<open>R k i\<close> \<open>R i k\<close> | (above) \<open>R' k i\<close>
    by (meson le_imp_R nle_le strict_iff_not)
  then show ?thesis
    using assms * by cases auto
qed simp

sublocale trace_order: ordering lle lless
  by (auto simp add: lle_def lless_irrefl intro!: ordering_strictI dest: lless_asym lless_trans)


function linf :: \<open>(nat \<Rightarrow> 'a::complete_lattice) set \<Rightarrow> (nat \<Rightarrow> 'a)\<close> where
  \<open>linf A i = (INF x\<in>{x \<in> A. \<forall>j. R' j i \<longrightarrow> x j = linf A j}. x i)\<close>
  by pat_completeness auto
termination
  by (relation \<open>measure snd\<close>) (auto simp add: R'_imp_less)

declare linf.simps[simp del]

lemma linf_lower:
  assumes \<open>x \<in> A\<close>
  shows \<open>lle (linf A) x\<close>
proof (rule lleI)
  fix i
  assume \<open>\<And>j. R' j i \<Longrightarrow> linf A j = x j\<close>
  then show \<open>linf A i \<le> x i\<close>
    using assms by (subst linf.simps) (auto intro!: Inf_lower)
qed

lemma linf_greatest:
  assumes \<open>\<And>x. x \<in> A \<Longrightarrow> lle z x\<close>
  shows \<open>lle z (linf A)\<close>
proof (rule lleI)
  fix i
  assume eq_upto: \<open>\<And>j. R' j i \<Longrightarrow> z j = linf A j\<close>
  show \<open>z i \<le> linf A i\<close>
  proof (subst linf.simps, clarsimp intro!: Inf_greatest)
    fix x
    assume \<open>\<forall>j. R' j i \<longrightarrow> x j = linf A j\<close>
    then have \<open>\<forall>j. R' j i \<longrightarrow> z j = x j\<close>
      using eq_upto by auto
    moreover assume \<open>x \<in> A\<close>
    then have \<open>lle z x\<close>
      using assms by blast
    ultimately show \<open>z i \<le> x i\<close>
      by (blast dest!: lleD)
  qed
qed


definition is_least_fixpoint :: \<open>((nat \<Rightarrow> 'a::complete_lattice) \<Rightarrow> (nat \<Rightarrow> 'a)) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> bool\<close> where
  \<open>is_least_fixpoint f x \<longleftrightarrow> f x = x \<and> (\<forall>y. f y = y \<longrightarrow> lle x y)\<close>

lemma least_fixpoint_unique: \<open>is_least_fixpoint f x \<Longrightarrow> is_least_fixpoint f y \<Longrightarrow> x = y\<close>
  unfolding is_least_fixpoint_def by (simp add: trace_order.antisym)

definition has_least_fixpoint :: \<open>((nat \<Rightarrow> 'a::complete_lattice) \<Rightarrow> (nat \<Rightarrow> 'a)) \<Rightarrow> bool\<close> where
  \<open>has_least_fixpoint f \<longleftrightarrow> (\<exists>x. is_least_fixpoint f x)\<close>

lemma has_least_fixpoint_Ex1: \<open>has_least_fixpoint f \<longleftrightarrow> (\<exists>!x. is_least_fixpoint f x)\<close>
  unfolding has_least_fixpoint_def using least_fixpoint_unique by blast

definition llfp :: \<open>((nat \<Rightarrow> 'a::complete_lattice) \<Rightarrow> (nat \<Rightarrow> 'a)) \<Rightarrow> nat \<Rightarrow> 'a\<close> where
  \<open>llfp f = (THE x. is_least_fixpoint f x)\<close>

lemma llfp_fixpoint: \<open>has_least_fixpoint f \<Longrightarrow> f (llfp f) = llfp f\<close>
  unfolding has_least_fixpoint_def llfp_def
  by (metis is_least_fixpoint_def least_fixpoint_unique theI')

lemma llfp_least: \<open>has_least_fixpoint f \<Longrightarrow> f x = x \<Longrightarrow> lle (llfp f) x\<close>
  unfolding has_least_fixpoint_def llfp_def
  by (metis is_least_fixpoint_def least_fixpoint_unique theI')

end \<comment> \<open>\<^locale>\<open>lex_structure\<close>\<close>


subsection \<open>Stratified monotonic functions\<close>

locale stratified_mono = lex_structure +
  fixes f :: \<open>(nat \<Rightarrow> 'a::complete_lattice) \<Rightarrow> (nat \<Rightarrow> 'a)\<close>
  assumes
    stratified_mono_f: \<open>(\<And>j. R' j i \<Longrightarrow> x j = y j) \<Longrightarrow> (\<And>j. R i j \<Longrightarrow> R j i \<Longrightarrow> x j \<le> y j) \<Longrightarrow>
      f x i \<le> f y i\<close>
begin

function llfp_stepwise :: \<open>((nat \<Rightarrow> 'a::complete_lattice) \<Rightarrow> (nat \<Rightarrow> 'a)) \<Rightarrow> nat \<Rightarrow> 'a\<close> where
  \<open>llfp_stepwise g i = lfp (\<lambda>x j. if R j i
    then g (\<lambda>k. if R' k i then llfp_stepwise g k else x k) j
    else bot) i\<close>
  by pat_completeness auto
termination
  using le_imp_R
  by (relation \<open>measure snd\<close>) (auto simp add: R'_imp_less)

declare llfp_stepwise.simps[simp del]

definition llfp_step :: \<open>nat \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a\<close> where
  \<open>llfp_step i x j = (if R j i then f (\<lambda>k. if R' k i then llfp_stepwise f k else x k) j else bot)\<close>

lemma llfp_stepwise_alt: \<open>llfp_stepwise f i = lfp (llfp_step i) i\<close>
  unfolding llfp_step_def by (subst llfp_stepwise.simps) simp

lemma llfp_step_R_cong: \<open>R i j \<Longrightarrow> R j i \<Longrightarrow> llfp_step i = llfp_step j\<close>
  unfolding llfp_step_def
  by (intro ext if_cong) (meson local.trans strict_trans2)+

lemma mono_llfp_step: \<open>mono (llfp_step i)\<close>
  unfolding llfp_step_def
  by (fastforce simp add: le_funD intro!: monoI le_funI stratified_mono_f dest: strict_trans2)

lemma llfp_stepwise_prefixpoint: \<open>lle (f (llfp_stepwise f)) (llfp_stepwise f)\<close>
proof (rule lleI)
  fix i
  have \<open>f (\<lambda>i. lfp (llfp_step i) i) i \<le>
      f (\<lambda>k. if R' k i then lfp (llfp_step k) k else lfp (llfp_step i) k) i\<close>
    by (auto simp add: llfp_step_R_cong[of i _] intro!: stratified_mono_f)
  then show \<open>f (llfp_stepwise f) i \<le> llfp_stepwise f i\<close>
    unfolding llfp_stepwise_alt
    by (subst (2) lfp_unfold[OF mono_llfp_step])
      (simp add: llfp_step_def llfp_stepwise_alt local.refl cong: if_cong)
qed

lemma llfp_stepwise_least_prefixpoint:
  assumes \<open>lle (f x) x\<close>
  shows \<open>lle (llfp_stepwise f) x\<close>
proof (rule lleI)
  fix i
  assume eq_upto: \<open>\<And>j. R' j i \<Longrightarrow> llfp_stepwise f j = x j\<close>
  {
    fix j
    assume \<open>R j i\<close>
    then have \<open>f (\<lambda>k. if R' k i then llfp_stepwise f k else inf (lfp (llfp_step i)) x k) j \<le> f x j\<close>
      by (auto simp add: eq_upto intro!: stratified_mono_f intro: strict_trans2)
    also have \<open>f x j \<le> x j\<close>
    proof (cases \<open>f x j = x j\<close>)
      case True
      then show ?thesis by simp
    next
      case False
      define j0 where \<open>j0 = (LEAST j. R j i \<and> f x j \<noteq> x j)\<close>
      have \<open>R j0 i\<close> and \<open>f x j0 \<noteq> x j0\<close>
        unfolding j0_def using LeastI_ex[of \<open>\<lambda>j. R j i \<and> f x j \<noteq> x j\<close>] False \<open>R j i\<close> by blast+
      then have \<open>\<And>j. j < j0 \<Longrightarrow> f x j = x j\<close>
        unfolding j0_def
        by (metis (mono_tags, lifting) le_imp_R less_or_eq_imp_le local.trans not_less_Least)
      then have *: \<open>\<And>j. R j j0 \<Longrightarrow> R j0 j \<Longrightarrow> f x j \<le> x j\<close>
        using R'_imp_less assms lleD strict_trans2 by blast
      have **: \<open>\<And>j. R' j j0 \<Longrightarrow> llfp_stepwise f j = x j\<close>
        using \<open>R j0 i\<close> eq_upto strict_trans2 by blast
      have \<open>R j0 j\<close>
        unfolding j0_def using False \<open>R j i\<close> by (simp add: Least_le le_imp_R)
      moreover have False if \<open>R' j0 i\<close>
      proof -
        have ***: \<open>\<And>j. R j j0 \<Longrightarrow> R j0 j \<Longrightarrow> lfp (llfp_step j0) j = x j\<close>
          by (metis R_iff_not_R' eq_upto llfp_step_R_cong llfp_stepwise_alt strict_trans2 that)
        have \<open>llfp_stepwise f j0 = x j0\<close>
          using eq_upto[OF that] .
        then have \<open>f (\<lambda>k. if R' k j0 then llfp_stepwise f k else lfp (llfp_step j0) k) j0 = x j0\<close>
          (is \<open>?L = _\<close>)
          unfolding llfp_stepwise_alt
          by (subst (asm) lfp_unfold[OF mono_llfp_step])
            (simp add: llfp_stepwise_alt llfp_step_def local.refl cong: if_cong)
        moreover have \<open>?L \<le> f x j0\<close>
          by (auto simp add: ** *** R_iff_not_R' intro!: stratified_mono_f)
        moreover have \<open>f x j0 \<le> ?L\<close>
          by (auto simp add: ** *** R_iff_not_R' intro!: stratified_mono_f)
        ultimately show False
          using \<open>f x j0 \<noteq> x j0\<close> by simp
      qed
      then have \<open>R j j0\<close>
        using R_iff_not_R' \<open>R j i\<close> local.trans by blast
      ultimately show ?thesis
        using * by blast
    qed
    finally have \<open>f (\<lambda>k. if R' k i then llfp_stepwise f k else inf (lfp (llfp_step i)) x k) j \<le> x j\<close> .
  }
  then have \<open>llfp_step i (inf (lfp (llfp_step i)) x) j \<le> x j\<close> for j
    by (subst llfp_step_def) simp
  then have \<open>lfp (llfp_step i) \<le> x\<close>
    by (intro lfp_induct[OF mono_llfp_step] le_funI)
  then show \<open>llfp_stepwise f i \<le> x i\<close>
    unfolding llfp_stepwise_alt
    by (rule le_funD)
qed

lemma llfp_stepwise_eq_linf: \<open>llfp_stepwise f = linf {x. lle (f x) x}\<close>
  unfolding llfp_def
  by (blast intro: trace_order.antisym linf_greatest llfp_stepwise_least_prefixpoint
      linf_lower llfp_stepwise_prefixpoint)

lemma llfp_stepwise_postfixpoint: \<open>lle (llfp_stepwise f) (f (llfp_stepwise f))\<close>
proof (rule lleI)
  fix i
  {
    fix j
    assume \<open>R j i\<close>
    have \<open>f (\<lambda>k. if R' k i then llfp_stepwise f k else inf (lfp (llfp_step i)) (f (llfp_stepwise f)) k) j
         \<le> f (llfp_stepwise f) j\<close> (is \<open>f ?L j \<le> _\<close>)
    proof (rule stratified_mono_f)
      fix k
      assume \<open>R' k j\<close>
      then show \<open>?L k = llfp_stepwise f k\<close>
        by (meson \<open>R j i\<close> strict_trans2)
    next
      fix k
      assume \<open>R k j\<close>
      then have \<open>\<not> R' k i \<Longrightarrow> inf (lfp (llfp_step i) k) (f (llfp_stepwise f) k) \<le> llfp_stepwise f k\<close>
        by (metis R_iff_not_R' \<open>R j i\<close> inf_le1 llfp_step_R_cong llfp_stepwise_alt strict_trans2)
      then show \<open>?L k \<le> llfp_stepwise f k\<close>
        by simp
    qed
  }
  then have \<open>lfp (llfp_step i) \<le> f (llfp_stepwise f)\<close>
    by (intro lfp_induct[OF mono_llfp_step] le_funI) (simp add: llfp_step_def)
  then show \<open>llfp_stepwise f i \<le> f (llfp_stepwise f) i\<close>
    unfolding llfp_stepwise_alt by (rule le_funD)
qed

lemma llfp_stepwise_is_least_fixpoint: \<open>is_least_fixpoint f (llfp_stepwise f)\<close>
  unfolding is_least_fixpoint_def
  by (simp add: llfp_stepwise_least_prefixpoint llfp_stepwise_postfixpoint llfp_stepwise_prefixpoint
      trace_order.antisym trace_order.refl)

lemma f_has_least_fixpoint: \<open>has_least_fixpoint f\<close>
  unfolding has_least_fixpoint_def using llfp_stepwise_is_least_fixpoint by blast

lemma llfp_eq_stepwise: \<open>llfp f = llfp_stepwise f\<close>
  by (meson f_has_least_fixpoint is_least_fixpoint_def llfp_fixpoint llfp_least
      llfp_stepwise_is_least_fixpoint trace_order.antisym)

end \<comment> \<open>\<^locale>\<open>stratified_mono\<close>\<close>


subsection \<open>Special cases\<close>

interpretation weakest_lex_structure: lex_structure \<open>(\<le>)\<close> \<open>(<)\<close>
  by unfold_locales simp

lemma (in lex_structure) lle_stronger: \<open>lle x y \<Longrightarrow> weakest_lex_structure.lle x y\<close>
  by (simp add: R'_imp_less lleD weakest_lex_structure.lleI)

lemma (in lex_structure) has_least_fixpoint_consistent:
  \<open>has_least_fixpoint f \<Longrightarrow> weakest_lex_structure.has_least_fixpoint f\<close>
  by (metis lex_structure.has_least_fixpoint_def lex_structure.llfp_fixpoint lex_structure_axioms
      lle_stronger llfp_least weakest_lex_structure.is_least_fixpoint_def
      weakest_lex_structure.lex_structure_axioms)

lemma (in lex_structure) llfp_consistent:
  \<open>has_least_fixpoint f \<Longrightarrow> local.llfp f = weakest_lex_structure.llfp f\<close>
  by (meson has_least_fixpoint_consistent lex_structure.llfp_fixpoint lex_structure_axioms
      lle_stronger llfp_least ordering.antisym weakest_lex_structure.lex_structure_axioms
      weakest_lex_structure.llfp_least weakest_lex_structure.trace_order.ordering_axioms)

abbreviation \<open>has_llfp \<equiv> weakest_lex_structure.has_least_fixpoint\<close>
abbreviation \<open>llfp \<equiv> weakest_lex_structure.llfp\<close>

lemma stratified_mono_weakestI:
  assumes \<open>\<And>x y i. (\<And>j. j < i \<Longrightarrow> x j = y j) \<Longrightarrow> x i \<le> y i \<Longrightarrow> f x i \<le> f y i\<close>
  shows \<open>stratified_mono (\<le>) (<) f\<close>
  by unfold_locales (blast intro!: assms)

lemma has_llfp_weakestI:
  assumes \<open>\<And>x y i. (\<And>j. j < i \<Longrightarrow> x j = y j) \<Longrightarrow> x i \<le> y i \<Longrightarrow> f x i \<le> f y i\<close>
  shows \<open>has_llfp f\<close>
  by (simp add: assms stratified_mono.f_has_least_fixpoint stratified_mono_weakestI)


interpretation strongest_lex_structure: lex_structure top bot
  by unfold_locales simp_all

lemma (in lex_structure) lle_weaker: \<open>strongest_lex_structure.lle x y \<Longrightarrow> lle x y\<close>
  by (meson bot2E lleI strongest_lex_structure.lleD)

lemma lless_strongest_iff_less: \<open>strongest_lex_structure.lless x y \<longleftrightarrow> x < y\<close>
  unfolding strongest_lex_structure.lless_def
  by (auto simp add: less_fun_def le_fun_def less_le_not_le)

lemma lle_strongest_iff_le: \<open>strongest_lex_structure.lle x y \<longleftrightarrow> x \<le> y\<close>
  unfolding strongest_lex_structure.lle_def lless_strongest_iff_less
  using nless_le by blast

lemma stratified_mono_strongest_iff: \<open>stratified_mono top bot f \<longleftrightarrow> mono f\<close>
proof
  assume \<open>stratified_mono top bot f\<close>
  then interpret stratified_mono top bot f .
  show \<open>mono f\<close>
    by (auto intro!: monoI le_funI stratified_mono_f dest: le_funD)
next
  assume \<open>mono f\<close>
  then show \<open>stratified_mono top bot f\<close>
    by unfold_locales (simp add: le_funD le_funI monoD)
qed

lemma has_llfp_strongestI: \<open>mono f \<Longrightarrow> has_llfp f\<close>
  using stratified_mono.f_has_least_fixpoint stratified_mono_strongest_iff
    strongest_lex_structure.has_least_fixpoint_consistent by blast

end
