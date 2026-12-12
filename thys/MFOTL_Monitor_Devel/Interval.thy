(*<*)
theory Interval
  imports 
    "HOL-Library.Extended_Nat" 
    "HOL-Library.Product_Lexorder"
begin
(*>*)

section \<open>Intervals\<close>

subsection \<open>Interval type\<close>

definition upclosed :: "(nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "upclosed mem = (\<forall>l m. mem l \<longrightarrow> l \<le> m \<longrightarrow> mem m)"

definition downclosed :: "(nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "downclosed mem = (\<forall>m r. mem r \<longrightarrow> m \<le> r \<longrightarrow> mem m)"

typedef \<I> = "{(memL, memR, bounded).
  (\<exists>m. memL m \<and> memR m) \<and> upclosed memL \<and> downclosed memR \<and> (bounded \<longleftrightarrow> (\<exists>m. \<not> memR m))}"
  by (intro exI[of _ "(\<lambda>_. True, \<lambda>_. True, False)"]) (auto simp: upclosed_def downclosed_def)

setup_lifting type_definition_\<I>

lift_definition memL :: "\<I> \<Rightarrow> nat \<Rightarrow> bool" is fst .
lift_definition memR :: "\<I> \<Rightarrow> nat \<Rightarrow> bool" is "fst o snd" .
lift_definition bounded :: "\<I> \<Rightarrow> bool" is "snd o snd" .
abbreviation mem :: "\<I> \<Rightarrow> nat \<Rightarrow> bool" where "mem \<I> n \<equiv> memL \<I> n \<and> memR \<I> n"

lemma memL_mono[elim]: "memL I l \<Longrightarrow> l \<le> m \<Longrightarrow> memL I m"
  by transfer (auto simp: upclosed_def)
lemma memR_antimono[elim]: "memR I r \<Longrightarrow> m \<le> r \<Longrightarrow> memR I m"
  by transfer (auto simp: downclosed_def)
lemma memR_zero[simp]: "memR I 0"
  by transfer (auto simp: downclosed_def)
lemma memR_nonzeroD: "\<not> memR I t \<Longrightarrow> t > 0"
  by (erule contrapos_np) simp

lemma bounded_memR: "bounded I \<longleftrightarrow> (\<exists>m. \<not> memR I m)"
  by transfer auto

lemma not_memL_imp_memR: "\<not> memL I t \<Longrightarrow> memR I t"
proof -
  assume "\<not> memL I t"
  then have memL: "\<forall>t'\<le>t. \<not>mem I t'" using memL_mono by auto
  have "(memL I, memR I, bounded I) \<in> {(memL, memR, bounded). (\<exists>m. memL m \<and> memR m) \<and> upclosed memL \<and> downclosed memR \<and> bounded = (\<exists>m. \<not> memR m)}"
    using Rep_\<I>[of I]
    by (simp add: bounded.rep_eq memL.rep_eq memR.rep_eq)
  then obtain t_ex where t_ex_props: "mem I t_ex"
    by auto
  {
    assume memR: "\<not>memR I t"
    {
      fix t'
      assume t'_leq_t: "t' \<ge> t"
      then have "\<not>memR I t'"
        using memR memR_antimono
        by auto
    }
    then have "\<forall>t'\<ge>t. \<not>mem I t'" by auto
    then have "\<forall>t'. \<not>mem I t'"
      using memL nat_le_linear
      by auto
    then have "False" using t_ex_props by auto
  }
  then show "memR I t" by auto
qed

lemma not_memR_imp_memL: "\<not> memR I t \<Longrightarrow> memL I t"
proof -
  assume "\<not> memR I t"
  then have memR: "\<forall>t'\<ge>t. \<not>memR I t'" using memR_antimono by auto
  have "(memL I, memR I, bounded I) \<in> {(memL, memR, bounded). (\<exists>m. memL m \<and> memR m) \<and> upclosed memL \<and> downclosed memR \<and> bounded = (\<exists>m. \<not> memR m)}"
    using Rep_\<I>[of I]
    by (simp add: bounded.rep_eq memL.rep_eq memR.rep_eq)
  then obtain t_ex where t_ex_props: "mem I t_ex"
    by auto
  {
    assume memL: "\<not>memL I t"
    {
      fix t'
      assume t'_leq_t: "t' \<le> t"
      then have "\<not>memL I t'"
        using memL memL_mono
        by auto
    }
    then have "\<forall>t'\<le>t. \<not>mem I t'" by auto
    then have "\<forall>t'. \<not>mem I t'"
      using memR nat_le_linear
      by auto
    then have "False" using t_ex_props by auto
  }
  then show "memL I t" by auto
qed

lemma mem_mt_and_memR_imp_mem:
  assumes "nt \<ge> mt"
  shows "(mem I (mt - t) \<and> memR I (nt - t)) = (mem I (mt - t) \<and> mem I (nt - t))"
  using assms by auto

lift_definition all :: \<I> is "(\<lambda>_. True, \<lambda>_. True, False)" by (auto simp: upclosed_def downclosed_def)
lemma interval_all: "mem all i"
  by transfer auto

subsection \<open>Interval constructors\<close>

lift_definition point :: "nat \<Rightarrow> \<I>" is "\<lambda>n. ((\<le>) n, (\<ge>) n, True)"
  by (auto simp: upclosed_def downclosed_def not_le)
lift_definition subtract :: "nat \<Rightarrow> \<I> \<Rightarrow> \<I>" is
  "\<lambda>n (memL, memR, b). (\<lambda>i. memL (i + n), \<lambda>i. i = 0 \<or> memR (i + n), b)"
proof -
  fix n :: nat and I :: "(nat \<Rightarrow> bool) \<times> (nat \<Rightarrow> bool) \<times> bool"
  obtain L R b where I: "I = (L, R, b)"
    by (cases I)
  assume "I \<in> {(l, r, c). (\<exists>m. l m \<and> r m) \<and> upclosed l \<and> downclosed r \<and> (c = (\<exists>m. \<not> r m))}"
  then have ex: "\<exists>m. L m \<and> R m" and up: "upclosed L" and down: "downclosed R"
    and bounded_iff: "b = (\<exists>m. \<not> R m)"
    by (simp_all add: I)
  have "\<exists>m. L (m + n) \<and> (m = 0 \<or> R (m + n))"
  proof -
    from ex obtain m where "L m" "R m"
      by blast
    show ?thesis
    proof (cases "n \<le> m")
      case True
      with \<open>L m\<close> \<open>R m\<close> have "L (m - n + n)" "R (m - n + n)"
        by simp_all
      then show ?thesis
        by blast
    next
      case False
      with up \<open>L m\<close> have "L (0 + n)"
        unfolding upclosed_def by simp
      then show ?thesis
        by blast
    qed
  qed
  moreover have "upclosed (\<lambda>i. L (i + n))"
    using up unfolding upclosed_def by simp
  moreover have "downclosed (\<lambda>i. i = 0 \<or> R (i + n))"
    using down unfolding downclosed_def by simp
  moreover have "b = (\<exists>m. \<not> (m = 0 \<or> R (m + n)))"
  proof
    assume b
    then obtain m where "\<not> R m"
      using bounded_iff by blast
    moreover have "m \<le> Suc m + n"
      by simp
    ultimately have "\<not> R (Suc m + n)"
      using down unfolding downclosed_def by blast
    then show "\<exists>m. \<not> (m = 0 \<or> R (m + n))"
      by blast
  next
    assume "\<exists>m. \<not> (m = 0 \<or> R (m + n))"
    then show b
      using bounded_iff by blast
  qed
  ultimately show "(case I of (l, r, c) \<Rightarrow> (\<lambda>i. l (i + n), \<lambda>i. i = 0 \<or> r (i + n), c))
    \<in> {(l, r, c). (\<exists>m. l m \<and> r m) \<and> upclosed l \<and> downclosed r \<and> (c = (\<exists>m. \<not> r m))}"
    by (simp add: I)
qed

lemma point_simps[simp]:
  "memL (point n) = (\<le>) n"
  "memR (point n) = (\<ge>) n"
  "bounded (point n) = True"
  by (transfer; auto)+

lemma subtract_simps[simp]:
  "subtract 0 I = I"
  "subtract x (point y) = point (y - x)"
  "memL (subtract x I) n = memL I (n + x)"
  "memR (subtract x I) n = (n = 0 \<or> memR I (n + x))"
  "bounded (subtract x I) = bounded I"
  by (transfer; auto simp: downclosed_def)+

lift_definition interval :: "nat \<Rightarrow> enat \<Rightarrow> \<I>" is
  "\<lambda>l. \<lambda>r. (if enat l \<le> r then (\<lambda>i. l \<le> i, \<lambda>i. enat i \<le> r, r \<noteq> \<infinity>) else (\<lambda>_. True, \<lambda>_. True, False))"
  using enat_iless
  by (auto simp: upclosed_def downclosed_def not_le order_subst2)

lift_definition clopen_ivlR :: "nat \<Rightarrow> enat \<Rightarrow> \<I>" is
  "\<lambda>l. \<lambda>r. (if enat l < r then (\<lambda>i. l \<le> i, \<lambda>i. enat i < r, r \<noteq> \<infinity>) else (\<lambda>_. True, \<lambda>_. True, False))"
proof -
  fix l :: nat and r :: enat
  show "(if enat l < r then (\<lambda>i. l \<le> i, \<lambda>i. enat i < r, r \<noteq> \<infinity>) else (\<lambda>_. True, \<lambda>_. True, False))
    \<in> {(l, r, c). (\<exists>m. l m \<and> r m) \<and> upclosed l \<and> downclosed r \<and> (c = (\<exists>m. \<not> r m))}"
  proof (cases "enat l < r")
    case True
    have "\<exists>m. l \<le> m \<and> enat m < r"
      using True by blast
    moreover have "upclosed (\<lambda>i. l \<le> i)"
      unfolding upclosed_def using order_trans by blast
    moreover have "downclosed (\<lambda>i. enat i < r)"
      unfolding downclosed_def by (meson enat_ord_simps(1) order_le_less_trans)
    moreover have "(r \<noteq> \<infinity>) = (\<exists>m. \<not> enat m < r)"
    proof
      assume "r \<noteq> \<infinity>"
      then obtain k where "r = enat k"
        by blast
      then show "\<exists>m. \<not> enat m < r"
        by blast
    next
      assume "\<exists>m. \<not> enat m < r"
      then obtain m where "\<not> enat m < r"
        by blast
      moreover have "enat m < \<infinity>"
        by simp
      ultimately show "r \<noteq> \<infinity>"
        by meson
    qed
    ultimately show ?thesis
      using True by simp
  next
    case False
    then show ?thesis
      by (simp add: upclosed_def downclosed_def)
  qed
qed

lift_definition clopen_ivlL :: "nat \<Rightarrow> enat \<Rightarrow> \<I>" is
  "\<lambda>l. \<lambda>r. (if enat l < r then (\<lambda>i. l < i, \<lambda>i. enat i \<le> r, r \<noteq> \<infinity>) else (\<lambda>_. True, \<lambda>_. True, False))"
  using enat_iless Suc_ile_eq
  by (auto simp: upclosed_def downclosed_def not_le order_subst2)

subsection \<open>Distances that fail the lower bound\<close>

text \<open>If @{term I} does not contain 0, @{text "flip_int_less_lower I"} contains exactly the
  distances that fail the lower bound of @{term I}: @{text "[0, a-1]"} for @{text "[a, b]"} with
  @{text "a > 0"}, and @{text "[0, a]"} for @{text "(a, b]"}.  Otherwise it is
  @{text "[0, \<infinity>)"}.\<close>

lift_definition flip_int_less_lower :: "\<I> \<Rightarrow> \<I>" is
  "\<lambda>I. if \<not>memL I 0 then ((\<lambda>i. True), (\<lambda>i. \<not>memL I i), True) else ((\<lambda>i. True), (\<lambda>i. True), False)"
  by transfer (auto simp: upclosed_def downclosed_def)

lemma flip_int_less_lower_props:
  assumes "\<not>memL I 0"
  assumes "I' = flip_int_less_lower I"
  shows "mem I' 0 \<and> bounded I'"
  using assms by (transfer') (auto split: if_splits)

lemma flip_int_less_lower_mem:
  assumes "\<not>bounded I" "\<not>mem I x"
  shows "mem (flip_int_less_lower I) x"
  using assms
  by (transfer') (simp add: bounded_memR)

subsection \<open>Notation and membership\<close>

bundle ivl_no_notation
begin

no_notation clopen_ivlR ("\<^bold>[_,_\<^bold>\<rangle>")
    and clopen_ivlL ("\<^bold>\<langle>_,_\<^bold>]")
     and Interval.interval ("\<^bold>[_,_\<^bold>]")

end

bundle ivl_notation
begin

notation clopen_ivlR ("\<^bold>[_,_\<^bold>\<rangle>")
    and clopen_ivlL ("\<^bold>\<langle>_,_\<^bold>]")
     and Interval.interval ("\<^bold>[_,_\<^bold>]")

end

unbundle ivl_notation

lemma memL_interval_simp[simp]: "memL \<^bold>[a,b\<^bold>] x \<longleftrightarrow> (a \<le> b \<and> a \<le> x) \<or> (a > b)"
  by transfer auto

lemma memL_clopen_ivlR_simp[simp]: "memL \<^bold>[a,b\<^bold>\<rangle> x \<longleftrightarrow> (a < b \<and> a \<le> x) \<or> (a \<ge> b)"
  by transfer auto

lemma memL_clopen_ivlL_simp[simp]: "memL \<^bold>\<langle>a,b\<^bold>] x \<longleftrightarrow> (a < b \<and> a < x) \<or> (a \<ge> b)"
  by transfer auto

lemma memR_interval_simp[simp]: "memR \<^bold>[a,b\<^bold>] x \<longleftrightarrow> (x \<le> b \<and> a \<le> b) \<or> (a > b)"
  by transfer auto

lemma memR_clopen_ivlR_simp[simp]: "memR \<^bold>[a,b\<^bold>\<rangle> x \<longleftrightarrow> (a < b \<and> x < b) \<or> (a \<ge> b)"
  by transfer auto

lemma memR_clopen_ivlL_simp[simp]: "memR \<^bold>\<langle>a,b\<^bold>] x \<longleftrightarrow> (a < b \<and> x \<le> b) \<or> (a \<ge> b)"
  by transfer auto

lemma mem_interval_simp[simp]: "mem \<^bold>[a,b\<^bold>] x \<longleftrightarrow> (a \<le> b \<and> a \<le> x \<and> x \<le> b) \<or> (a > b)"
  by transfer auto

lemma mem_clopen_ivlR_simp[simp]: "mem \<^bold>[a,b\<^bold>\<rangle> x \<longleftrightarrow> (a \<le> x \<and> x < b) \<or> (a \<ge> b)"
  by transfer auto

lemma mem_clopen_ivlL_simp[simp]: "mem \<^bold>\<langle>a,b\<^bold>] x \<longleftrightarrow> (a < x \<and> x \<le> b) \<or> (a \<ge> b)"
  by transfer auto

unbundle ivl_no_notation


(*<*)
end
(*>*)