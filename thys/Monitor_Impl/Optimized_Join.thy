(*<*)
theory Optimized_Join
  imports "MFODL_Logic.Table_Join"
begin
(*>*)

section \<open>Optimized relational join\<close>

subsection \<open>Binary join\<close>

text \<open>Join with shortcuts for the cases in which one table's columns are among the other's.\<close>

fun bin_join :: "nat list \<Rightarrow> 'a table \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> 'a table \<Rightarrow> 'a table" where
  "bin_join cs t pos ds t' =
    (if t = {} then {}
    else if t' = {} then (if pos then {} else t)
    else if ds = [] then (if (pos \<longleftrightarrow> [] \<in> t') then t else {})
    else if ds = cs then (if pos then t \<inter> t' else t - t')
    else if set ds \<subseteq> set cs then {as \<in> t. join_cond pos t' (restrict ds cs as)}
    else if set cs \<subseteq> set ds \<and> pos then
      restrict (cols_union cs ds) ds ` {as \<in> t'. restrict cs ds as \<in> t}
    else join cs t pos ds t')"

lemma bin_join_table:
  assumes "distinct cs" "distinct ds" "table cs t" "table ds t'"
  shows "bin_join cs t pos ds t' = join cs t pos ds t'"
proof (cases "t = {} \<or> t' = {}")
  case True
  then show ?thesis
    by (auto simp: join_def)
next
  case False
  then have ne: "t \<noteq> {}" "t' \<noteq> {}"
    by simp_all
  note sub = join_sub[OF assms]
  consider (no_cols) "ds = []"
    | (eq) "ds \<noteq> []" "ds = cs"
    | (sub) "ds \<noteq> []" "ds \<noteq> cs" "set ds \<subseteq> set cs"
    | (sub') "ds \<noteq> []" "ds \<noteq> cs" "\<not> set ds \<subseteq> set cs" "set cs \<subseteq> set ds" "pos"
    | (other) "ds \<noteq> []" "ds \<noteq> cs" "\<not> set ds \<subseteq> set cs" "\<not> (set cs \<subseteq> set ds \<and> pos)"
    by blast
  then show ?thesis
  proof cases
    case no_cols
    with assms(4) ne(2) have t': "t' = {[]}"
      by (auto simp: table_def)
    have "join cs t pos ds t' = {as \<in> t. join_cond pos t' (restrict ds cs as)}"
      by (rule sub) (simp add: no_cols)
    with ne no_cols t' show ?thesis
      by simp  next
    case eq
    with ne sub[of pos] assms(1,3) show ?thesis
      by (auto simp: restrict_idle table_def)
  next
    case sub
    with ne show ?thesis
      by (simp add: join_sub[OF assms])
  next
    case sub'
    with ne show ?thesis
      by (simp add: join_sub'[OF assms])
  next
    case other
    with ne show ?thesis
      by auto
  qed
qed

subsection \<open>Left-deep binary joins\<close>

text \<open>A left-deep sequence of binary joins, followed by antijoins with the negated tables.\<close>

fun mmulti_join_pos :: "nat list \<Rightarrow> 'a table \<Rightarrow> (nat list \<times> 'a table) list \<Rightarrow> nat list \<times> 'a table" where
  "mmulti_join_pos cs t [] = (cs, t)"
| "mmulti_join_pos cs t ((cs', t') # L) = mmulti_join_pos (cols_union cs cs') (bin_join cs t True cs' t') L"

fun mmulti_join_neg :: "nat list \<Rightarrow> 'a table \<Rightarrow> (nat list \<times> 'a table) list \<Rightarrow> 'a table" where
  "mmulti_join_neg cs t [] = t"
| "mmulti_join_neg cs t ((cs', t') # L) = mmulti_join_neg cs (bin_join cs t False cs' t') L"

fun mmulti_join_pw :: "nat list list \<Rightarrow> nat list list \<Rightarrow> 'a table list \<Rightarrow> nat list \<times> 'a table" where
  "mmulti_join_pw A_pos A_neg L = (case zip A_pos L of [] \<Rightarrow> ([], {})
    | (A, t) # Lpos \<Rightarrow> (case mmulti_join_pos A t Lpos of (A', t') \<Rightarrow>
        (A', mmulti_join_neg A' t' (zip A_neg (drop (length A_pos) L)))))"

text \<open>The result is reordered to the given columns.  (A @{text fun}, so that its equation can be
  left out of the simplifier.)\<close>

fun mmulti_join :: "nat list \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> 'a table list \<Rightarrow> 'a table" where
  "mmulti_join cs A_pos A_neg L =
    (case mmulti_join_pw A_pos A_neg L of (cs', t) \<Rightarrow> reorder cs cs' t)"

(*<*)
end
(*>*)
