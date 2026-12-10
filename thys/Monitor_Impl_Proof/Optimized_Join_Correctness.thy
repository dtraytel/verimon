(*<*)
theory Optimized_Join_Correctness
  imports "Monitor_Impl.Optimized_Join"
begin
(*>*)

section \<open>Correctness of the optimized join\<close>

subsection \<open>Left-deep binary joins\<close>

lemma restrict_mem_join:
  assumes "distinct cs" "distinct ds" "table cs X" "table ds Y" "\<not> b \<Longrightarrow> set ds \<subseteq> set cs"
  shows "restrict (cols_union cs ds) W z \<in> join cs X b ds Y \<longleftrightarrow>
    restrict cs W z \<in> X \<and> (if b then restrict ds W z \<in> Y else restrict ds W z \<notin> Y)"
proof -
  have "restrict (cols_union cs ds) W z \<in> join cs X b ds Y \<longleftrightarrow>
    wf_tuple (cols_union cs ds) (restrict (cols_union cs ds) W z) \<and>
    restrict cs (cols_union cs ds) (restrict (cols_union cs ds) W z) \<in> X \<and>
    (if b then restrict ds (cols_union cs ds) (restrict (cols_union cs ds) W z) \<in> Y
     else restrict ds (cols_union cs ds) (restrict (cols_union cs ds) W z) \<notin> Y)"
    by (rule join_restrict[OF assms])
  then show ?thesis
    by (cases b) (simp_all add: restrict_restrict)
qed

lemma mmulti_join_pos_correct:
  assumes "distinct cs" "table cs t" "\<forall>B X. (B, X) \<in> set L \<longrightarrow> distinct B \<and> table B X"
  shows "distinct (fst (mmulti_join_pos cs t L)) \<and>
    set (fst (mmulti_join_pos cs t L)) = set cs \<union> (\<Union>BX \<in> set L. set (fst BX)) \<and>
    table (fst (mmulti_join_pos cs t L)) (snd (mmulti_join_pos cs t L)) \<and>
    (\<forall>z. z \<in> snd (mmulti_join_pos cs t L) \<longleftrightarrow> wf_tuple (fst (mmulti_join_pos cs t L)) z \<and>
       restrict cs (fst (mmulti_join_pos cs t L)) z \<in> t \<and>
       (\<forall>B X. (B, X) \<in> set L \<longrightarrow> restrict B (fst (mmulti_join_pos cs t L)) z \<in> X))"
  using assms
proof (induction L arbitrary: cs t)
  case Nil
  then show ?case
    by (auto simp: restrict_idle dest: tableD)
next
  case (Cons Bu L)
  obtain B u where Bu: "Bu = (B, u)"
    by (cases Bu)
  have tab': "distinct B" "table B u"
    using Cons.prems(3) by (auto simp: Bu)
  have join: "bin_join cs t True B u = join cs t True B u"
    by (rule bin_join_table[OF Cons.prems(1) tab'(1) Cons.prems(2) tab'(2)])
  have tab_join: "table (cols_union cs B) (join cs t True B u)"
    by (rule join_table[OF Cons.prems(2) tab'(2)]) auto
  have eq: "mmulti_join_pos cs t (Bu # L) = mmulti_join_pos (cols_union cs B) (join cs t True B u) L"
    by (simp only: Bu mmulti_join_pos.simps join)
  have IH: "distinct (fst (mmulti_join_pos (cols_union cs B) (join cs t True B u) L)) \<and>
    set (fst (mmulti_join_pos (cols_union cs B) (join cs t True B u) L)) =
      set (cols_union cs B) \<union> (\<Union>BX \<in> set L. set (fst BX)) \<and>
    table (fst (mmulti_join_pos (cols_union cs B) (join cs t True B u) L))
      (snd (mmulti_join_pos (cols_union cs B) (join cs t True B u) L)) \<and>
    (\<forall>z. z \<in> snd (mmulti_join_pos (cols_union cs B) (join cs t True B u) L) \<longleftrightarrow>
      wf_tuple (fst (mmulti_join_pos (cols_union cs B) (join cs t True B u) L)) z \<and>
      restrict (cols_union cs B) (fst (mmulti_join_pos (cols_union cs B) (join cs t True B u) L)) z
        \<in> join cs t True B u \<and>
      (\<forall>B' X. (B', X) \<in> set L \<longrightarrow>
        restrict B' (fst (mmulti_join_pos (cols_union cs B) (join cs t True B u) L)) z \<in> X))"
    using Cons.prems(1,3) tab' tab_join by (intro Cons.IH) (auto simp: Bu)
  show ?case
    unfolding eq
    using IH restrict_mem_join[OF Cons.prems(1) tab'(1) Cons.prems(2) tab'(2), of True]
    by (auto simp: Bu)
qed

lemma mmulti_join_neg_correct:
  assumes "distinct cs" "table cs t" "\<forall>B X. (B, X) \<in> set L \<longrightarrow> distinct B \<and> table B X \<and> set B \<subseteq> set cs"
  shows "table cs (mmulti_join_neg cs t L) \<and>
    (\<forall>z. z \<in> mmulti_join_neg cs t L \<longleftrightarrow> z \<in> t \<and> (\<forall>B X. (B, X) \<in> set L \<longrightarrow> restrict B cs z \<notin> X))"
  using assms
proof (induction L arbitrary: t)
  case Nil
  then show ?case
    by simp
next
  case (Cons Bu L)
  obtain B u where Bu: "Bu = (B, u)"
    by (cases Bu)
  have tab': "distinct B" "table B u" and sub: "set B \<subseteq> set cs"
    using Cons.prems(3) by (auto simp: Bu)
  have join: "bin_join cs t False B u = join cs t False B u"
    by (rule bin_join_table[OF Cons.prems(1) tab'(1) Cons.prems(2) tab'(2)])
  have tab_join: "table cs (join cs t False B u)"
    by (rule join_table[OF Cons.prems(2) tab'(2)]) (use sub in \<open>auto simp: cols_union_subset\<close>)
  have *: "join cs t False B u = {as \<in> t. restrict B cs as \<notin> u}"
    using join_sub[OF Cons.prems(1) tab'(1) Cons.prems(2) tab'(2) sub, of False] by simp
  have eq: "mmulti_join_neg cs t (Bu # L) = mmulti_join_neg cs (join cs t False B u) L"
    by (simp only: Bu mmulti_join_neg.simps join)
  have prem: "\<forall>B X. (B, X) \<in> set L \<longrightarrow> distinct B \<and> table B X \<and> set B \<subseteq> set cs"
    using Cons.prems(3) by auto
  show ?case
    unfolding eq
    using Cons.IH[OF Cons.prems(1) tab_join prem] Cons.prems(3) * by (auto simp: Bu)
qed

lemma mmulti_join_pw_correct:
  assumes "A_pos \<noteq> []"
      and "list_all2 (\<lambda>A X. distinct A \<and> table A X) (A_pos @ A_neg) L"
      and "(\<Union>A\<in>set A_neg. set A) \<subseteq> (\<Union>A\<in>set A_pos. set A)"
  shows "distinct (fst (mmulti_join_pw A_pos A_neg L)) \<and>
    set (fst (mmulti_join_pw A_pos A_neg L)) = (\<Union>A\<in>set A_pos. set A) \<and>
    table (fst (mmulti_join_pw A_pos A_neg L)) (snd (mmulti_join_pw A_pos A_neg L)) \<and>
    (\<forall>z. z \<in> snd (mmulti_join_pw A_pos A_neg L) \<longleftrightarrow> wf_tuple (fst (mmulti_join_pw A_pos A_neg L)) z \<and>
      list_all2 (\<lambda>A X. restrict A (fst (mmulti_join_pw A_pos A_neg L)) z \<in> X) A_pos (take (length A_pos) L) \<and>
      list_all2 (\<lambda>A X. restrict A (fst (mmulti_join_pw A_pos A_neg L)) z \<notin> X) A_neg (drop (length A_pos) L))"
proof -
  define L_pos where "L_pos = take (length A_pos) L"
  define L_neg where "L_neg = drop (length A_pos) L"
  have len: "length L = length A_pos + length A_neg"
    using list_all2_lengthD[OF assms(2)] by simp
  have len_pos: "length L_pos = length A_pos" and len_neg: "length L_neg = length A_neg"
    by (auto simp: L_pos_def L_neg_def len)
  have L: "L = L_pos @ L_neg"
    by (simp add: L_pos_def L_neg_def)
  have "list_all2 (\<lambda>A X. distinct A \<and> table A X) A_pos L_pos"
    "list_all2 (\<lambda>A X. distinct A \<and> table A X) A_neg L_neg"
    using assms(2) unfolding L list_all2_append[OF len_pos[symmetric]] by auto
  then have tabs: "\<forall>A X. (A, X) \<in> set (zip A_pos L_pos) \<longrightarrow> distinct A \<and> table A X"
    "\<forall>A X. (A, X) \<in> set (zip A_neg L_neg) \<longrightarrow> distinct A \<and> table A X"
    unfolding list_all2_iff by auto
  obtain A1 A_pos' where A_pos: "A_pos = A1 # A_pos'"
    using assms(1) by (cases A_pos) auto
  obtain t1 L_pos' where L_pos: "L_pos = t1 # L_pos'"
    using len_pos by (cases L_pos) (auto simp: A_pos)
  have len_pos': "length L_pos' = length A_pos'"
    using len_pos by (simp add: A_pos L_pos)
  have zip_pos: "zip A_pos L = (A1, t1) # zip A_pos' L_pos'"
    by (simp add: L A_pos L_pos zip_append2 len_pos')
  have tab1: "distinct A1" "table A1 t1"
    and tabs_pos': "\<forall>A X. (A, X) \<in> set (zip A_pos' L_pos') \<longrightarrow> distinct A \<and> table A X"
    using tabs(1) by (auto simp: A_pos L_pos)
  have cols: "set A1 \<union> (\<Union>BX \<in> set (zip A_pos' L_pos'). set (fst BX)) = (\<Union>A\<in>set A_pos. set A)"
    using len_pos' by (force simp: A_pos elim: in_set_impl_in_set_zip1[rotated, where ys=L_pos']
        dest: set_zip_leftD)
  obtain A' t' where pos: "mmulti_join_pos A1 t1 (zip A_pos' L_pos') = (A', t')"
    by fastforce
  note pos_corr = mmulti_join_pos_correct[OF tab1 tabs_pos', unfolded pos fst_conv snd_conv cols]
  have negs: "\<forall>A X. (A, X) \<in> set (zip A_neg L_neg) \<longrightarrow> distinct A \<and> table A X \<and> set A \<subseteq> set A'"
    using tabs(2) assms(3) pos_corr by (fastforce dest: set_zip_leftD)
  have pw: "mmulti_join_pw A_pos A_neg L = (A', mmulti_join_neg A' t' (zip A_neg L_neg))"
    by (simp add: zip_pos pos L_neg_def)
  note neg_corr = mmulti_join_neg_correct[OF conjunct1[OF pos_corr]
      conjunct1[OF conjunct2[OF conjunct2[OF pos_corr]]] negs]
  have pos_iff: "(restrict A1 A' z \<in> t1 \<and> (\<forall>A X. (A, X) \<in> set (zip A_pos' L_pos') \<longrightarrow> restrict A A' z \<in> X)) \<longleftrightarrow>
    list_all2 (\<lambda>A X. restrict A A' z \<in> X) A_pos L_pos" for z
    using len_pos' by (auto simp: A_pos L_pos list_all2_iff)
  have neg_iff: "(\<forall>A X. (A, X) \<in> set (zip A_neg L_neg) \<longrightarrow> restrict A A' z \<notin> X) \<longleftrightarrow>
    list_all2 (\<lambda>A X. restrict A A' z \<notin> X) A_neg L_neg" for z
    using len_neg by (auto simp: list_all2_iff)
  have z: "z \<in> mmulti_join_neg A' t' (zip A_neg L_neg) \<longleftrightarrow> wf_tuple A' z \<and>
    list_all2 (\<lambda>A X. restrict A A' z \<in> X) A_pos L_pos \<and> list_all2 (\<lambda>A X. restrict A A' z \<notin> X) A_neg L_neg"
    for z
    using conjunct2[OF neg_corr, rule_format, of z]
      conjunct2[OF conjunct2[OF conjunct2[OF pos_corr]], rule_format, of z]
    unfolding pos_iff[of z, symmetric] neg_iff[of z, symmetric] by blast
  show ?thesis
    unfolding pw fst_conv snd_conv L_pos_def[symmetric] L_neg_def[symmetric]
    using pos_corr neg_corr z by (intro conjI allI) simp_all
qed

subsection \<open>Correctness of the multi-way join\<close>

lemma mmulti_join_correct:
  assumes "A_pos \<noteq> []"
      and "list_all2 (\<lambda>A X. distinct A \<and> table A X) (A_pos @ A_neg) L"
      and "(\<Union>A\<in>set A_neg. set A) \<subseteq> (\<Union>A\<in>set A_pos. set A)"
      and "distinct cs" "set cs = (\<Union>A\<in>set A_pos. set A)"
  shows "z \<in> mmulti_join cs A_pos A_neg L \<longleftrightarrow> wf_tuple cs z \<and>
    list_all2 (\<lambda>A X. restrict A cs z \<in> X) A_pos (take (length A_pos) L) \<and>
    list_all2 (\<lambda>A X. restrict A cs z \<notin> X) A_neg (drop (length A_pos) L)"
proof -
  obtain cs' t where res: "mmulti_join_pw A_pos A_neg L = (cs', t)"
    by (cases "mmulti_join_pw A_pos A_neg L")
  have eq: "mmulti_join cs A_pos A_neg L = reorder cs cs' t"
    using res by (simp del: mmulti_join_pw.simps)
  have props: "distinct cs' \<and> set cs' = (\<Union>A\<in>set A_pos. set A) \<and> table cs' t \<and>
    (\<forall>z. z \<in> t \<longleftrightarrow> wf_tuple cs' z \<and>
      list_all2 (\<lambda>A X. restrict A cs' z \<in> X) A_pos (take (length A_pos) L) \<and>
      list_all2 (\<lambda>A X. restrict A cs' z \<notin> X) A_neg (drop (length A_pos) L))"
    using res mmulti_join_pw_correct[OF assms(1-3)] by (simp del: mmulti_join_pw.simps)
  have sub: "set A \<subseteq> set cs'" if "A \<in> set A_pos \<union> set A_neg" for A
    using that props assms(3) by auto
  have rr: "restrict A cs' (restrict cs' cs z) = restrict A cs z" if "A \<in> set A_pos \<union> set A_neg" for A
    using sub[OF that] by (simp add: restrict_restrict)
  have pos: "list_all2 (\<lambda>A X. restrict A cs' (restrict cs' cs z) \<in> X) A_pos (take (length A_pos) L) \<longleftrightarrow>
    list_all2 (\<lambda>A X. restrict A cs z \<in> X) A_pos (take (length A_pos) L)"
    by (rule list.rel_cong) (simp_all add: rr)
  have neg: "list_all2 (\<lambda>A X. restrict A cs' (restrict cs' cs z) \<notin> X) A_neg (drop (length A_pos) L) \<longleftrightarrow>
    list_all2 (\<lambda>A X. restrict A cs z \<notin> X) A_neg (drop (length A_pos) L)"
    by (rule list.rel_cong) (simp_all add: rr)
  have scs: "set cs = set cs'"
    using props assms(5) by simp
  show ?thesis
    unfolding eq mem_reorder[OF assms(4) conjunct1[OF props] scs conjunct1[OF conjunct2[OF conjunct2[OF props]]]]
      conjunct2[OF conjunct2[OF conjunct2[OF props]], rule_format] pos neg
    by simp
qed
(*<*)
end
(*>*)
