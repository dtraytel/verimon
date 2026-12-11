(*<*)
theory Correct_And_Release
  imports
    Correct_Release
begin
(*>*)


section \<open> Correctness of a conjunction with a release \<close>

text \<open>A release without 0 in its interval is evaluated as the right operand of a conjunction
  (@{const eval_and_release}).  Its pending time points keep their operands' tables over the
  right operand's columns; a verdict is computed once a time point's window is complete.\<close>


subsection \<open> Invariants \<close>

text \<open>Without a time point in the interval, a release holds trivially and its table has no
  columns.\<close>

definition wf_rdfvs where
  "wf_rdfvs dfvs \<sigma> I i \<phi> = (if \<forall>j\<ge>i. \<not> mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) then dfvs = []
    else dfvs = Formula.fv_list \<phi>)"

definition wf_mbufr2' :: "Formula.trace \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> event_data list set \<Rightarrow>
    ty Formula.formula \<Rightarrow> ty Formula.formula \<Rightarrow> \<I> \<Rightarrow> ty Formula.formula \<Rightarrow> event_data mbuft2 \<Rightarrow> bool" where
  "wf_mbufr2' \<sigma> P V j n R \<alpha> \<phi> I \<psi> buf \<longleftrightarrow>
    wf_mbuf2 (min (progress \<sigma> P \<alpha> j) (progress \<sigma> P (Formula.Release \<phi> I \<psi>) j))
      (progress \<sigma> P \<alpha> j) (progress \<sigma> P (Formula.Release \<phi> I \<psi>) j)
      (\<lambda>i r. sat_table \<sigma> V n R (Formula.fv_list \<alpha>) i \<alpha> r)
      (\<lambda>i (dfvs, r). wf_rdfvs dfvs \<sigma> I i (Formula.Release \<phi> I \<psi>) \<and>
        sat_table \<sigma> V n R dfvs i (Formula.Release \<phi> I \<psi>) r) buf"

definition wf_and_release_aux :: "Formula.trace \<Rightarrow> _ \<Rightarrow> nat \<Rightarrow> event_data list set \<Rightarrow>
    ty Formula.formula \<Rightarrow> ty Formula.formula \<Rightarrow> (ts \<times> event_data table \<times> event_data table) list \<Rightarrow>
    nat \<Rightarrow> bool" where
  "wf_and_release_aux \<sigma> V n R \<phi> \<psi> aux ne \<longleftrightarrow>
    list_all2 (\<lambda>(t, l, r) i. t = \<tau> \<sigma> i \<and> sat_table \<sigma> V n R (Formula.fv_list \<psi>) i \<phi> l \<and>
      sat_table \<sigma> V n R (Formula.fv_list \<psi>) i \<psi> r) aux [ne..<ne + length aux]"

lemma wf_and_release_aux_Nil[simp]: "wf_and_release_aux \<sigma> V n R \<phi> \<psi> [] ne"
  by (simp add: wf_and_release_aux_def)

lemma wf_and_release_aux_nth:
  assumes "wf_and_release_aux \<sigma> V n R \<phi> \<psi> aux ne" "k < length aux" "aux ! k = (t, l, r)"
  shows "t = \<tau> \<sigma> (ne + k)" "sat_table \<sigma> V n R (Formula.fv_list \<psi>) (ne + k) \<phi> l"
    "sat_table \<sigma> V n R (Formula.fv_list \<psi>) (ne + k) \<psi> r"
  using assms unfolding wf_and_release_aux_def list_all2_conv_all_nth by auto

lemma wf_and_release_aux_drop:
  "wf_and_release_aux \<sigma> V n R \<phi> \<psi> aux ne \<Longrightarrow> k \<le> length aux \<Longrightarrow>
    wf_and_release_aux \<sigma> V n R \<phi> \<psi> (drop k aux) (ne + k)"
  unfolding wf_and_release_aux_def list_all2_conv_all_nth
  by (auto simp: add.assoc)

lemma wf_and_release_aux_snoc:
  "wf_and_release_aux \<sigma> V n R \<phi> \<psi> aux ne \<Longrightarrow> t = \<tau> \<sigma> (ne + length aux) \<Longrightarrow>
    sat_table \<sigma> V n R (Formula.fv_list \<psi>) (ne + length aux) \<phi> l \<Longrightarrow>
    sat_table \<sigma> V n R (Formula.fv_list \<psi>) (ne + length aux) \<psi> r \<Longrightarrow>
    wf_and_release_aux \<sigma> V n R \<phi> \<psi> (aux @ [(t, l, r)]) ne"
  unfolding wf_and_release_aux_def
  by (auto intro!: list_all2_appendI)


subsection \<open> Tables of the verdict \<close>

lemma insert_atLeastLessThan_Suc: "{i..<Suc i + m} = insert i {Suc i..<Suc i + m}"
  by auto

lemma alive_Suc:
  "(\<forall>j\<in>{i..<Suc i + m}. Q j \<or> (\<exists>k\<in>{i..<j}. L k)) \<longleftrightarrow>
    Q i \<and> (L i \<or> (\<forall>j\<in>{Suc i..<Suc i + m}. Q j \<or> (\<exists>k\<in>{Suc i..<j}. L k)))"
proof
  assume A: "\<forall>j\<in>{i..<Suc i + m}. Q j \<or> (\<exists>k\<in>{i..<j}. L k)"
  have "Q i"
    using A by auto
  moreover have "L i \<or> (\<forall>j\<in>{Suc i..<Suc i + m}. Q j \<or> (\<exists>k\<in>{Suc i..<j}. L k))"
  proof (cases "L i")
    case False
    have "Q j \<or> (\<exists>k\<in>{Suc i..<j}. L k)" if j: "j \<in> {Suc i..<Suc i + m}" for j
    proof -
      from A j have "Q j \<or> (\<exists>k\<in>{i..<j}. L k)"
        by auto
      with False show ?thesis
        by (force simp: Suc_le_eq le_less)
    qed
    then show ?thesis
      by blast
  qed simp
  ultimately show "Q i \<and> (L i \<or> (\<forall>j\<in>{Suc i..<Suc i + m}. Q j \<or> (\<exists>k\<in>{Suc i..<j}. L k)))"
    by blast
next
  assume B: "Q i \<and> (L i \<or> (\<forall>j\<in>{Suc i..<Suc i + m}. Q j \<or> (\<exists>k\<in>{Suc i..<j}. L k)))"
  show "\<forall>j\<in>{i..<Suc i + m}. Q j \<or> (\<exists>k\<in>{i..<j}. L k)"
  proof
    fix j
    assume j: "j \<in> {i..<Suc i + m}"
    show "Q j \<or> (\<exists>k\<in>{i..<j}. L k)"
    proof (cases "j = i")
      case True
      then show ?thesis
        using B by simp
    next
      case False
      with j have j': "j \<in> {Suc i..<Suc i + m}"
        by auto
      show ?thesis
      proof (cases "L i")
        case True
        then show ?thesis
          using j' by auto
      next
        case False
        with B j' have "Q j \<or> (\<exists>k\<in>{Suc i..<j}. L k)"
          by blast
        then show ?thesis
          by auto
      qed
    qed
  qed
qed

lemma qtable_rel_alive:
  assumes "\<And>k t l r. k < length xs \<Longrightarrow> xs ! k = (t, l, r) \<Longrightarrow>
      qtable cs P (L (i + k)) l \<and> qtable cs P (Q (i + k)) r"
    and "xs \<noteq> []"
  shows "qtable cs P (\<lambda>v. \<forall>j\<in>{i..<i + length xs}. Q j v \<or> (\<exists>k\<in>{i..<j}. L k v)) (rel_alive xs)"
  using assms
proof (induction xs arbitrary: i rule: rel_alive.induct)
  case 1
  then show ?case
    by simp
next
  case (2 t l r)
  from 2(1)[of 0 t l r] have r: "qtable cs P (Q i) r"
    by simp
  show ?case
    by (simp only: rel_alive.simps) (rule qtable_cong[OF r refl], auto)
next
  case (3 t l r e es)
  from 3(2)[of 0 t l r] have l: "qtable cs P (L i) l" and r: "qtable cs P (Q i) r"
    by simp_all
  have IH: "qtable cs P (\<lambda>v. \<forall>j\<in>{Suc i..<Suc i + length (e # es)}. Q j v \<or> (\<exists>k\<in>{Suc i..<j}. L k v))
      (rel_alive (e # es))"
    by (rule 3(1)) (use 3(2)[of "Suc _"] in auto)
  have q1: "qtable cs P (\<lambda>v. Q i v \<and> L i v) (r \<inter> l)"
    by (rule qtable_inter[OF r l]) simp
  have q2: "qtable cs P (\<lambda>v. Q i v \<and> (\<forall>j\<in>{Suc i..<Suc i + length (e # es)}. Q j v \<or> (\<exists>k\<in>{Suc i..<j}. L k v)))
      (r \<inter> rel_alive (e # es))"
    by (rule qtable_inter[OF r IH]) simp
  have eq: "(\<forall>j\<in>{i..<i + length ((t, l, r) # e # es)}. Q j v \<or> (\<exists>k\<in>{i..<j}. L k v)) \<longleftrightarrow>
      (Q i v \<and> L i v) \<or> (Q i v \<and> (\<forall>j\<in>{Suc i..<Suc i + length (e # es)}. Q j v \<or> (\<exists>k\<in>{Suc i..<j}. L k v)))" for v
    using alive_Suc[of i "length (e # es)" "\<lambda>j. Q j v" "\<lambda>k. L k v"]
    by (simp only: length_Cons add_Suc_right add_Suc) blast
  show ?case
    unfolding rel_alive.simps
    by (rule qtable_union[OF q1 q2]) (simp only: eq)
qed

lemma qtable_foldr_left:
  assumes "\<And>k t l r. k < length xs \<Longrightarrow> xs ! k = (t, l, r) \<Longrightarrow> qtable cs P (L (i + k)) l"
  shows "qtable cs P (\<lambda>v. \<exists>k\<in>{i..<i + length xs}. L k v) (foldr (\<lambda>(_, l, _) X. l \<union> X) xs empty_table)"
  using assms
proof (induction xs arbitrary: i)
  case Nil
  then show ?case
    by (auto intro!: qtable_empty)
next
  case (Cons x xs)
  obtain t l r where x: "x = (t, l, r)"
    by (cases x)
  from Cons.prems[of 0 t l r] have l: "qtable cs P (L i) l"
    by (simp add: x)
  have IH: "qtable cs P (\<lambda>v. \<exists>k\<in>{Suc i..<Suc i + length xs}. L k v) (foldr (\<lambda>(_, l, _) X. l \<union> X) xs empty_table)"
    by (rule Cons.IH) (use Cons.prems[of "Suc _"] in auto)
  have eq: "(\<exists>k\<in>{i..<i + length (x # xs)}. L k v) \<longleftrightarrow> L i v \<or> (\<exists>k\<in>{Suc i..<Suc i + length xs}. L k v)" for v
    using insert_atLeastLessThan_Suc[of i "length xs"] by simp
  show ?case
    unfolding x foldr.simps o_apply prod.case
    by (rule qtable_union[OF l IH]) (simp only: x[symmetric] eq)
qed

lemma release_split:
  fixes i a b :: nat
  assumes "i \<le> a"
  shows "(\<forall>j\<in>{a..<b}. Q j \<or> (\<exists>k\<in>{i..<j}. L k)) \<longleftrightarrow>
    (\<exists>k\<in>{i..<a}. L k) \<or> (\<forall>j\<in>{a..<b}. Q j \<or> (\<exists>k\<in>{a..<j}. L k))"
proof
  assume A: "\<forall>j\<in>{a..<b}. Q j \<or> (\<exists>k\<in>{i..<j}. L k)"
  show "(\<exists>k\<in>{i..<a}. L k) \<or> (\<forall>j\<in>{a..<b}. Q j \<or> (\<exists>k\<in>{a..<j}. L k))"
  proof (cases "\<exists>k\<in>{i..<a}. L k")
    case False
    have "Q j \<or> (\<exists>k\<in>{a..<j}. L k)" if j: "j \<in> {a..<b}" for j
    proof -
      from A j have "Q j \<or> (\<exists>k\<in>{i..<j}. L k)"
        by blast
      then show ?thesis
      proof
        assume "\<exists>k\<in>{i..<j}. L k"
        then obtain k where k: "k \<in> {i..<j}" "L k"
          by blast
        with False have "a \<le> k"
          by (meson atLeastLessThan_iff not_le)
        with k show ?thesis
          by auto
      qed simp
    qed
    then show ?thesis
      by blast
  qed blast
next
  assume B: "(\<exists>k\<in>{i..<a}. L k) \<or> (\<forall>j\<in>{a..<b}. Q j \<or> (\<exists>k\<in>{a..<j}. L k))"
  show "\<forall>j\<in>{a..<b}. Q j \<or> (\<exists>k\<in>{i..<j}. L k)"
  proof
    fix j
    assume j: "j \<in> {a..<b}"
    from B show "Q j \<or> (\<exists>k\<in>{i..<j}. L k)"
    proof
      assume "\<exists>k\<in>{i..<a}. L k"
      then obtain k where k: "k \<in> {i..<a}" "L k"
        by blast
      with j have "k \<in> {i..<j}"
        by auto
      with k(2) show ?thesis
        by blast
    next
      assume "\<forall>j\<in>{a..<b}. Q j \<or> (\<exists>k\<in>{a..<j}. L k)"
      with j have "Q j \<or> (\<exists>k\<in>{a..<j}. L k)"
        by blast
      then show ?thesis
        using assms by (meson atLeastLessThan_iff le_trans)
    qed
  qed
qed

lemma release_verdict_Cons: "release_verdict args ((t, x) # xs) =
  (let I = args_ivl args;
       pre = takeWhile (\<lambda>(u, _). \<not> memL I (u - t)) ((t, x) # xs);
       win = takeWhile (\<lambda>(u, _). memR I (u - t)) (dropWhile (\<lambda>(u, _). \<not> memL I (u - t)) ((t, x) # xs)) in
   if win = [] then ([], unit_table)
   else (args_R args, foldr (\<lambda>(_, l, _) X. l \<union> X) pre empty_table \<union> rel_alive win))"
  by (simp only: release_verdict_def list.case prod.case)

lemma sat_table_reorder_left:
  assumes "sat_table \<sigma> V n R (Formula.fv_list \<phi>) i \<phi> X" "Formula.fv \<phi> = Formula.fv \<psi>"
  shows "sat_table \<sigma> V n R (Formula.fv_list \<psi>) i \<phi> (reorder (Formula.fv_list \<psi>) (Formula.fv_list \<phi>) X)"
proof (rule qtable_reorder_mem_restr[OF assms(1)])
  show "set (Formula.fv_list \<psi>) = set (Formula.fv_list \<phi>)"
    using assms(2) by simp
qed (simp_all add: sat_restrict)

text \<open>The verdict of the oldest pending time point, once all time points of its window are
  pending.\<close>

lemma release_verdict_sat:
  assumes aux: "wf_and_release_aux \<sigma> V n R \<phi> \<psi> xs i"
    and win: "\<And>k. memR I (\<tau> \<sigma> k - \<tau> \<sigma> i) \<Longrightarrow> k < i + length xs"
    and args_ivl: "args_ivl args = I" and args_R: "args_R args = Formula.fv_list \<psi>"
    and fv: "Formula.fv \<phi> \<subseteq> Formula.fv \<psi>"
  shows "wf_rdfvs (fst (release_verdict args xs)) \<sigma> I i (Formula.Release \<phi> I \<psi>) \<and>
    sat_table \<sigma> V n R (fst (release_verdict args xs)) i (Formula.Release \<phi> I \<psi>) (snd (release_verdict args xs))"
proof -
  have "xs \<noteq> []"
    using win[of i] by auto
  then obtain t0 l0 r0 xs' where xs: "xs = (t0, l0, r0) # xs'"
    by (cases xs) auto
  have ts: "fst (xs ! k) = \<tau> \<sigma> (i + k)" if "k < length xs" for k
    using wf_and_release_aux_nth(1)[OF aux that, of "fst (xs ! k)"] by (cases "xs ! k") auto
  have t0: "t0 = \<tau> \<sigma> i"
    using ts[of 0] by (simp add: xs)
  define PL where "PL = (\<lambda>(u :: ts, _ :: event_data table \<times> event_data table). \<not> memL I (u - t0))"
  define PR where "PR = (\<lambda>(u :: ts, _ :: event_data table \<times> event_data table). memR I (u - t0))"
  define p where "p = length (takeWhile PL xs)"
  define q where "q = length (takeWhile PR (drop p xs))"
  have pre: "takeWhile PL xs = take p xs"
    unfolding p_def by (rule takeWhile_eq_take)
  have ys: "dropWhile PL xs = drop p xs"
    unfolding p_def by (rule dropWhile_eq_drop)
  have win_eq: "takeWhile PR (drop p xs) = take q (drop p xs)"
    unfolding q_def by (rule takeWhile_eq_take)
  have p_le: "p \<le> length xs" and q_le: "p + q \<le> length xs"
    unfolding p_def q_def by (auto simp: length_takeWhile_le
      intro: order.trans[OF add_left_mono[OF length_takeWhile_le]])
  have PL_ts: "PL (xs ! k) \<longleftrightarrow> \<not> memL I (\<tau> \<sigma> (i + k) - \<tau> \<sigma> i)" if "k < length xs" for k
    using ts[OF that] by (cases "xs ! k") (simp add: PL_def t0)
  have PR_ts: "PR (xs ! k) \<longleftrightarrow> memR I (\<tau> \<sigma> (i + k) - \<tau> \<sigma> i)" if "k < length xs" for k
    using ts[OF that] by (cases "xs ! k") (simp add: PR_def t0)
  have lt_p: "\<not> memL I (\<tau> \<sigma> (i + k) - \<tau> \<sigma> i)" if "k < p" for k
  proof -
    have "PL (takeWhile PL xs ! k)"
      using that unfolding p_def by (meson nth_mem set_takeWhileD)
    then show ?thesis
      using that p_le PL_ts[of k] by (simp add: takeWhile_nth p_def)
  qed
  have ge_p: "memL I (\<tau> \<sigma> k - \<tau> \<sigma> i)" if "i + p \<le> k" "p < length xs" for k
  proof -
    have "\<not> PL (xs ! p)"
      using that(2) unfolding p_def by (rule nth_length_takeWhile)
    then have "memL I (\<tau> \<sigma> (i + p) - \<tau> \<sigma> i)"
      using PL_ts[OF that(2)] by simp
    then show ?thesis
      by (rule memL_mono) (simp add: diff_le_mono that(1))
  qed
  have lt_q: "memR I (\<tau> \<sigma> (i + p + k) - \<tau> \<sigma> i)" if "k < q" for k
  proof -
    have "PR (takeWhile PR (drop p xs) ! k)"
      using that unfolding q_def by (meson nth_mem set_takeWhileD)
    then have "PR (xs ! (p + k))"
      using that q_le unfolding q_def by (simp add: takeWhile_nth)
    then show ?thesis
      using PR_ts[of "p + k"] that q_le by (simp add: add.assoc)
  qed
  have ge_q: "\<not> memR I (\<tau> \<sigma> k - \<tau> \<sigma> i)" if "i + p + q \<le> k" for k
  proof (cases "p + q < length xs")
    case True
    have "\<not> PR (drop p xs ! q)"
      using True unfolding q_def by (intro nth_length_takeWhile) (simp add: q_def)
    then have "\<not> memR I (\<tau> \<sigma> (i + p + q) - \<tau> \<sigma> i)"
      using PR_ts[OF True] True by (simp add: add.assoc)
    then show ?thesis
      using that by (meson diff_le_mono memR_antimono \<tau>_mono)
  next
    case False
    then show ?thesis
      using that win[of k] q_le by fastforce
  qed
  have mem_iff: "mem I (\<tau> \<sigma> k - \<tau> \<sigma> i) \<longleftrightarrow> i + p \<le> k \<and> k < i + p + q" if "i \<le> k" for k
  proof
    assume mem: "mem I (\<tau> \<sigma> k - \<tau> \<sigma> i)"
    then have "k < i + length xs"
      using win by auto
    show "i + p \<le> k \<and> k < i + p + q"
    proof
      show "i + p \<le> k"
        using lt_p[of "k - i"] mem that by (cases "k - i < p") auto
      show "k < i + p + q"
        using ge_q[of k] mem by (cases "i + p + q \<le> k") auto
    qed
  next
    assume k: "i + p \<le> k \<and> k < i + p + q"
    then have "p < length xs"
      using q_le by linarith
    with k show "mem I (\<tau> \<sigma> k - \<tau> \<sigma> i)"
      using ge_p[of k] lt_q[of "k - i - p"] by auto
  qed
  have rv0: "release_verdict args xs = (if takeWhile PR (dropWhile PL xs) = [] then ([], unit_table)
      else (args_R args, foldr (\<lambda>(_, l, _) X. l \<union> X) (takeWhile PL xs) empty_table \<union>
        rel_alive (takeWhile PR (dropWhile PL xs))))"
    unfolding xs PL_def PR_def release_verdict_Cons Let_def args_ivl t0 by (rule refl)
  have empty_iff: "take q (drop p xs) = [] \<longleftrightarrow> q = 0"
    using q_le by auto
  have rv: "release_verdict args xs = (if q = 0 then ([], unit_table)
      else (args_R args, foldr (\<lambda>(_, l, _) X. l \<union> X) (take p xs) empty_table \<union> rel_alive (take q (drop p xs))))"
    unfolding rv0 pre ys win_eq empty_iff ..
  show ?thesis
  proof (cases "q = 0")
    case True
    then have none: "\<forall>k\<ge>i. \<not> mem I (\<tau> \<sigma> k - \<tau> \<sigma> i)"
      using mem_iff by auto
    then show ?thesis
      unfolding rv if_P[OF True] fst_conv snd_conv wf_rdfvs_def
      by (auto intro!: qtable_unit_table)
  next
    case False
    have some: "\<not> (\<forall>k\<ge>i. \<not> mem I (\<tau> \<sigma> k - \<tau> \<sigma> i))"
    proof
      assume "\<forall>k\<ge>i. \<not> mem I (\<tau> \<sigma> k - \<tau> \<sigma> i)"
      then show False
        using mem_iff[of "i + p"] False by auto
    qed
    have fvl: "Formula.fv_list (Formula.Release \<phi> I \<psi>) = Formula.fv_list \<psi>"
      using fv by (simp add: cols_union_subset)
    let ?cs = "Formula.fv_list \<psi>"
    let ?L = "\<lambda>k v. Formula.sat \<sigma> V (val n ?cs v) k \<phi>"
    let ?Q = "\<lambda>k v. Formula.sat \<sigma> V (val n ?cs v) k \<psi>"
    have q1: "qtable ?cs (mem_restr R ?cs) (\<lambda>v. \<exists>k\<in>{i..<i + p}. ?L k v)
        (foldr (\<lambda>(_, l, _) X. l \<union> X) (take p xs) empty_table)"
      using qtable_foldr_left[of "take p xs" ?cs "mem_restr R ?cs" ?L i]
        wf_and_release_aux_nth(2)[OF aux] p_le
      by (simp add: min_absorb2)
    have q2: "qtable ?cs (mem_restr R ?cs) (\<lambda>v. \<forall>j\<in>{i + p..<i + p + q}. ?Q j v \<or> (\<exists>k\<in>{i + p..<j}. ?L k v))
        (rel_alive (take q (drop p xs)))"
      using qtable_rel_alive[of "take q (drop p xs)" ?cs "mem_restr R ?cs" ?L "i + p" ?Q]
        wf_and_release_aux_nth(2,3)[OF aux] q_le False
      by (simp add: min_absorb1 add.assoc)
    have sat: "Formula.sat \<sigma> V (val n ?cs v) i (Formula.Release \<phi> I \<psi>) \<longleftrightarrow>
        (\<exists>k\<in>{i..<i + p}. ?L k v) \<or> (\<forall>j\<in>{i + p..<i + p + q}. ?Q j v \<or> (\<exists>k\<in>{i + p..<j}. ?L k v))" for v
    proof -
      have "Formula.sat \<sigma> V (val n ?cs v) i (Formula.Release \<phi> I \<psi>) \<longleftrightarrow>
          (\<forall>j\<ge>i. mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) \<longrightarrow> ?Q j v \<or> (\<exists>k\<in>{i..<j}. ?L k v))"
        by simp
      also have "\<dots> \<longleftrightarrow> (\<forall>j\<in>{i + p..<i + p + q}. ?Q j v \<or> (\<exists>k\<in>{i..<j}. ?L k v))"
      proof
        assume A: "\<forall>j\<ge>i. mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) \<longrightarrow> ?Q j v \<or> (\<exists>k\<in>{i..<j}. ?L k v)"
        show "\<forall>j\<in>{i + p..<i + p + q}. ?Q j v \<or> (\<exists>k\<in>{i..<j}. ?L k v)"
        proof
          fix j
          assume j: "j \<in> {i + p..<i + p + q}"
          then have "i \<le> j" "mem I (\<tau> \<sigma> j - \<tau> \<sigma> i)"
            using mem_iff[of j] by auto
          with A show "?Q j v \<or> (\<exists>k\<in>{i..<j}. ?L k v)"
            by blast
        qed
      next
        assume B: "\<forall>j\<in>{i + p..<i + p + q}. ?Q j v \<or> (\<exists>k\<in>{i..<j}. ?L k v)"
        show "\<forall>j\<ge>i. mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) \<longrightarrow> ?Q j v \<or> (\<exists>k\<in>{i..<j}. ?L k v)"
          using B mem_iff by auto
      qed
      also have "\<dots> \<longleftrightarrow> (\<exists>k\<in>{i..<i + p}. ?L k v) \<or> (\<forall>j\<in>{i + p..<i + p + q}. ?Q j v \<or> (\<exists>k\<in>{i + p..<j}. ?L k v))"
        by (rule release_split) simp
      finally show ?thesis .
    qed
    show ?thesis
      unfolding rv if_not_P[OF False] fst_conv snd_conv wf_rdfvs_def if_not_P[OF some] fvl args_R
      by (intro conjI refl qtable_union[OF q1 q2]) (simp only: sat)
  qed
qed


subsection \<open> Evaluation step \<close>

lemma progress_Release_le: "progress \<sigma> P (Formula.Release \<phi> I \<psi>) j \<le> min (progress \<sigma> P \<phi> j) (progress \<sigma> P \<psi> j)"
  by (auto simp: trans_le_add1 intro!: cInf_lower)

lemma update_and_release:
  assumes q1: "list_all2 (\<lambda>i. sat_table \<sigma> V n R (Formula.fv_list \<phi>) i \<phi>)
      [progress \<sigma> P \<phi> j..<progress \<sigma> P' \<phi> (j + \<delta>)] xs"
    and q2: "list_all2 (\<lambda>i. sat_table \<sigma> V n R (Formula.fv_list \<psi>) i \<psi>)
      [progress \<sigma> P \<psi> j..<progress \<sigma> P' \<psi> (j + \<delta>)] ys"
    and eq1: "mbuf2t_take (\<lambda>l r u aux. aux @ [(u, reorder (args_R args) (args_L args) l, r)]) aux
      (mbuf2_add xs ys buf) t (nts @ map (\<tau> \<sigma>) [j ..< j + \<delta>]) = (aux', buf', nt, nts')"
    and eq2: "eval_and_release args nt aux' = (zs, aux'')"
    and wf_envs: "wf_envs S \<sigma> j \<delta> P P' V db"
    and fv: "Formula.fv \<phi> = Formula.fv \<psi>"
    and buf: "wf_mbuf2' \<sigma> P V j n R \<phi> \<psi> buf"
    and nts: "wf_ts \<sigma> P j \<phi> \<psi> nts"
    and aux: "wf_and_release_aux \<sigma> V n R \<phi> \<psi> aux (progress \<sigma> P (Formula.Release \<phi> I \<psi>) j)"
    and args_ivl: "args_ivl args = I"
    and args_L: "args_L args = Formula.fv_list \<phi>"
    and args_R: "args_R args = Formula.fv_list \<psi>"
    and t: "t = (if j = 0 then 0 else \<tau> \<sigma> (min (j - 1) (min (progress \<sigma> P \<phi> j) (progress \<sigma> P \<psi> j))))"
    and length_aux: "progress \<sigma> P (Formula.Release \<phi> I \<psi>) j + length aux =
      min (progress \<sigma> P \<phi> j) (progress \<sigma> P \<psi> j)"
    and nts_snoc: "list_all2 (\<lambda>i t. t = \<tau> \<sigma> i)
      [min (progress \<sigma> P \<phi> j) (progress \<sigma> P \<psi> j)..< j + \<delta>] (nts @ map (\<tau> \<sigma>) [j ..< j + \<delta>])"
  shows "wf_and_release_aux \<sigma> V n R \<phi> \<psi> aux'' (progress \<sigma> P' (Formula.Release \<phi> I \<psi>) (j + \<delta>)) \<and>
    progress \<sigma> P' (Formula.Release \<phi> I \<psi>) (j + \<delta>) + length aux'' =
      min (progress \<sigma> P' \<phi> (j + \<delta>)) (progress \<sigma> P' \<psi> (j + \<delta>)) \<and>
    list_all2 (\<lambda>i (dfvs, r). wf_rdfvs dfvs \<sigma> I i (Formula.Release \<phi> I \<psi>) \<and>
        sat_table \<sigma> V n R dfvs i (Formula.Release \<phi> I \<psi>) r)
      [progress \<sigma> P (Formula.Release \<phi> I \<psi>) j..<progress \<sigma> P' (Formula.Release \<phi> I \<psi>) (j + \<delta>)] zs \<and>
    nt = (if j + \<delta> = 0 then 0 else \<tau> \<sigma> (min (j + \<delta> - 1)
      (min (progress \<sigma> P' \<phi> (j + \<delta>)) (progress \<sigma> P' \<psi> (j + \<delta>)))))"
proof -
  define ne where "ne \<equiv> progress \<sigma> P (Formula.Release \<phi> I \<psi>) j"
  define e' where "e' \<equiv> progress \<sigma> P' (Formula.Release \<phi> I \<psi>) (j + \<delta>)"
  let ?m = "min (progress \<sigma> P \<phi> j) (progress \<sigma> P \<psi> j)"
  let ?m' = "min (progress \<sigma> P' \<phi> (j + \<delta>)) (progress \<sigma> P' \<psi> (j + \<delta>))"
  have update1: "wf_and_release_aux \<sigma> V n R \<phi> \<psi> aux' ne \<and> ne + length aux' = ?m'"
    using q1 q2 nts_snoc length_aux aux
    by (elim mbuf2t_take_add_induct'[where j'="j + \<delta>", OF eq1 wf_envs_P_simps[OF wf_envs] buf])
      (auto simp: ne_def args_L args_R intro!: wf_and_release_aux_snoc sat_table_reorder_left[OF _ fv])
  then have wf_aux': "wf_and_release_aux \<sigma> V n R \<phi> \<psi> aux' ne" and len': "ne + length aux' = ?m'"
    by blast+
  have nts': "wf_ts \<sigma> P' (j + \<delta>) \<phi> \<psi> nts'"
    using q1 q2 wf_envs nts_snoc
    unfolding wf_ts_def
    by (intro mbuf2t_take_eqD(2)[OF eq1]) (auto intro: wf_mbuf2_add buf[unfolded wf_mbuf2'_def])
  have nt: "nt = (if j + \<delta> = 0 then 0 else \<tau> \<sigma> (min (j + \<delta> - 1) ?m'))"
  proof -
    from nts have nts_rel: "list_all2 (\<lambda>i t. t = \<tau> \<sigma> i) [?m..<j] nts"
      unfolding wf_ts_def .
    from nts' have nts'_rel: "list_all2 (\<lambda>i t. t = \<tau> \<sigma> i) [?m'..<j + \<delta>] nts'"
      unfolding wf_ts_def .
    show ?thesis
    proof (cases "nts' = []")
      case False
      with nts'_rel have "hd nts' = \<tau> \<sigma> ?m'" "?m' < j + \<delta>"
        by (rule list_all2_hdD)+
      then have "j + \<delta> \<noteq> 0" "min (j + \<delta> - 1) ?m' = ?m'"
        by linarith+
      with \<open>hd nts' = \<tau> \<sigma> ?m'\<close> False show ?thesis
        unfolding mbuf2t_take_nt[OF eq1] by (simp only: hd_append if_False if_not_P)
    next
      case True
      with nts'_rel have "j + \<delta> \<le> ?m'"
        by auto
      show ?thesis
      proof (cases "\<delta> = 0")
        case False
        with \<open>j + \<delta> \<le> ?m'\<close> have "j + \<delta> \<noteq> 0" "min (j + \<delta> - 1) ?m' = j + \<delta> - 1"
          by linarith+
        with False show ?thesis
          unfolding mbuf2t_take_nt[OF eq1] \<open>nts' = []\<close>
          by (simp only: if_not_P) (simp add: hd_append hd_rev last_map)
      next
        case True
        show ?thesis
        proof (cases "nts = []")
          case False
          with nts_rel have "last nts = \<tau> \<sigma> (j - 1)" "?m < j"
            by (rule list_all2_lastD list_all2_hdD(2))+
          with \<open>j + \<delta> \<le> ?m'\<close> \<open>\<delta> = 0\<close> have "j + \<delta> \<noteq> 0" "min (j + \<delta> - 1) ?m' = j - 1"
            by linarith+
          with False \<open>last nts = \<tau> \<sigma> (j - 1)\<close> \<open>\<delta> = 0\<close> show ?thesis
            unfolding mbuf2t_take_nt[OF eq1] \<open>nts' = []\<close>
            by (simp only: if_not_P) (simp add: hd_append hd_rev)
        next
          case True
          with nts_rel have "j \<le> ?m"
            by auto
          with \<open>j + \<delta> \<le> ?m'\<close> \<open>\<delta> = 0\<close> have "min (j - 1) ?m = j - 1" "min (j + \<delta> - 1) ?m' = j - 1"
            by linarith+
          with True \<open>\<delta> = 0\<close> show ?thesis
            unfolding mbuf2t_take_nt[OF eq1] \<open>nts' = []\<close> t
            by (simp only: add_0_right upt_conv_Nil[OF order.refl] list.map(1) rev.simps(1)
                append_Nil list.sel(1))
        qed
      qed
    qed
  qed
  have nonzero: "j + \<delta> \<noteq> 0" if "\<not> memR I (nt - \<tau> \<sigma> i)" for i
    using that by (auto simp: nt split: if_splits)
  have prog_le: "e' \<le> i" if "memR I (nt - \<tau> \<sigma> i)" for i
  proof -
    have "\<forall>k. k < j + \<delta> \<and> k \<le> ?m' \<longrightarrow> memR I (\<tau> \<sigma> k - \<tau> \<sigma> i)"
    proof (intro allI impI)
      fix k
      assume k: "k < j + \<delta> \<and> k \<le> ?m'"
      then have "\<tau> \<sigma> k \<le> nt"
        by (auto simp: nt intro!: \<tau>_mono)
      then show "memR I (\<tau> \<sigma> k - \<tau> \<sigma> i)"
        using that by (meson diff_le_mono memR_antimono)
    qed
    then show ?thesis
      unfolding e'_def progress_simps by (intro cInf_lower) auto
  qed
  have prog_Suc: "Suc i \<le> e'" if "\<not> memR I (nt - \<tau> \<sigma> i)" for i
  proof -
    let ?X = "{i. \<forall>k. k < j + \<delta> \<and> k \<le> ?m' \<longrightarrow> memR I (\<tau> \<sigma> k - \<tau> \<sigma> i)}"
    let ?min = "min (j + \<delta> - 1) ?m'"
    have "?X \<noteq> {}"
      by (auto intro!: exI[of _ "j + \<delta>"])
    have "j + \<delta> \<noteq> 0"
      by (rule nonzero[OF that])
    show ?thesis
      unfolding e'_def progress_simps
    proof (rule cInf_greatest[OF \<open>?X \<noteq> {}\<close>])
      fix x
      assume "x \<in> ?X"
      show "Suc i \<le> x"
      proof (rule ccontr)
        assume "\<not> Suc i \<le> x"
        then have "\<tau> \<sigma> x \<le> \<tau> \<sigma> i"
          by (intro \<tau>_mono) simp
        have "?min < j + \<delta>" "?min \<le> ?m'"
          using \<open>j + \<delta> \<noteq> 0\<close> by linarith+
        with \<open>x \<in> ?X\<close> have "memR I (\<tau> \<sigma> ?min - \<tau> \<sigma> x)"
          by blast
        then have "memR I (nt - \<tau> \<sigma> i)"
          unfolding nt if_not_P[OF \<open>j + \<delta> \<noteq> 0\<close>]
          by (rule memR_antimono) (rule diff_le_mono2[OF \<open>\<tau> \<sigma> x \<le> \<tau> \<sigma> i\<close>])
        with that show False
          by contradiction
      qed
    qed
  qed
  have window: "k < ?m'" if "\<not> memR I (nt - \<tau> \<sigma> i)" "memR I (\<tau> \<sigma> k - \<tau> \<sigma> i)" for i k
  proof -
    have "j + \<delta> \<noteq> 0"
      by (rule nonzero[OF that(1)])
    have "\<tau> \<sigma> k < nt"
    proof (rule ccontr)
      assume "\<not> \<tau> \<sigma> k < nt"
      then have "nt - \<tau> \<sigma> i \<le> \<tau> \<sigma> k - \<tau> \<sigma> i"
        by simp
      with that show False
        by (meson memR_antimono)
    qed
    then have "k < min (j + \<delta> - 1) ?m'"
      unfolding nt if_not_P[OF \<open>j + \<delta> \<noteq> 0\<close>] by (rule less_\<tau>D)
    then show ?thesis
      by simp
  qed
  define k where "k = length (takeWhile (\<lambda>(t, _). \<not> memR (args_ivl args) (nt - t)) aux')"
  have zs: "zs = map (\<lambda>i. release_verdict args (drop i aux')) [0..<k]" and aux'': "aux'' = drop k aux'"
    using eq2 by (simp_all add: eval_and_release_def k_def Let_def)
  have k_le: "k \<le> length aux'"
    unfolding k_def by (rule length_takeWhile_le)
  have ts': "fst (aux' ! i) = \<tau> \<sigma> (ne + i)" if "i < length aux'" for i
    using wf_and_release_aux_nth(1)[OF wf_aux' that, of "fst (aux' ! i)"] by (cases "aux' ! i") auto
  have before: "\<not> memR I (nt - \<tau> \<sigma> (ne + i))" if "i < k" for i
  proof -
    have "(\<lambda>(t, _). \<not> memR (args_ivl args) (nt - t)) (takeWhile (\<lambda>(t, _). \<not> memR (args_ivl args) (nt - t)) aux' ! i)"
      using that unfolding k_def by (meson nth_mem set_takeWhileD)
    then show ?thesis
      using that k_le ts'[of i] unfolding k_def args_ivl
      by (cases "aux' ! i") (simp add: takeWhile_nth)
  qed
  have ne_le: "ne \<le> e'"
    unfolding ne_def e'_def by (rule wf_envs_progress_mono[OF wf_envs])
  have e'_le: "e' \<le> ?m'"
    unfolding e'_def by (rule progress_Release_le)
  have e': "e' = ne + k"
  proof (rule antisym)
    show "ne + k \<le> e'"
      using prog_Suc[OF before, of "k - 1"] ne_le by (cases k) auto
    show "e' \<le> ne + k"
    proof (cases "k < length aux'")
      case True
      have "\<not> (\<lambda>(t, _). \<not> memR (args_ivl args) (nt - t)) (aux' ! k)"
        using True unfolding k_def by (rule nth_length_takeWhile)
      then have "memR I (nt - \<tau> \<sigma> (ne + k))"
        using ts'[OF True] args_ivl by (cases "aux' ! k") simp
      then show ?thesis
        by (rule prog_le)
    next
      case False
      then show ?thesis
        using k_le len' e'_le by simp
    qed
  qed
  have verdict: "case release_verdict args (drop i aux') of (dfvs, r) \<Rightarrow>
      wf_rdfvs dfvs \<sigma> I (ne + i) (Formula.Release \<phi> I \<psi>) \<and>
      sat_table \<sigma> V n R dfvs (ne + i) (Formula.Release \<phi> I \<psi>) r" if i: "i < k" for i
  proof -
    have "wf_and_release_aux \<sigma> V n R \<phi> \<psi> (drop i aux') (ne + i)"
      using wf_and_release_aux_drop[OF wf_aux', of i] i k_le by simp
    moreover have "x < ne + i + length (drop i aux')" if "memR I (\<tau> \<sigma> x - \<tau> \<sigma> (ne + i))" for x
      using window[OF before[OF i] that] len' i k_le by simp
    ultimately show ?thesis
      using release_verdict_sat[of \<sigma> V n R \<phi> \<psi> "drop i aux'" "ne + i" I args] args_ivl args_R fv
      by (auto split: prod.splits)
  qed
  have out: "list_all2 (\<lambda>i (dfvs, r). wf_rdfvs dfvs \<sigma> I i (Formula.Release \<phi> I \<psi>) \<and>
      sat_table \<sigma> V n R dfvs i (Formula.Release \<phi> I \<psi>) r) [ne..<e'] zs"
    unfolding list_all2_conv_all_nth e' zs using verdict by simp
  have len'': "e' + length aux'' = ?m'"
    using len' k_le by (simp add: aux'' e')
  show ?thesis
    using wf_and_release_aux_drop[OF wf_aux' k_le] out len'' nt
    unfolding aux''[symmetric] e'[symmetric] e'_def[symmetric] ne_def[symmetric]
    by (simp add: e')
qed

lemma mbufr2_take_add':
  assumes eq: "mbuf2_take f (mbuf2_add xs ys buf) = (zs, buf')"
    and pre: "wf_mbufr2' \<sigma> P V j n R \<alpha> \<phi> I \<psi> buf"
    and rm: "rel_mapping (\<le>) P P'"
    and bounded: "pred_mapping (\<lambda>x. x \<le> j) P" "pred_mapping (\<lambda>x. x \<le> j') P'"
    and xs: "list_all2 (\<lambda>i r. sat_table \<sigma> V n R (Formula.fv_list \<alpha>) i \<alpha> r)
      [progress \<sigma> P \<alpha> j..<progress \<sigma> P' \<alpha> j'] xs"
    and ys: "list_all2 (\<lambda>i (dfvs, r). wf_rdfvs dfvs \<sigma> I i (Formula.Release \<phi> I \<psi>) \<and>
        sat_table \<sigma> V n R dfvs i (Formula.Release \<phi> I \<psi>) r)
      [progress \<sigma> P (Formula.Release \<phi> I \<psi>) j..<progress \<sigma> P' (Formula.Release \<phi> I \<psi>) j'] ys"
    and "j \<le> j'"
  shows "wf_mbufr2' \<sigma> P' V j' n R \<alpha> \<phi> I \<psi> buf'"
    and "list_all2 (\<lambda>i Z. \<exists>X V_Y Y.
      sat_table \<sigma> V n R (Formula.fv_list \<alpha>) i \<alpha> X \<and>
      wf_rdfvs V_Y \<sigma> I i (Formula.Release \<phi> I \<psi>) \<and> sat_table \<sigma> V n R V_Y i (Formula.Release \<phi> I \<psi>) Y \<and>
      Z = f X (V_Y, Y))
      [min (progress \<sigma> P \<alpha> j) (progress \<sigma> P (Formula.Release \<phi> I \<psi>) j)..<
       min (progress \<sigma> P' \<alpha> j') (progress \<sigma> P' (Formula.Release \<phi> I \<psi>) j')] zs"
proof -
  have progress:
    "progress \<sigma> P \<alpha> j \<le> progress \<sigma> P' \<alpha> j'"
    "progress \<sigma> P (Formula.Release \<phi> I \<psi>) j \<le> progress \<sigma> P' (Formula.Release \<phi> I \<psi>) j'"
    using progress_mono_gen[OF \<open>j \<le> j'\<close> bounded rm]
      progress_mono_gen[OF \<open>j \<le> j'\<close> bounded rm, of _ "Formula.Release \<phi> I \<psi>"] .
  have wf_add: "wf_mbuf2 (min (progress \<sigma> P \<alpha> j) (progress \<sigma> P (Formula.Release \<phi> I \<psi>) j))
      (progress \<sigma> P' \<alpha> j') (progress \<sigma> P' (Formula.Release \<phi> I \<psi>) j')
      (\<lambda>i. sat_table \<sigma> V n R (Formula.fv_list \<alpha>) i \<alpha>)
      (\<lambda>i (dfvs, r). wf_rdfvs dfvs \<sigma> I i (Formula.Release \<phi> I \<psi>) \<and>
        sat_table \<sigma> V n R dfvs i (Formula.Release \<phi> I \<psi>) r) (mbuf2_add xs ys buf)"
    using wf_mbuf2_add[OF pre[unfolded wf_mbufr2'_def] xs ys progress]
    by auto
  show "wf_mbufr2' \<sigma> P' V j' n R \<alpha> \<phi> I \<psi> buf'"
    "list_all2 (\<lambda>i Z. \<exists>X V_Y Y.
      sat_table \<sigma> V n R (Formula.fv_list \<alpha>) i \<alpha> X \<and>
      wf_rdfvs V_Y \<sigma> I i (Formula.Release \<phi> I \<psi>) \<and> sat_table \<sigma> V n R V_Y i (Formula.Release \<phi> I \<psi>) Y \<and>
      Z = f X (V_Y, Y))
      [min (progress \<sigma> P \<alpha> j) (progress \<sigma> P (Formula.Release \<phi> I \<psi>) j)..<
       min (progress \<sigma> P' \<alpha> j') (progress \<sigma> P' (Formula.Release \<phi> I \<psi>) j')] zs"
    unfolding wf_mbufr2'_def
    using mbuf2_take_eqD[OF eq wf_add]
    by auto
qed

(*<*)
end
(*>*)
