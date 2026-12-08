(*<*)
theory Letrec_Linear
  imports Safety
begin
(*>*)

section \<open>Linear recursive definitions\<close>

text \<open>The monitor computes the table of a recursively defined predicate at a time point by
  iterating its body from the empty table.  If the body distributes over unions of the predicate's
  table at the current time point, each round needs to evaluate the body only on the tuples the
  previous round added.  The check below establishes this syntactically: a formula is constant if
  it refers to the predicates of @{term S} only at earlier time points and to those of @{term C} at
  no later one; it is linear if, in addition, every conjunction has at most one part that is not
  constant.  Definitions are followed: a predicate defined by a constant formula joins @{term C},
  one defined by a linear formula joins @{term S}.\<close>

definition lconst :: "(Formula.name \<times> nat) list \<Rightarrow> (Formula.name \<times> nat) list \<Rightarrow> 't Formula.formula \<Rightarrow> bool" where
  "lconst S C \<phi> \<longleftrightarrow> list_all (\<lambda>q. safe_letpast q \<phi> \<le> PastRec) S \<and> list_all (\<lambda>q. safe_letpast q \<phi> \<le> NonFutuRec) C"

definition lguard :: "(Formula.name \<times> nat) list \<Rightarrow> (Formula.name \<times> nat) list \<Rightarrow> 't Formula.formula \<Rightarrow> nat \<Rightarrow> nat" where
  "lguard S C \<phi> d = (if lconst S C \<phi> then 0 else max 1 d)"

definition lmul :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "lmul a b = (if a = 0 then b else if b = 0 then a else 2)"

fun ldeg :: "(Formula.name \<times> nat) list \<Rightarrow> (Formula.name \<times> nat) list \<Rightarrow> 't Formula.formula \<Rightarrow> nat" where
  "ldeg S C (Formula.Pred e ts) = lguard S C (Formula.Pred e ts :: 't Formula.formula) 1"
| "ldeg S C (Formula.Or \<alpha> \<beta>) = lguard S C (Formula.Or \<alpha> \<beta>) (max (ldeg S C \<alpha>) (ldeg S C \<beta>))"
| "ldeg S C (Formula.And \<alpha> \<beta>) = lguard S C (Formula.And \<alpha> \<beta>) (lmul (ldeg S C \<alpha>) (ldeg S C \<beta>))"
| "ldeg S C (Formula.Ands l) = lguard S C (Formula.Ands l) (foldr lmul (map (ldeg S C) l) 0)"
| "ldeg S C (Formula.Exists t \<alpha>) = lguard S C (Formula.Exists t \<alpha>) (ldeg S C \<alpha>)"
| "ldeg S C (Formula.Since \<alpha> I \<beta>) = lguard S C (Formula.Since \<alpha> I \<beta>)
     (if ldeg S C \<alpha> \<le> 1 \<and> ldeg S C \<beta> \<le> 1 then 1 else 2)"
| "ldeg S C (Formula.Let q \<alpha> \<beta>) = lguard S C (Formula.Let q \<alpha> \<beta>)
     (let qn = (q, Formula.nfv \<alpha>); d = ldeg S C \<alpha> in
      if d \<le> 1 then ldeg (if d = 1 then qn # removeAll qn S else removeAll qn S)
        (if d = 0 then qn # removeAll qn C else removeAll qn C) \<beta> else 2)"
| "ldeg S C \<phi> = lguard S C \<phi> 2"

definition letrec_linear :: "Formula.name \<times> nat \<Rightarrow> 't Formula.formula \<Rightarrow> bool" where
  "letrec_linear pn \<phi> \<longleftrightarrow> ldeg [pn] [] \<phi> \<le> 1"

lemma lguard_eq_0_iff: "lguard S C \<phi> d = 0 \<longleftrightarrow> lconst S C \<phi>"
  by (simp add: lguard_def)

lemma lguard_le_1_iff:
  "lguard S C \<phi> d \<le> 1 \<longleftrightarrow> lconst S C \<phi> \<or> d \<le> 1"
  "lguard S C \<phi> d \<le> Suc 0 \<longleftrightarrow> lconst S C \<phi> \<or> d \<le> Suc 0"
  by (simp_all add: lguard_def)

lemma ldeg_eq_0_iff: "ldeg S C \<phi> = 0 \<longleftrightarrow> lconst S C \<phi>"
  by (cases "(S, C, \<phi>)" rule: ldeg.cases) (simp_all add: lguard_eq_0_iff)

lemma lmul_le_1_iff:
  "lmul a b \<le> 1 \<longleftrightarrow> (a = 0 \<and> b \<le> 1) \<or> (a \<le> 1 \<and> b = 0)"
  "lmul a b \<le> Suc 0 \<longleftrightarrow> (a = 0 \<and> b \<le> Suc 0) \<or> (a \<le> Suc 0 \<and> b = 0)"
  by (auto simp: lmul_def)

lemma lmul_0_left: "lmul 0 b = b"
  by (simp add: lmul_def)

lemma lmul_eq_0_iff: "lmul a b = 0 \<longleftrightarrow> a = 0 \<and> b = 0"
  by (auto simp: lmul_def)

lemma foldr_lmul_eq_0: "foldr lmul xs 0 = 0 \<longleftrightarrow> (\<forall>x\<in>set xs. x = 0)"
  by (induct xs) (simp_all add: lmul_eq_0_iff)

lemma lconstD:
  "lconst S C \<phi> \<Longrightarrow> q \<in> set S \<Longrightarrow> safe_letpast q \<phi> \<le> PastRec"
  "lconst S C \<phi> \<Longrightarrow> q \<in> set C \<Longrightarrow> safe_letpast q \<phi> \<le> NonFutuRec"
  by (auto simp: lconst_def list_all_iff)

lemma PastRec_le_NonFutuRec: "x \<le> PastRec \<Longrightarrow> x \<le> NonFutuRec"
  by (cases x) simp_all

lemma lconst_nonfut: "q \<in> set S \<union> set C \<Longrightarrow> lconst S C \<phi> \<Longrightarrow> safe_letpast q \<phi> \<le> NonFutuRec"
  by (auto dest: lconstD intro: PastRec_le_NonFutuRec)

lemma foldr_lmul_le_1D: "foldr lmul xs 0 \<le> 1 \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<le> 1"
  by (induct xs) (auto simp: lmul_le_1_iff foldr_lmul_eq_0)

text \<open>A formula that is constant or linear refers to the predicates of the environment at no later
  time point.\<close>

lemma ldeg_nonfut: "ldeg S C \<phi> \<le> 1 \<Longrightarrow> q \<in> set S \<union> set C \<Longrightarrow> safe_letpast q \<phi> \<le> NonFutuRec"
proof (induction S C \<phi> arbitrary: q rule: ldeg.induct)
  case (1 S C e ts)
  then show ?case
    by auto
next
  case (2 S C \<alpha> \<beta>)
  show ?case
  proof (cases "lconst S C (Formula.Or \<alpha> \<beta>)")
    case True
    then show ?thesis
      by (rule lconst_nonfut[OF "2.prems"(2)])
  next
    case False
    with "2.prems"(1) have "ldeg S C \<alpha> \<le> 1" "ldeg S C \<beta> \<le> 1"
      by (simp_all add: lguard_def)
    with "2.IH" "2.prems"(2) show ?thesis
      by simp
  qed
next
  case (3 S C \<alpha> \<beta>)
  show ?case
  proof (cases "lconst S C (Formula.And \<alpha> \<beta>)")
    case True
    then show ?thesis
      by (rule lconst_nonfut[OF "3.prems"(2)])
  next
    case False
    with "3.prems"(1) have "ldeg S C \<alpha> \<le> 1" "ldeg S C \<beta> \<le> 1"
      by (auto simp: lguard_def lmul_le_1_iff)
    with "3.IH" "3.prems"(2) show ?thesis
      by simp
  qed
next
  case (4 S C l)
  show ?case
  proof (cases "lconst S C (Formula.Ands l)")
    case True
    then show ?thesis
      by (rule lconst_nonfut[OF "4.prems"(2)])
  next
    case False
    with "4.prems"(1) have f: "foldr lmul (map (ldeg S C) l) 0 \<le> 1"
      by (simp add: lguard_def)
    have "ldeg S C \<phi> \<le> 1" if "\<phi> \<in> set l" for \<phi>
      using foldr_lmul_le_1D[OF f, of "ldeg S C \<phi>"] that by simp
    with "4.IH" "4.prems"(2) show ?thesis
      by (simp add: Sup_rec_safety_le_iff)
  qed
next
  case (5 S C t \<alpha>)
  show ?case
  proof (cases "lconst S C (Formula.Exists t \<alpha>)")
    case True
    then show ?thesis
      by (rule lconst_nonfut[OF "5.prems"(2)])
  next
    case False
    with "5.prems"(1) have "ldeg S C \<alpha> \<le> 1"
      by (simp add: lguard_def)
    with "5.IH" "5.prems"(2) show ?thesis
      by simp
  qed
next
  case (6 S C \<alpha> I \<beta>)
  show ?case
  proof (cases "lconst S C (Formula.Since \<alpha> I \<beta>)")
    case True
    then show ?thesis
      by (rule lconst_nonfut[OF "6.prems"(2)])
  next
    case False
    with "6.prems"(1) have "ldeg S C \<alpha> \<le> 1" "ldeg S C \<beta> \<le> 1"
      by (auto simp: lguard_def split: if_splits)
    with "6.IH" "6.prems"(2) show ?thesis
      by (auto simp: mult_le_NonFutuRec_iff)
  qed
next
  case (7 S C q' \<alpha> \<beta>)
  let ?qn = "(q', Formula.nfv \<alpha>)"
  let ?d = "ldeg S C \<alpha>"
  let ?S' = "if ?d = 1 then ?qn # removeAll ?qn S else removeAll ?qn S"
  let ?C' = "if ?d = 0 then ?qn # removeAll ?qn C else removeAll ?qn C"
  show ?case
  proof (cases "lconst S C (Formula.Let q' \<alpha> \<beta>)")
    case True
    then show ?thesis
      by (rule lconst_nonfut[OF "7.prems"(2)])
  next
    case False
    with "7.prems"(1) have d: "?d \<le> 1" and \<beta>: "ldeg ?S' ?C' \<beta> \<le> 1"
      by (auto simp: lguard_def Let_def split: if_splits)
    have qn: "?qn \<in> set ?S' \<union> set ?C'"
      using d by auto
    have \<alpha>q: "safe_letpast q \<alpha> \<le> NonFutuRec"
      by (rule "7.IH"(1)[OF refl d "7.prems"(2)])
    have \<beta>qn: "safe_letpast ?qn \<beta> \<le> NonFutuRec"
      by (rule "7.IH"(2)[OF refl refl d \<beta> qn])
    have \<beta>q: "safe_letpast q \<beta> \<le> NonFutuRec" if "q \<noteq> ?qn"
      by (rule "7.IH"(2)[OF refl refl d \<beta>]) (use "7.prems"(2) that in auto)
    have "safe_letpast ?qn \<beta> * safe_letpast q \<alpha> \<le> NonFutuRec"
      using \<beta>qn \<alpha>q by (simp add: mult_le_NonFutuRec_iff)
    with \<beta>q show ?thesis
      by auto
  qed
qed (erule lconst_nonfut, simp add: lguard_le_1_iff)+

text \<open>The environments compared: @{term VZ} gives the predicates of @{term S} at the current time
  point at most the union of what @{term VX} and @{term VY} give them; at earlier time points, and
  for the predicates of @{term C} also at the current one, the three agree; other predicates are
  the same in all three.\<close>

definition lenvs :: "(Formula.name \<times> nat) list \<Rightarrow> (Formula.name \<times> nat) list \<Rightarrow> nat \<Rightarrow>
    (Formula.name \<times> nat \<rightharpoonup> Formula.env \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> (Formula.name \<times> nat \<rightharpoonup> Formula.env \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    (Formula.name \<times> nat \<rightharpoonup> Formula.env \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "lenvs S C i VX VY VZ \<longleftrightarrow>
    (\<forall>q\<in>set S. \<exists>fx fy fz. VX q = Some fx \<and> VY q = Some fy \<and> VZ q = Some fz \<and>
      (\<forall>u k. k < i \<longrightarrow> fx u k = fz u k \<and> fy u k = fz u k) \<and> (\<forall>u. fz u i \<longrightarrow> fx u i \<or> fy u i)) \<and>
    (\<forall>q\<in>set C. \<exists>fx fy fz. VX q = Some fx \<and> VY q = Some fy \<and> VZ q = Some fz \<and>
      (\<forall>u k. k \<le> i \<longrightarrow> fx u k = fz u k \<and> fy u k = fz u k)) \<and>
    (\<forall>q. q \<notin> set S \<union> set C \<longrightarrow> VX q = VZ q \<and> VY q = VZ q)"

lemma sat_subst_list:
  assumes "\<And>q. q \<notin> set F \<Longrightarrow> V1 q = V2 q"
    and "\<And>q. q \<in> set F \<Longrightarrow> \<exists>f g. V1 q = Some f \<and> V2 q = Some g \<and> safe_letpast q \<phi> \<le> NonFutuRec \<and>
      (\<forall>u k. k < i \<longrightarrow> f u k = g u k) \<and> (safe_letpast q \<phi> = NonFutuRec \<longrightarrow> (\<forall>u. f u i = g u i))"
  shows "Formula.sat \<sigma> V1 v i \<phi> = Formula.sat \<sigma> V2 v i \<phi>"
  using assms
proof (induction F arbitrary: V1)
  case Nil
  then have "V1 = V2"
    by auto
  then show ?case
    by simp
next
  case (Cons q F)
  from Cons.prems(2)[of q] obtain f g where fg: "V1 q = Some f" "V2 q = Some g"
    "safe_letpast q \<phi> \<le> NonFutuRec" "\<forall>u k. k < i \<longrightarrow> f u k = g u k"
    "safe_letpast q \<phi> = NonFutuRec \<longrightarrow> (\<forall>u. f u i = g u i)"
    by auto
  let ?V1 = "V1(q := V2 q)"
  have "Formula.sat \<sigma> (V1(q \<mapsto> f)) v i \<phi> = Formula.sat \<sigma> (V1(q \<mapsto> g)) v i \<phi>"
  proof (rule V_subst_letpast_gen[OF fg(3)])
    show "f u j = g u j" if "safe_letpast q \<phi> = NonFutuRec" "j \<le> i" for u j
      using fg(4,5) that by (cases "j = i") auto
    show "f u j = g u j" if "j < i" for u j
      using fg(4) that by auto
  qed
  moreover have "V1(q \<mapsto> f) = V1" "V1(q \<mapsto> g) = ?V1"
    using fg(1,2) by (auto simp: fun_eq_iff)
  moreover have "Formula.sat \<sigma> ?V1 v i \<phi> = Formula.sat \<sigma> V2 v i \<phi>"
  proof (rule Cons.IH)
    show "?V1 q' = V2 q'" if "q' \<notin> set F" for q'
      using Cons.prems(1)[of q'] that by auto
    show "\<exists>f g. ?V1 q' = Some f \<and> V2 q' = Some g \<and> safe_letpast q' \<phi> \<le> NonFutuRec \<and>
      (\<forall>u k. k < i \<longrightarrow> f u k = g u k) \<and> (safe_letpast q' \<phi> = NonFutuRec \<longrightarrow> (\<forall>u. f u i = g u i))"
      if "q' \<in> set F" for q'
    proof (cases "q' = q")
      case True
      with fg show ?thesis
        by auto
    next
      case False
      with Cons.prems(2)[of q'] that show ?thesis
        by auto
    qed
  qed
  ultimately show ?case
    by simp
qed

lemma lenvs_sat_eq:
  assumes envs: "lenvs S C i VX VY VZ"
    and nf: "\<And>q. q \<in> set S \<union> set C \<Longrightarrow> safe_letpast q \<phi> \<le> NonFutuRec"
    and now: "k < i \<or> (k = i \<and> lconst S C \<phi>)"
  shows "Formula.sat \<sigma> VZ v k \<phi> = Formula.sat \<sigma> VX v k \<phi> \<and> Formula.sat \<sigma> VZ v k \<phi> = Formula.sat \<sigma> VY v k \<phi>"
proof -
  note E = envs[unfolded lenvs_def]
  have S_past: "safe_letpast q \<phi> \<noteq> NonFutuRec" if "k = i" "lconst S C \<phi>" "q \<in> set S" for q
    using lconstD(1)[OF that(2,3)] by (cases "safe_letpast q \<phi>") simp_all
  have main: "Formula.sat \<sigma> VA v k \<phi> = Formula.sat \<sigma> VZ v k \<phi>"
    if A: "\<forall>q\<in>set S. \<exists>fa fz. VA q = Some fa \<and> VZ q = Some fz \<and>
        (\<forall>u k. k < i \<longrightarrow> fa u k = fz u k)"
      "\<forall>q\<in>set C. \<exists>fa fz. VA q = Some fa \<and> VZ q = Some fz \<and> (\<forall>u k. k \<le> i \<longrightarrow> fa u k = fz u k)"
      "\<forall>q. q \<notin> set S \<union> set C \<longrightarrow> VA q = VZ q" for VA
  proof (rule sat_subst_list[where F = "C @ S"])
    show "VA q = VZ q" if "q \<notin> set (C @ S)" for q
      using A(3)[rule_format, of q] that by auto
    show "\<exists>f g. VA q = Some f \<and> VZ q = Some g \<and> safe_letpast q \<phi> \<le> NonFutuRec \<and>
      (\<forall>u k'. k' < k \<longrightarrow> f u k' = g u k') \<and> (safe_letpast q \<phi> = NonFutuRec \<longrightarrow> (\<forall>u. f u k = g u k))"
      if q: "q \<in> set (C @ S)" for q
    proof (cases "q \<in> set C")
      case True
      with A(2) obtain fa fz where "VA q = Some fa" "VZ q = Some fz" "\<forall>u k. k \<le> i \<longrightarrow> fa u k = fz u k"
        by blast
      with nf[of q] True now show ?thesis
        by auto
    next
      case False
      with q have qS: "q \<in> set S"
        by simp
      with A(1) obtain fa fz where fa: "VA q = Some fa" "VZ q = Some fz" "\<forall>u k. k < i \<longrightarrow> fa u k = fz u k"
        by blast
      show ?thesis
      proof (intro exI conjI allI impI)
        show "VA q = Some fa" "VZ q = Some fz"
          by (rule fa)+
        show "safe_letpast q \<phi> \<le> NonFutuRec"
          using nf qS by simp
        show "fa u k' = fz u k'" if "k' < k" for u k'
          using fa(3) now that by auto
        show "fa u k = fz u k" if "safe_letpast q \<phi> = NonFutuRec" for u
          using fa(3) now S_past[OF _ _ qS] that by auto
      qed
    qed
  qed
  have "Formula.sat \<sigma> VX v k \<phi> = Formula.sat \<sigma> VZ v k \<phi>"
    by (rule main) (use E in \<open>fastforce+\<close>)
  moreover have "Formula.sat \<sigma> VY v k \<phi> = Formula.sat \<sigma> VZ v k \<phi>"
    by (rule main) (use E in \<open>fastforce+\<close>)
  ultimately show ?thesis
    by simp
qed

lemma lenvs_sat_past:
  "lenvs S C i VX VY VZ \<Longrightarrow> ldeg S C \<phi> \<le> 1 \<Longrightarrow> k < i \<Longrightarrow>
    Formula.sat \<sigma> VZ v k \<phi> = Formula.sat \<sigma> VX v k \<phi> \<and> Formula.sat \<sigma> VZ v k \<phi> = Formula.sat \<sigma> VY v k \<phi>"
  by (rule lenvs_sat_eq) (auto intro: ldeg_nonfut)

lemma lenvs_sat_const:
  "lenvs S C i VX VY VZ \<Longrightarrow> ldeg S C \<phi> = 0 \<Longrightarrow>
    Formula.sat \<sigma> VZ v i \<phi> = Formula.sat \<sigma> VX v i \<phi> \<and> Formula.sat \<sigma> VZ v i \<phi> = Formula.sat \<sigma> VY v i \<phi>"
  by (rule lenvs_sat_eq) (auto simp: ldeg_eq_0_iff intro: lconst_nonfut)

lemma lenvs_Let:
  fixes \<alpha> :: "ty Formula.formula" and q :: Formula.name
  assumes envs: "lenvs S C i VX VY VZ" and d: "ldeg S C \<alpha> \<le> 1"
    and lin: "ldeg S C \<alpha> = 1 \<Longrightarrow> (\<And>u. Formula.sat \<sigma> VZ u i \<alpha> \<Longrightarrow> Formula.sat \<sigma> VX u i \<alpha> \<or> Formula.sat \<sigma> VY u i \<alpha>)"
  defines "qn \<equiv> (q, Formula.nfv \<alpha>)"
  shows "lenvs (if ldeg S C \<alpha> = 1 then qn # removeAll qn S else removeAll qn S)
    (if ldeg S C \<alpha> = 0 then qn # removeAll qn C else removeAll qn C) i
    (VX(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VX w j \<alpha>)) (VY(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VY w j \<alpha>))
    (VZ(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VZ w j \<alpha>))"
proof -
  note E = envs[unfolded lenvs_def]
  have past: "Formula.sat \<sigma> VX u k \<alpha> = Formula.sat \<sigma> VZ u k \<alpha> \<and> Formula.sat \<sigma> VY u k \<alpha> = Formula.sat \<sigma> VZ u k \<alpha>"
    if "k < i" for u k
    using lenvs_sat_past[OF envs d that, of \<sigma> u] by blast
  have now0: "Formula.sat \<sigma> VX u i \<alpha> = Formula.sat \<sigma> VZ u i \<alpha> \<and> Formula.sat \<sigma> VY u i \<alpha> = Formula.sat \<sigma> VZ u i \<alpha>"
    if "ldeg S C \<alpha> = 0" for u
    using lenvs_sat_const[OF envs that, of \<sigma> u] by blast
  have rest: "r \<noteq> qn \<and> r \<notin> set S \<union> set C"
    if "r \<notin> set (if ldeg S C \<alpha> = 1 then qn # removeAll qn S else removeAll qn S) \<union>
      set (if ldeg S C \<alpha> = 0 then qn # removeAll qn C else removeAll qn C)" for r
    using that d by (auto split: if_splits)
  show ?thesis
    unfolding lenvs_def
  proof (intro conjI ballI allI impI)
    fix r
    assume r: "r \<in> set (if ldeg S C \<alpha> = 1 then qn # removeAll qn S else removeAll qn S)"
    show "\<exists>fx fy fz. (VX(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VX w j \<alpha>)) r = Some fx \<and>
      (VY(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VY w j \<alpha>)) r = Some fy \<and> (VZ(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VZ w j \<alpha>)) r = Some fz \<and>
      (\<forall>u k. k < i \<longrightarrow> fx u k = fz u k \<and> fy u k = fz u k) \<and> (\<forall>u. fz u i \<longrightarrow> fx u i \<or> fy u i)"
    proof (cases "r = qn")
      case True
      with r have "ldeg S C \<alpha> = 1"
        by (auto split: if_splits)
      with True past lin show ?thesis
        by auto
    next
      case False
      with r E show ?thesis
        by (auto split: if_splits)
    qed
  next
    fix r
    assume r: "r \<in> set (if ldeg S C \<alpha> = 0 then qn # removeAll qn C else removeAll qn C)"
    show "\<exists>fx fy fz. (VX(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VX w j \<alpha>)) r = Some fx \<and>
      (VY(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VY w j \<alpha>)) r = Some fy \<and> (VZ(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VZ w j \<alpha>)) r = Some fz \<and>
      (\<forall>u k. k \<le> i \<longrightarrow> fx u k = fz u k \<and> fy u k = fz u k)"
    proof (cases "r = qn")
      case True
      with r have z: "ldeg S C \<alpha> = 0"
        by (auto split: if_splits)
      have "Formula.sat \<sigma> VX u k \<alpha> = Formula.sat \<sigma> VZ u k \<alpha> \<and> Formula.sat \<sigma> VY u k \<alpha> = Formula.sat \<sigma> VZ u k \<alpha>"
        if "k \<le> i" for u k
        using past[of k u] now0[OF z, of u] that by (cases "k = i") auto
      with True show ?thesis
        by auto
    next
      case False
      with r E show ?thesis
        by (auto split: if_splits)
    qed
  next
    fix r
    assume "r \<notin> set (if ldeg S C \<alpha> = 1 then qn # removeAll qn S else removeAll qn S) \<union>
      set (if ldeg S C \<alpha> = 0 then qn # removeAll qn C else removeAll qn C)"
    then have "r \<noteq> qn" "r \<notin> set S \<union> set C"
      using rest by blast+
    with E[THEN conjunct2, THEN conjunct2, rule_format, of r]
    show "(VX(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VX w j \<alpha>)) r = (VZ(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VZ w j \<alpha>)) r"
      by simp
  next
    fix r
    assume "r \<notin> set (if ldeg S C \<alpha> = 1 then qn # removeAll qn S else removeAll qn S) \<union>
      set (if ldeg S C \<alpha> = 0 then qn # removeAll qn C else removeAll qn C)"
    then have "r \<noteq> qn" "r \<notin> set S \<union> set C"
      using rest by blast+
    with E[THEN conjunct2, THEN conjunct2, rule_format, of r]
    show "(VY(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VY w j \<alpha>)) r = (VZ(qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VZ w j \<alpha>)) r"
      by simp
  qed
qed

lemma lenvs_lconst:
  "lenvs S C i VX VY VZ \<Longrightarrow> lconst S C \<phi> \<Longrightarrow> Formula.sat \<sigma> VZ v i \<phi> \<Longrightarrow> Formula.sat \<sigma> VX v i \<phi>"
proof -
  assume envs: "lenvs S C i VX VY VZ" and c: "lconst S C \<phi>" and z: "Formula.sat \<sigma> VZ v i \<phi>"
  from c have "ldeg S C \<phi> = 0"
    by (simp add: ldeg_eq_0_iff)
  from lenvs_sat_const[OF envs this, of \<sigma> v] z show "Formula.sat \<sigma> VX v i \<phi>"
    by simp
qed

lemma foldr_lmul_le_1:
  assumes "foldr lmul (map d l) 0 \<le> 1"
    and eq: "\<And>\<phi>. \<phi> \<in> set l \<Longrightarrow> d \<phi> = 0 \<Longrightarrow> Z \<phi> = X \<phi> \<and> Z \<phi> = Y \<phi>"
    and add: "\<And>\<phi>. \<phi> \<in> set l \<Longrightarrow> d \<phi> \<le> 1 \<Longrightarrow> Z \<phi> \<Longrightarrow> X \<phi> \<or> Y \<phi>"
    and Z: "\<forall>\<phi>\<in>set l. Z \<phi>"
  shows "(\<forall>\<phi>\<in>set l. X \<phi>) \<or> (\<forall>\<phi>\<in>set l. Y \<phi>)"
  using assms
proof (induction l)
  case (Cons a l)
  show ?case
  proof (cases "d a = 0")
    case True
    with Cons.prems(1) have "foldr lmul (map d l) 0 \<le> 1"
      by (simp add: lmul_0_left)
    with Cons.IH Cons.prems(2-4) have "(\<forall>\<phi>\<in>set l. X \<phi>) \<or> (\<forall>\<phi>\<in>set l. Y \<phi>)"
      by simp
    with Cons.prems(2)[of a] True Cons.prems(4) show ?thesis
      by auto
  next
    case False
    with Cons.prems(1) have "d a \<le> 1" "foldr lmul (map d l) 0 = 0"
      by (auto simp: lmul_le_1_iff)
    then have "\<forall>\<phi>\<in>set l. d \<phi> = 0"
      by (simp add: foldr_lmul_eq_0)
    with Cons.prems(2,4) have "\<forall>\<phi>\<in>set l. X \<phi> \<and> Y \<phi>"
      by auto
    moreover have "X a \<or> Y a"
      using Cons.prems(3)[of a] \<open>d a \<le> 1\<close> Cons.prems(4) by simp
    ultimately show ?thesis
      by auto
  qed
qed simp

text \<open>A linear formula holds in @{term VZ} only if it holds in @{term VX} or in @{term VY}.\<close>

lemma ldeg_sound:
  fixes \<phi> :: "ty Formula.formula"
  shows "lenvs S C i VX VY VZ \<Longrightarrow> ldeg S C \<phi> \<le> 1 \<Longrightarrow> Formula.sat \<sigma> VZ v i \<phi> \<Longrightarrow>
    Formula.sat \<sigma> VX v i \<phi> \<or> Formula.sat \<sigma> VY v i \<phi>"
proof (induction S C \<phi> arbitrary: VX VY VZ v rule: ldeg.induct)
  case (1 S C e ts)
  show ?case
  proof (cases "lconst S C (Formula.Pred e ts :: ty Formula.formula)")
    case True
    then have "ldeg S C (Formula.Pred e ts :: ty Formula.formula) = 0"
      by (simp add: lguard_eq_0_iff)
    from lenvs_sat_const[OF "1.prems"(1) this] "1.prems"(3) show ?thesis
      by simp
  next
    case False
    have "(e, length ts) \<in> set S"
    proof (rule ccontr)
      assume "(e, length ts) \<notin> set S"
      then have "lconst S C (Formula.Pred e ts :: ty Formula.formula)"
        by (auto simp: lconst_def list_all_iff)
      with False show False
        by simp
    qed
    with "1.prems"(1) obtain fx fy fz where "VX (e, length ts) = Some fx" "VY (e, length ts) = Some fy"
      "VZ (e, length ts) = Some fz" "\<forall>u. fz u i \<longrightarrow> fx u i \<or> fy u i"
      unfolding lenvs_def by blast
    with "1.prems"(3) show ?thesis
      by auto
  qed
next
  case (2 S C \<alpha> \<beta>)
  show ?case
  proof (cases "lconst S C (Formula.Or \<alpha> \<beta>)")
    case True
    then have "ldeg S C (Formula.Or \<alpha> \<beta>) = 0"
      by (simp add: lguard_eq_0_iff)
    from lenvs_sat_const[OF "2.prems"(1) this] "2.prems"(3) show ?thesis
      by simp
  next
    case False
    with "2.prems"(2) have a: "ldeg S C \<alpha> \<le> 1" and b: "ldeg S C \<beta> \<le> 1"
      by (simp_all add: lguard_def)
    with "2.IH"(1)[OF "2.prems"(1) a] "2.IH"(2)[OF "2.prems"(1) b] "2.prems"(3) show ?thesis
      by auto
  qed
next
  case (3 S C \<alpha> \<beta>)
  show ?case
  proof (cases "lconst S C (Formula.And \<alpha> \<beta>)")
    case True
    then have "ldeg S C (Formula.And \<alpha> \<beta>) = 0"
      by (simp add: lguard_eq_0_iff)
    from lenvs_sat_const[OF "3.prems"(1) this] "3.prems"(3) show ?thesis
      by simp
  next
    case False
    with "3.prems"(2) have "lmul (ldeg S C \<alpha>) (ldeg S C \<beta>) \<le> 1"
      by (simp add: lguard_def)
    then consider (a) "ldeg S C \<alpha> = 0" "ldeg S C \<beta> \<le> 1" | (b) "ldeg S C \<alpha> \<le> 1" "ldeg S C \<beta> = 0"
      by (auto simp: lmul_le_1_iff)
    then show ?thesis
    proof cases
      case a
      with lenvs_sat_const[OF "3.prems"(1) a(1)] "3.IH"(2)[OF "3.prems"(1) a(2)] "3.prems"(3) show ?thesis
        by auto
    next
      case b
      with lenvs_sat_const[OF "3.prems"(1) b(2)] "3.IH"(1)[OF "3.prems"(1) b(1)] "3.prems"(3) show ?thesis
        by auto
    qed
  qed
next
  case (4 S C l)
  show ?case
  proof (cases "lconst S C (Formula.Ands l)")
    case True
    then have "ldeg S C (Formula.Ands l) = 0"
      by (simp add: lguard_eq_0_iff)
    from lenvs_sat_const[OF "4.prems"(1) this] "4.prems"(3) show ?thesis
      by simp
  next
    case False
    with "4.prems"(2) have f: "foldr lmul (map (ldeg S C) l) 0 \<le> 1"
      by (simp add: lguard_def)
    have "(\<forall>\<phi>\<in>set l. Formula.sat \<sigma> VX v i \<phi>) \<or> (\<forall>\<phi>\<in>set l. Formula.sat \<sigma> VY v i \<phi>)"
    proof (rule foldr_lmul_le_1[OF f, where Z = "\<lambda>\<phi>. Formula.sat \<sigma> VZ v i \<phi>"])
      show "Formula.sat \<sigma> VZ v i \<phi> = Formula.sat \<sigma> VX v i \<phi> \<and> Formula.sat \<sigma> VZ v i \<phi> = Formula.sat \<sigma> VY v i \<phi>"
        if "ldeg S C \<phi> = 0" for \<phi>
        by (rule lenvs_sat_const[OF "4.prems"(1) that])
      show "Formula.sat \<sigma> VX v i \<phi> \<or> Formula.sat \<sigma> VY v i \<phi>"
        if "\<phi> \<in> set l" "ldeg S C \<phi> \<le> 1" "Formula.sat \<sigma> VZ v i \<phi>" for \<phi>
        by (rule "4.IH"[OF that(1) "4.prems"(1) that(2,3)])
      show "\<forall>\<phi>\<in>set l. Formula.sat \<sigma> VZ v i \<phi>"
        using "4.prems"(3) by simp
    qed
    then show ?thesis
      by simp
  qed
next
  case (5 S C t \<alpha>)
  show ?case
  proof (cases "lconst S C (Formula.Exists t \<alpha>)")
    case True
    then have "ldeg S C (Formula.Exists t \<alpha>) = 0"
      by (simp add: lguard_eq_0_iff)
    from lenvs_sat_const[OF "5.prems"(1) this] "5.prems"(3) show ?thesis
      by simp
  next
    case False
    with "5.prems"(2) have "ldeg S C \<alpha> \<le> 1"
      by (simp add: lguard_def)
    with "5.IH" "5.prems"(1,3) show ?thesis
      by fastforce
  qed
next
  case (6 S C \<alpha> I \<beta>)
  show ?case
  proof (cases "lconst S C (Formula.Since \<alpha> I \<beta>)")
    case True
    then have "ldeg S C (Formula.Since \<alpha> I \<beta>) = 0"
      by (simp add: lguard_eq_0_iff)
    from lenvs_sat_const[OF "6.prems"(1) this] "6.prems"(3) show ?thesis
      by simp
  next
    case False
    with "6.prems"(2) have d: "ldeg S C \<alpha> \<le> 1" "ldeg S C \<beta> \<le> 1"
      by (auto simp: lguard_def split: if_splits)
    from "6.prems"(3) obtain j where j: "j \<le> i" "mem I (\<tau> \<sigma> i - \<tau> \<sigma> j)" "Formula.sat \<sigma> VZ v j \<beta>"
      "\<forall>k\<in>{j<..i}. Formula.sat \<sigma> VZ v k \<alpha>"
      by auto
    note \<alpha>past = lenvs_sat_past[OF "6.prems"(1) d(1)]
    note \<beta>past = lenvs_sat_past[OF "6.prems"(1) d(2)]
    show ?thesis
    proof (cases "j = i")
      case True
      with j have \<beta>i: "Formula.sat \<sigma> VZ v i \<beta>" and m: "mem I (\<tau> \<sigma> i - \<tau> \<sigma> i)"
        by simp_all
      from "6.IH"(2)[OF d(1) "6.prems"(1) d(2) \<beta>i] show ?thesis
      proof
        assume "Formula.sat \<sigma> VX v i \<beta>"
        with m show ?thesis
          by (intro disjI1) (auto intro!: exI[of _ i])
      next
        assume "Formula.sat \<sigma> VY v i \<beta>"
        with m show ?thesis
          by (intro disjI2) (auto intro!: exI[of _ i])
      qed
    next
      case False
      with j(1) have ji: "j < i"
        by simp
      have \<alpha>i: "Formula.sat \<sigma> VX v i \<alpha> \<or> Formula.sat \<sigma> VY v i \<alpha>"
        using "6.IH"(1)[OF "6.prems"(1) d(1)] j(4) ji by auto
      have \<alpha>k: "Formula.sat \<sigma> VA v k \<alpha>" if "k \<in> {j<..<i}" "VA = VX \<or> VA = VY" for k VA
        using j(4) \<alpha>past[of k \<sigma> v] that by auto
      have \<beta>j: "Formula.sat \<sigma> VA v j \<beta>" if "VA = VX \<or> VA = VY" for VA
        using j(3) \<beta>past[OF ji, of \<sigma> v] that by auto
      have "\<forall>k\<in>{j<..i}. Formula.sat \<sigma> VA v k \<alpha>" if "Formula.sat \<sigma> VA v i \<alpha>" "VA = VX \<or> VA = VY" for VA
      proof
        fix k
        assume "k \<in> {j<..i}"
        with that \<alpha>k[of k VA] show "Formula.sat \<sigma> VA v k \<alpha>"
          by (cases "k = i") auto
      qed
      with \<alpha>i \<beta>j j(1,2) show ?thesis
        by auto
    qed
  qed
next
  case (7 S C q \<alpha> \<beta>)
  let ?qn = "(q, Formula.nfv \<alpha>)"
  let ?d = "ldeg S C \<alpha>"
  let ?S' = "if ?d = 1 then ?qn # removeAll ?qn S else removeAll ?qn S"
  let ?C' = "if ?d = 0 then ?qn # removeAll ?qn C else removeAll ?qn C"
  show ?case
  proof (cases "lconst S C (Formula.Let q \<alpha> \<beta>)")
    case True
    then have "ldeg S C (Formula.Let q \<alpha> \<beta>) = 0"
      by (simp add: lguard_eq_0_iff)
    from lenvs_sat_const[OF "7.prems"(1) this] "7.prems"(3) show ?thesis
      by simp
  next
    case False
    with "7.prems"(2) have d: "?d \<le> 1" and \<beta>: "ldeg ?S' ?C' \<beta> \<le> 1"
      by (auto simp: lguard_def Let_def split: if_splits)
    have envs': "lenvs ?S' ?C' i (VX(?qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VX w j \<alpha>)) (VY(?qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VY w j \<alpha>))
      (VZ(?qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VZ w j \<alpha>))"
      using "7.IH"(1)[OF refl "7.prems"(1) d] by (intro lenvs_Let[OF "7.prems"(1) d]) blast
    from "7.prems"(3) have "Formula.sat \<sigma> (VZ(?qn \<mapsto> \<lambda>w j. Formula.sat \<sigma> VZ w j \<alpha>)) v i \<beta>"
      by simp
    from "7.IH"(2)[OF refl refl d envs' \<beta> this] show ?thesis
      by (simp add: fun_upd_def)
  qed
qed (rule disjI1, erule lenvs_lconst, simp add: lguard_le_1_iff, assumption)+

text \<open>For the iteration: the body of a linear recursive definition distributes over unions of the
  predicate's table at the current time point.\<close>

lemma letrec_linear_union:
  fixes \<phi> :: "ty Formula.formula"
  assumes lin: "letrec_linear pn \<phi>"
    and sat: "Formula.sat \<sigma> (V(pn \<mapsto> \<lambda>u k. if k < i then L u k else k = i \<and> u \<in> X \<union> Y)) v i \<phi>"
  shows "Formula.sat \<sigma> (V(pn \<mapsto> \<lambda>u k. if k < i then L u k else k = i \<and> u \<in> X)) v i \<phi> \<or>
    Formula.sat \<sigma> (V(pn \<mapsto> \<lambda>u k. if k < i then L u k else k = i \<and> u \<in> Y)) v i \<phi>"
proof (rule ldeg_sound[OF _ lin[unfolded letrec_linear_def] sat])
  show "lenvs [pn] [] i (V(pn \<mapsto> \<lambda>u k. if k < i then L u k else k = i \<and> u \<in> X))
    (V(pn \<mapsto> \<lambda>u k. if k < i then L u k else k = i \<and> u \<in> Y))
    (V(pn \<mapsto> \<lambda>u k. if k < i then L u k else k = i \<and> u \<in> X \<union> Y))"
    by (auto simp: lenvs_def)
qed

(*<*)
end
(*>*)
