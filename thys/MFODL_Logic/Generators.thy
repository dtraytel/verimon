(*<*)
theory Generators
  imports Safety
begin
(*>*)

section \<open>Generators of recursively defined predicates\<close>

text \<open>A recursive definition @{term "Formula.LetRec p \<gamma> \<phi> \<psi>"} has a guard @{term \<gamma>}, which bounds the
  defined predicate by a table.  This theory computes a guard from the body: for every parameter of
  the predicate, the formulas that generate its values.  A value of a parameter either

  \<^item> comes from a subformula that does not refer to the predicate (the projection of that subformula
    to the variable is a generator),
  \<^item> is copied from the same parameter of the predicate at the current time point (which adds no
    value to those that the least fixpoint has anyway), or
  \<^item> is copied from a parameter of the predicate at an earlier time point (the projection of the
    predicate's earlier tuples is a generator).

  The conjunction of the parameters' generators, as a predicate that is defined by recursion on
  the earlier time points, is the inferred guard.  It holds for all tuples of the least fixpoint
  of the body alone (@{text inferred_guard_redundant}): the recursive definition with the
  inferred guard means the least fixpoint of its body.

  The analysis follows J. Schneider's unfinished one for MonPoly (branch @{text letrec2}), which
  classifies each variable as bound externally, in the past, directly by the predicate, or not at
  all, and aims at a finite set that contains the variable's values.  Here the classification
  yields the formulas that describe that set, and the monitor evaluates them.\<close>

subsection \<open>Projections\<close>

text \<open>The projection of a formula to its variable @{term y}, as a formula in the variable
  @{term tgt} of another frame: all variables of the formula are quantified, and @{term y} is equated
  with @{term tgt}.  A quantified variable must occur, so the indices that the formula skips are
  equated with @{term y}.  The types of the quantified variables are those of the frame
  @{term Ts}.\<close>

primrec fill :: "nat \<Rightarrow> nat \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "fill 0 y \<psi> = \<psi>"
| "fill (Suc g) y \<psi> = (if g \<in> Formula.fv \<psi> then fill g y \<psi>
     else Formula.And (fill g y \<psi>) (Formula.Eq (Formula.Var g) (Formula.Var y)))"

primrec exs :: "'t list \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "exs [] \<phi> = \<phi>"
| "exs (t # ts) \<phi> = Formula.Exists t (exs ts \<phi>)"

definition gproj :: "'t list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "gproj Ts y tgt \<psi> = (let M = Formula.nfv \<psi> in
     exs (rev (map (\<lambda>g. if g \<in> Formula.fv \<psi> then Ts ! g else Ts ! y) [0..<M]))
       (Formula.And (fill M y \<psi>) (Formula.Eq (Formula.Var (tgt + M)) (Formula.Var y))))"

lemma map_formula_fill[simp]:
  "formula.map_formula f (fill M y \<psi>) = fill M y (formula.map_formula f \<psi>)"
  by (induct M) simp_all

lemma map_formula_exs[simp]:
  "formula.map_formula f (exs ts \<phi>) = exs (map f ts) (formula.map_formula f \<phi>)"
  by (induct ts) simp_all

lemma map_formula_once[simp]:
  "formula.map_formula f (Formula.once I \<phi>) = Formula.once I (formula.map_formula f \<phi>)"
  by (simp add: Formula.once_def Formula.TT_def)

lemma sat_fill: "Formula.sat \<sigma> V v i (fill M y \<psi>) \<longleftrightarrow>
    Formula.sat \<sigma> V v i \<psi> \<and> (\<forall>g<M. g \<notin> Formula.fv \<psi> \<longrightarrow> v ! g = v ! y)"
  by (induct M) (auto simp: less_Suc_eq)

lemma sat_exs: "Formula.sat \<sigma> V v i (exs ts \<phi>) \<longleftrightarrow>
    (\<exists>zs. length zs = length ts \<and> Formula.sat \<sigma> V (zs @ v) i \<phi>)"
proof (induct ts arbitrary: v)
  case (Cons t ts)
  show ?case (is "?L = ?R")
  proof
    assume ?L
    then obtain z zs where "length zs = length ts" "Formula.sat \<sigma> V (zs @ z # v) i \<phi>"
      by (auto simp: Cons)
    then show ?R
      by (intro exI[of _ "zs @ [z]"]) simp
  next
    assume ?R
    then obtain zs where zs: "length zs = Suc (length ts)" "Formula.sat \<sigma> V (zs @ v) i \<phi>"
      by auto
    then obtain zs' z where "zs = zs' @ [z]"
      by (cases zs rule: rev_cases) auto
    with zs show ?L
      by (auto simp: Cons)
  qed
qed simp

lemma gproj_sat:
  fixes f :: "'t \<Rightarrow> ty"
  assumes "Formula.sat \<sigma> V v i (formula.map_formula f \<psi>)" "w ! tgt = v ! y" "y \<in> Formula.fv \<psi>"
  shows "Formula.sat \<sigma> V w i (formula.map_formula f (gproj Ts y tgt \<psi>))"
proof -
  let ?M = "Formula.nfv \<psi>"
  let ?zs = "map (\<lambda>g. if g \<in> Formula.fv \<psi> then v ! g else v ! y) [0..<?M]"
  have lt: "x < ?M" if "x \<in> Formula.fv \<psi>" for x
    using that fvi_less_nfv[of \<psi>] by blast
  have "Formula.sat \<sigma> V (?zs @ w) i (formula.map_formula f \<psi>) = Formula.sat \<sigma> V v i (formula.map_formula f \<psi>)"
    by (rule sat_fv_cong) (auto simp: nth_append lt)
  with assms(1) have 1: "Formula.sat \<sigma> V (?zs @ w) i (formula.map_formula f \<psi>)"
    by simp
  have 2: "\<forall>g<?M. g \<notin> Formula.fv \<psi> \<longrightarrow> (?zs @ w) ! g = (?zs @ w) ! y"
    using assms(3) by (auto simp: nth_append lt)
  have 3: "(?zs @ w) ! (tgt + ?M) = (?zs @ w) ! y"
    using assms(2,3) by (auto simp: nth_append lt)
  have "\<exists>zs. length zs = ?M \<and> Formula.sat \<sigma> V (zs @ w) i (fill ?M y (formula.map_formula f \<psi>)) \<and>
      (zs @ w) ! (tgt + ?M) = (zs @ w) ! y"
    by (rule exI[of _ ?zs]) (use 1 2 3 in \<open>simp add: sat_fill\<close>)
  then show ?thesis
    unfolding gproj_def Let_def by (simp add: sat_exs)
qed

subsection \<open>Generators of a variable\<close>

text \<open>The formulas that generate the values of the variable @{term x} of a subformula of the body,
  as formulas in the parameter @{term tgt}.  The mode says whether the subformula is evaluated at
  the time point of the definition or at an earlier one.  At an earlier time point, the predicate
  is known and generates like any other; at the current one, an occurrence with @{term x} as the
  parameter @{term tgt} generates no new value.  The result @{term None} means that some value may
  have no generator.\<close>

datatype gmode = GCur | GPast

definition gleaf :: "Formula.name \<times> nat \<Rightarrow> 't list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 't Formula.formula \<Rightarrow>
    't Formula.formula list option \<Rightarrow> 't Formula.formula list option" where
  "gleaf p Ts tgt x \<psi> r = (if safe_letpast p \<psi> = Unused \<and> safe_formula \<psi> \<and> Safety.future_bounded \<psi> \<and>
       x \<in> Formula.fv \<psi> \<and> Formula.nfv \<psi> \<le> length Ts
     then Some [gproj Ts x tgt \<psi>] else r)"

fun gen :: "Formula.name \<times> nat \<Rightarrow> gmode \<Rightarrow> 't list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 't Formula.formula \<Rightarrow>
    't Formula.formula list option" where
  "gen p m Ts tgt x (Formula.Pred e ts) = gleaf p Ts tgt x (Formula.Pred e ts)
     (if (e, length ts) = p then
        (case m of
           GCur \<Rightarrow> if tgt < length ts \<and> ts ! tgt = Formula.Var x then Some [] else None
         | GPast \<Rightarrow> if Formula.Var x \<in> set ts \<and> safe_formula (Formula.Pred e ts :: 't Formula.formula) \<and>
               Formula.nfv (Formula.Pred e ts :: 't Formula.formula) \<le> length Ts
             then Some [gproj Ts x tgt (Formula.Pred e ts)] else None)
      else None)"
| "gen p m Ts tgt x (Formula.And \<phi> \<psi>) = gleaf p Ts tgt x (Formula.And \<phi> \<psi>)
     (case gen p m Ts tgt x \<phi> of Some gs \<Rightarrow> Some gs | None \<Rightarrow> gen p m Ts tgt x \<psi>)"
| "gen p m Ts tgt x (Formula.Or \<phi> \<psi>) = gleaf p Ts tgt x (Formula.Or \<phi> \<psi>)
     (case gen p m Ts tgt x \<phi> of None \<Rightarrow> None
      | Some gs \<Rightarrow> map_option ((@) gs) (gen p m Ts tgt x \<psi>))"
| "gen p m Ts tgt x (Formula.Exists t \<phi>) = gleaf p Ts tgt x (Formula.Exists t \<phi>)
     (gen p m (t # Ts) tgt (Suc x) \<phi>)"
| "gen p m Ts tgt x (Formula.Ands l) = gleaf p Ts tgt x (Formula.Ands l)
     (case List.find (\<lambda>r. r \<noteq> None) (map (gen p m Ts tgt x) l) of Some r \<Rightarrow> r | None \<Rightarrow> None)"
| "gen p m Ts tgt x (Formula.Prev I \<phi>) = gleaf p Ts tgt x (Formula.Prev I \<phi>)
     (map_option (map (Formula.Prev I)) (gen p GPast Ts tgt x \<phi>))"
| "gen p m Ts tgt x (Formula.Since \<phi> I \<psi>) = gleaf p Ts tgt x (Formula.Since \<phi> I \<psi>)
     (case gen p GPast Ts tgt x \<psi> of None \<Rightarrow> None
      | Some gsP \<Rightarrow>
        (case m of
           GPast \<Rightarrow> Some (map (Formula.once I) gsP)
         | GCur \<Rightarrow> if memL I 0
             then map_option (\<lambda>gsC. gsC @
               map (\<lambda>g. Formula.Prev all (Formula.once (int_remove_lower_bound I) g)) gsP)
               (gen p GCur Ts tgt x \<psi>)
             else Some (map (Formula.once I) gsP)))"
| "gen p m Ts tgt x \<psi> = gleaf p Ts tgt x \<psi> None"

lemma gleafE:
  assumes "gleaf p Ts tgt x \<psi> r = Some gs"
  obtains (leaf) "safe_letpast p \<psi> = Unused" "safe_formula \<psi>" "Safety.future_bounded \<psi>"
    "x \<in> Formula.fv \<psi>" "gs = [gproj Ts x tgt \<psi>]"
  | (struct) "r = Some gs"
proof (cases "safe_letpast p \<psi> = Unused \<and> safe_formula \<psi> \<and> Safety.future_bounded \<psi> \<and>
    x \<in> Formula.fv \<psi> \<and> Formula.nfv \<psi> \<le> length Ts")
  case True
  with assms leaf show ?thesis
    by (simp add: gleaf_def)
next
  case False
  with assms struct show ?thesis
    by (simp add: gleaf_def)
qed

lemma contains_pred_map_formula[simp]:
  "contains_pred p (formula.map_formula f \<phi>) = contains_pred p \<phi>"
  by (induct p \<phi> rule: contains_pred.induct) (auto simp: regex.set_map)

lemma leaf_sound:
  fixes f :: "'t \<Rightarrow> ty"
  assumes "\<not> contains_pred p \<psi>" "x \<in> Formula.fv \<psi>"
    and "Formula.sat \<sigma> (V(p \<mapsto> X)) v j (formula.map_formula f \<psi>)" "w ! tgt = v ! x"
  shows "Formula.sat \<sigma> (V(p \<mapsto> Dm)) w j (formula.map_formula f (gproj Ts x tgt \<psi>))"
  supply fun_upd_apply[simp del]
proof -
  from assms(1,3) have "Formula.sat \<sigma> (V(p \<mapsto> Dm)) v j (formula.map_formula f \<psi>)"
    by simp
  then show ?thesis
    using assms(4,2) by (rule gproj_sat)
qed

lemma leaf_sound':
  fixes f :: "'t \<Rightarrow> ty"
  assumes "safe_letpast p \<psi> = Unused" "safe_formula \<psi>" "Safety.future_bounded \<psi>"
    "x \<in> Formula.fv \<psi>" "gs = [gproj Ts x tgt \<psi>]"
    and "Formula.sat \<sigma> (V(p \<mapsto> X)) v j (formula.map_formula f \<psi>)" "w ! tgt = v ! x"
  shows "(\<exists>g\<in>set gs. Formula.sat \<sigma> (V(p \<mapsto> Dm)) w j (formula.map_formula f g)) \<or> Q"
  using leaf_sound[OF safe_letpast_Unused[OF assms(1)] assms(4,6,7), of Dm Ts] unfolding assms(5)
  by (simp del: fun_upd_apply)

lemma gleaf_None_sound:
  fixes f :: "'t \<Rightarrow> ty"
  assumes "gleaf p Ts tgt x \<psi> None = Some gs"
    and "Formula.sat \<sigma> (V(p \<mapsto> X)) v j (formula.map_formula f \<psi>)" "w ! tgt = v ! x"
  shows "\<exists>g\<in>set gs. Formula.sat \<sigma> (V(p \<mapsto> Dm)) w j (formula.map_formula f g)"
  using assms(1)
proof (cases rule: gleafE)
  case leaf
  from leaf assms(2,3) have "(\<exists>g\<in>set gs. Formula.sat \<sigma> (V(p \<mapsto> Dm)) w j (formula.map_formula f g)) \<or> False"
    by (rule leaf_sound')
  then show ?thesis
    by simp
next
  case struct
  then show ?thesis
    by simp
qed

text \<open>Soundness: if the predicate's tuples at the earlier time points satisfy @{term Dm}, then
  the value of the variable satisfies a generator, in which the predicate stands for @{term Dm},
  or it is the parameter @{term tgt} of a tuple of the predicate at the current time point.\<close>

lemma gen_sound:
  fixes f :: "'t \<Rightarrow> ty"
  assumes past: "\<And>u j'. j' < k \<Longrightarrow> X u j' \<Longrightarrow> Dm u j'"
  shows "gen p m Ts tgt x \<psi> = Some gs \<Longrightarrow>
    Formula.sat \<sigma> (V(p \<mapsto> X)) v j (formula.map_formula f \<psi>) \<Longrightarrow> w ! tgt = v ! x \<Longrightarrow>
    (m = GCur \<Longrightarrow> j = k) \<Longrightarrow> (m = GPast \<Longrightarrow> j < k) \<Longrightarrow>
    (\<exists>g\<in>set gs. Formula.sat \<sigma> (V(p \<mapsto> Dm)) w j (formula.map_formula f g)) \<or>
    (m = GCur \<and> (\<exists>u. X u k \<and> u ! tgt = v ! x))"
  supply fun_upd_apply[simp del]
proof (induction p m Ts tgt x \<psi> arbitrary: gs v j rule: gen.induct)
  case (1 p m Ts tgt x e ts)
  from "1.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    from leaf "1.prems"(2,3) show ?thesis
      by (rule leaf_sound')
  next
    case struct
    then have p: "(e, length ts) = p"
      by (auto split: if_splits)
    with "1.prems"(2) have X: "X (map (Formula.eval_trm v) ts) j"
      by (auto simp: fun_upd_apply)
    show ?thesis
    proof (cases m)
      case GCur
      with struct p have ts: "tgt < length ts" "ts ! tgt = Formula.Var x"
        by (auto split: if_splits)
      then have "map (Formula.eval_trm v) ts ! tgt = v ! x"
        by simp
      with X GCur "1.prems"(4) show ?thesis
        by blast
    next
      case GPast
      with struct p have x: "Formula.Var x \<in> set ts" and gs: "gs = [gproj Ts x tgt (Formula.Pred e ts)]"
        by (auto split: if_splits)
      from X GPast "1.prems"(5) have "Dm (map (Formula.eval_trm v) ts) j"
        by (auto intro: past)
      with p have "Formula.sat \<sigma> (V(p \<mapsto> Dm)) v j (formula.map_formula f (Formula.Pred e ts))"
        by (auto simp: fun_upd_apply)
      moreover have "x \<in> Formula.fv (Formula.Pred e ts)"
        using x by force
      ultimately show ?thesis
        using gproj_sat[of \<sigma> "V(p \<mapsto> Dm)" v j f "Formula.Pred e ts" w tgt x Ts] "1.prems"(3) gs
        by simp
    qed
  qed
next
  case (2 p m Ts tgt x \<phi> \<psi>)
  from "2.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    from leaf "2.prems"(2,3) show ?thesis
      by (rule leaf_sound')
  next
    case struct
    from "2.prems"(2) have sat: "Formula.sat \<sigma> (V(p \<mapsto> X)) v j (formula.map_formula f \<phi>)"
      "Formula.sat \<sigma> (V(p \<mapsto> X)) v j (formula.map_formula f \<psi>)"
      by simp_all
    show ?thesis
    proof (cases "gen p m Ts tgt x \<phi>")
      case None
      with struct have "gen p m Ts tgt x \<psi> = Some gs"
        by simp
      from "2.IH"(2)[OF None this sat(2) "2.prems"(3-5)] show ?thesis .
    next
      case (Some gs')
      with struct have "gs' = gs"
        by simp
      with "2.IH"(1)[OF Some sat(1) "2.prems"(3-5)] show ?thesis
        by simp
    qed
  qed
next
  case (3 p m Ts tgt x \<phi> \<psi>)
  from "3.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    from leaf "3.prems"(2,3) show ?thesis
      by (rule leaf_sound')
  next
    case struct
    then obtain g1 g2 where g: "gen p m Ts tgt x \<phi> = Some g1" "gen p m Ts tgt x \<psi> = Some g2"
      "gs = g1 @ g2"
      by (auto split: option.splits)
    from "3.prems"(2) consider "Formula.sat \<sigma> (V(p \<mapsto> X)) v j (formula.map_formula f \<phi>)"
      | "Formula.sat \<sigma> (V(p \<mapsto> X)) v j (formula.map_formula f \<psi>)"
      by auto
    then show ?thesis
    proof cases
      case 1
      from "3.IH"(1)[OF g(1) 1 "3.prems"(3-5)] show ?thesis
        using g(3) by auto
    next
      case 2
      from "3.IH"(2)[OF g(1,2) 2 "3.prems"(3-5)] show ?thesis
        using g(3) by auto
    qed
  qed
next
  case (4 p m Ts tgt x t \<phi>)
  from "4.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    from leaf "4.prems"(2,3) show ?thesis
      by (rule leaf_sound')
  next
    case struct
    from "4.prems"(2) obtain z where "Formula.sat \<sigma> (V(p \<mapsto> X)) (z # v) j (formula.map_formula f \<phi>)"
      by auto
    moreover have "w ! tgt = (z # v) ! Suc x"
      using "4.prems"(3) by simp
    ultimately show ?thesis
      using "4.IH"[OF struct _ _ "4.prems"(4,5), of "z # v"] by simp
  qed
next
  case (5 p m Ts tgt x l)
  from "5.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    from leaf "5.prems"(2,3) show ?thesis
      by (rule leaf_sound')
  next
    case struct
    then have "List.find (\<lambda>r. r \<noteq> None) (map (gen p m Ts tgt x) l) = Some (Some gs)"
      by (auto split: option.splits)
    then obtain i where i: "i < length l" "gen p m Ts tgt x (l ! i) = Some gs"
      by (auto simp: find_Some_iff)
    define \<phi> where "\<phi> = l ! i"
    have \<phi>: "\<phi> \<in> set l" "gen p m Ts tgt x \<phi> = Some gs"
      using i by (simp_all add: \<phi>_def)
    with "5.prems"(2) have "Formula.sat \<sigma> (V(p \<mapsto> X)) v j (formula.map_formula f \<phi>)"
      by auto
    from "5.IH"[OF \<phi> this "5.prems"(3-5)] show ?thesis .
  qed
next
  case (6 p m Ts tgt x I \<phi>)
  from "6.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    from leaf "6.prems"(2,3) show ?thesis
      by (rule leaf_sound')
  next
    case struct
    then obtain gs' where gs': "gen p GPast Ts tgt x \<phi> = Some gs'" "gs = map (Formula.Prev I) gs'"
      by auto
    from "6.prems"(2) obtain j0 where j0: "j = Suc j0" "mem I (\<tau> \<sigma> j - \<tau> \<sigma> j0)"
      "Formula.sat \<sigma> (V(p \<mapsto> X)) v j0 (formula.map_formula f \<phi>)"
      by (auto split: nat.splits)
    have "j0 < k"
      using j0(1) "6.prems"(4,5) by (cases m) auto
    from "6.IH"[OF gs'(1) j0(3) "6.prems"(3) _ this]
    obtain g where "g \<in> set gs'" "Formula.sat \<sigma> (V(p \<mapsto> Dm)) w j0 (formula.map_formula f g)"
      by auto
    with j0(1,2) gs'(2) show ?thesis
      by auto
  qed
next
  case (7 p m Ts tgt x \<phi> I \<psi>)
  from "7.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    from leaf "7.prems"(2,3) show ?thesis
      by (rule leaf_sound')
  next
    case struct
    then obtain gsP where gsP: "gen p GPast Ts tgt x \<psi> = Some gsP"
      by (auto split: option.splits)
    from "7.prems"(2) obtain j' where j': "j' \<le> j" "mem I (\<tau> \<sigma> j - \<tau> \<sigma> j')"
      "Formula.sat \<sigma> (V(p \<mapsto> X)) v j' (formula.map_formula f \<psi>)"
      by auto
    have past_gen: "\<exists>g\<in>set gsP. Formula.sat \<sigma> (V(p \<mapsto> Dm)) w j' (formula.map_formula f g)" if "j' < k"
      using "7.IH"(1)[OF gsP j'(3) "7.prems"(3) _ that] by auto
    show ?thesis
    proof (cases m)
      case GPast
      with struct gsP have gs: "gs = map (Formula.once I) gsP"
        by simp
      from GPast "7.prems"(5) j'(1) have "j' < k"
        by simp
      from past_gen[OF this] j'(1,2) show ?thesis
        unfolding gs by auto
    next
      case GCur
      then have jk: "j = k"
        using "7.prems"(4) by simp
      show ?thesis
      proof (cases "memL I 0")
        case False
        with struct gsP GCur have gs: "gs = map (Formula.once I) gsP"
          by simp
        from False j'(2) have "j' \<noteq> j"
          by auto
        with j'(1) jk have "j' < k"
          by simp
        from past_gen[OF this] j'(1,2) show ?thesis
          unfolding gs by auto
      next
        case True
        with struct gsP GCur obtain gsC where gsC: "gen p GCur Ts tgt x \<psi> = Some gsC"
          "gs = gsC @ map (\<lambda>g. Formula.Prev all (Formula.once (int_remove_lower_bound I) g)) gsP"
          by auto
        show ?thesis
        proof (cases "j' = k")
          case eq: True
          from "7.IH"(2)[OF gsP GCur True gsC(1) j'(3) "7.prems"(3)] eq jk GCur show ?thesis
            unfolding gsC(2) by auto
        next
          case False
          with j'(1) jk have lt: "j' < k"
            by simp
          from past_gen[OF this] obtain g where g: "g \<in> set gsP"
            "Formula.sat \<sigma> (V(p \<mapsto> Dm)) w j' (formula.map_formula f g)"
            by auto
          from lt jk obtain j0 where j0: "j = Suc j0" "j' \<le> j0"
            by (cases j) auto
          have "memR I (\<tau> \<sigma> j0 - \<tau> \<sigma> j')"
            using j'(2) j0(1) by (auto elim!: memR_antimono intro!: diff_le_mono)
          with g(2) j0(2) have "Formula.sat \<sigma> (V(p \<mapsto> Dm)) w j0
              (Formula.once (int_remove_lower_bound I) (formula.map_formula f g))"
            by (auto simp: int_remove_lower_bound.rep_eq memL.rep_eq memR.rep_eq)
          with j0(1) have s: "Formula.sat \<sigma> (V(p \<mapsto> Dm)) w j
              (formula.map_formula f (Formula.Prev all (Formula.once (int_remove_lower_bound I) g)))"
            by (simp add: interval_all)
          have "Formula.Prev all (Formula.once (int_remove_lower_bound I) g) \<in> set gs"
            using g(1) unfolding gsC(2) by simp
          with s show ?thesis
            by blast
        qed
      qed
    qed
  qed
qed (simp_all only: gen.simps, (rule disjI1, erule (2) gleaf_None_sound)+)

subsection \<open>The inferred guard\<close>

fun disj_list :: "'t Formula.formula list \<Rightarrow> 't Formula.formula" where
  "disj_list [] = Formula.FF"
| "disj_list [g] = g"
| "disj_list (g # gs) = Formula.Or g (disj_list gs)"

fun conj_list :: "'t Formula.formula list \<Rightarrow> 't Formula.formula" where
  "conj_list [] = Formula.TT"
| "conj_list [g] = g"
| "conj_list (g # gs) = Formula.And g (conj_list gs)"

lemma sat_disj_list: "gs \<noteq> [] \<Longrightarrow> Formula.sat \<sigma> V v i (formula.map_formula f (disj_list gs)) \<longleftrightarrow>
    (\<exists>g\<in>set gs. Formula.sat \<sigma> V v i (formula.map_formula f g))"
  by (induct gs rule: disj_list.induct) auto

lemma sat_conj_list: "gs \<noteq> [] \<Longrightarrow> Formula.sat \<sigma> V v i (formula.map_formula f (conj_list gs)) \<longleftrightarrow>
    (\<forall>g\<in>set gs. Formula.sat \<sigma> V v i (formula.map_formula f g))"
  by (induct gs rule: conj_list.induct) auto

text \<open>The guard of the predicate @{term "(p, n)"} with the body @{term \<phi>}: the predicate that
  holds for the tuples whose parameters all satisfy one of their generators, where the
  generators refer to this predicate at the earlier time points.  It takes the name of the
  defined predicate, which the guard of a recursive definition does not refer to.  The types of
  the parameters are @{term Ts}.\<close>

definition infer_guard :: "'t list \<Rightarrow> Formula.name \<times> nat \<Rightarrow> 't Formula.formula \<Rightarrow>
    't Formula.formula option" where
  "infer_guard Ts pn \<phi> = (let n = snd pn; gss = map (\<lambda>c. gen pn GCur Ts c c \<phi>) [0..<n] in
     if 0 < n \<and> length Ts = n \<and> list_all (\<lambda>r. case r of Some (g # gs) \<Rightarrow> True | _ \<Rightarrow> False) gss then
       (let G = conj_list (map (\<lambda>r. disj_list (the r)) gss) in
        if Formula.nfv G = n \<and> list_all (\<lambda>c. list_all (\<lambda>g. Formula.fv g \<subseteq> {c}) (the (gss ! c))) [0..<n]
        then Some (Formula.LetPast (fst pn) G (Formula.Pred (fst pn) (map Formula.Var [0..<n])))
        else None)
     else None)"

text \<open>The guard is redundant: the least fixpoint of the guarded body is that of the body.\<close>

theorem inferred_guard_redundant:
  fixes f :: "'t \<Rightarrow> ty"
  assumes inf: "infer_guard Ts (p, n) \<phi> = Some \<gamma>"
    and pos: "safe_letrec (p, n) (formula.map_formula f \<phi>) \<le> RPos"
  shows "letrec_sat n (\<lambda>X u k. Formula.sat \<sigma> (V((p, n) \<mapsto> X)) u k (formula.map_formula f \<gamma>) \<and>
      Formula.sat \<sigma> (V((p, n) \<mapsto> X)) u k (formula.map_formula f \<phi>)) =
    letrec_sat n (\<lambda>X u k. Formula.sat \<sigma> (V((p, n) \<mapsto> X)) u k (formula.map_formula f \<phi>))"
  supply fun_upd_apply[simp del]
proof -
  let ?pn = "(p, n)"
  let ?\<phi> = "formula.map_formula f \<phi>"
  define gss where "gss = map (\<lambda>c. gen ?pn GCur Ts c c \<phi>) [0..<n]"
  define G where "G = conj_list (map (\<lambda>r. disj_list (the r)) gss)"
  let ?G = "formula.map_formula f G"
  have unf: "infer_guard Ts ?pn \<phi> =
      (if 0 < n \<and> length Ts = n \<and> list_all (\<lambda>r. case r of Some (g # gs) \<Rightarrow> True | _ \<Rightarrow> False) gss then
        (if Formula.nfv G = n \<and> list_all (\<lambda>c. list_all (\<lambda>g. Formula.fv g \<subseteq> {c}) (the (gss ! c))) [0..<n]
         then Some (Formula.LetPast p G (Formula.Pred p (map Formula.Var [0..<n]))) else None)
       else None)"
    unfolding infer_guard_def gss_def G_def Let_def by simp
  from inf[unfolded unf] have n: "0 < n"
    and all: "list_all (\<lambda>r. case r of Some (g # gs) \<Rightarrow> True | _ \<Rightarrow> False) gss"
    and nfvG: "Formula.nfv G = n"
    and fvs: "list_all (\<lambda>c. list_all (\<lambda>g. Formula.fv g \<subseteq> {c}) (the (gss ! c))) [0..<n]"
    and \<gamma>: "\<gamma> = Formula.LetPast p G (Formula.Pred p (map Formula.Var [0..<n]))"
    by (auto split: if_splits)
  have gss_nth: "gss ! c = gen ?pn GCur Ts c c \<phi>" if "c < n" for c
    using that by (simp add: gss_def)
  have some: "\<exists>g gs. gen ?pn GCur Ts c c \<phi> = Some (g # gs)" if "c < n" for c
  proof -
    from that have "gss ! c \<in> set gss"
      by (simp add: gss_def)
    with all have "case gss ! c of Some (g # gs) \<Rightarrow> True | _ \<Rightarrow> False"
      by (simp add: list_all_iff)
    then show ?thesis
      unfolding gss_nth[OF that] by (auto split: option.splits list.splits)
  qed
  have fvg: "Formula.fv g \<subseteq> {c}" if "c < n" "gen ?pn GCur Ts c c \<phi> = Some gs" "g \<in> set gs" for c gs g
    using fvs that by (auto simp: list_all_iff gss_nth)
  have satG: "Formula.sat \<sigma> W w k ?G \<longleftrightarrow>
      (\<forall>c<n. \<exists>gs. gen ?pn GCur Ts c c \<phi> = Some gs \<and> (\<exists>g\<in>set gs. Formula.sat \<sigma> W w k (formula.map_formula f g)))"
    for W w k
  proof -
    have ne: "map (\<lambda>r. disj_list (the r)) gss \<noteq> []"
      using n by (simp add: gss_def)
    have "Formula.sat \<sigma> W w k ?G \<longleftrightarrow>
        (\<forall>c<n. Formula.sat \<sigma> W w k (formula.map_formula f (disj_list (the (gen ?pn GCur Ts c c \<phi>)))))"
      unfolding G_def sat_conj_list[OF ne] by (auto simp: gss_def)
    also have "\<dots> \<longleftrightarrow> (\<forall>c<n. \<exists>gs. gen ?pn GCur Ts c c \<phi> = Some gs \<and>
        (\<exists>g\<in>set gs. Formula.sat \<sigma> W w k (formula.map_formula f g)))"
    proof (intro all_cong1 imp_cong refl)
      fix c
      assume "c < n"
      from some[OF this] obtain g gs where "gen ?pn GCur Ts c c \<phi> = Some (g # gs)"
        by blast
      then show "Formula.sat \<sigma> W w k (formula.map_formula f (disj_list (the (gen ?pn GCur Ts c c \<phi>)))) \<longleftrightarrow>
          (\<exists>gs. gen ?pn GCur Ts c c \<phi> = Some gs \<and> (\<exists>g\<in>set gs. Formula.sat \<sigma> W w k (formula.map_formula f g)))"
        by (simp add: sat_disj_list)
    qed
    finally show ?thesis .
  qed
  define Dm where "Dm = letpast_sat (\<lambda>X u k. Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k ?G)"
  have Dm: "Dm u k \<longleftrightarrow> Formula.sat \<sigma> (V(?pn \<mapsto> \<lambda>u j. j < k \<and> Dm u j)) u k ?G" for u k
    unfolding Dm_def by (subst letpast_sat.simps) simp
  have sat\<gamma>: "Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k (formula.map_formula f \<gamma>) \<longleftrightarrow> Dm (map ((!) u) [0..<n]) k"
    for X u k
    unfolding \<gamma> by (simp add: nfvG Dm_def comp_def Let_def fun_upd_same)
  have closed: "Dm w k" if sat: "Formula.sat \<sigma> (V(?pn \<mapsto> X)) w k ?\<phi>"
    and le: "\<And>u j. j \<le> k \<Longrightarrow> X u j \<Longrightarrow> Dm u j" for X w k
  proof -
    let ?D = "\<lambda>u j. j < k \<and> Dm u j"
    let ?W = "V(?pn \<mapsto> ?D)"
    have "\<exists>gs. gen ?pn GCur Ts c c \<phi> = Some gs \<and> (\<exists>g\<in>set gs. Formula.sat \<sigma> ?W w k (formula.map_formula f g))"
      if c: "c < n" for c
    proof -
      from some[OF c] obtain g0 gs0 where gs: "gen ?pn GCur Ts c c \<phi> = Some (g0 # gs0)"
        by blast
      have past: "\<And>u j'. j' < k \<Longrightarrow> X u j' \<Longrightarrow> ?D u j'"
        using le by simp
      from gen_sound[of k X ?D, OF past gs sat refl]
      consider (form) g where "g \<in> set (g0 # gs0)" "Formula.sat \<sigma> ?W w k (formula.map_formula f g)"
        | (direct) u where "X u k" "u ! c = w ! c"
        by blast
      then show ?thesis
      proof cases
        case form
        with gs show ?thesis
          by blast
      next
        case direct
        from le[OF order_refl direct(1)] have "Formula.sat \<sigma> ?W u k ?G"
          unfolding Dm[of u k] .
        with c gs obtain g where g: "g \<in> set (g0 # gs0)" "Formula.sat \<sigma> ?W u k (formula.map_formula f g)"
          unfolding satG by fastforce
        from fvg[OF c gs g(1)] direct(2)
        have "Formula.sat \<sigma> ?W w k (formula.map_formula f g) = Formula.sat \<sigma> ?W u k (formula.map_formula f g)"
          by (intro sat_fv_cong) auto
        with g gs show ?thesis
          by blast
      qed
    qed
    then show ?thesis
      unfolding Dm[of w k] satG by blast
  qed
  let ?F\<phi> = "\<lambda>X u k. Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k ?\<phi>"
  let ?F\<gamma> = "\<lambda>X u k. Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k (formula.map_formula f \<gamma>) \<and>
    Formula.sat \<sigma> (V(?pn \<mapsto> X)) u k ?\<phi>"
  have r\<phi>: "rec_rel (\<lambda>u. length u = n) RPos ?F\<phi>"
    using rec_rel_mono[OF pos safe_letrec_rel[of ?pn ?\<phi> \<sigma> V]] by simp
  have r\<gamma>: "rec_rel (\<lambda>u. length u = n) RPos ?F\<gamma>"
    unfolding sat\<gamma> using rec_rel_conj[OF rec_rel_const[of _ RPos "\<lambda>u k. Dm (map ((!) u) [0..<n]) k"] r\<phi>]
    by simp
  have nth: "map ((!) u) [0..<n] = u" if "length u = n" for u :: Formula.env
    using that by (auto simp: list_eq_iff_nth_eq)
  have "letrec_sat n ?F\<gamma> v i = letrec_sat n ?F\<phi> v i" for v i
  proof (induction i arbitrary: v rule: less_induct)
    case (less i)
    show ?case
    proof
      assume "letrec_sat n ?F\<gamma> v i"
      then show "letrec_sat n ?F\<phi> v i"
      proof (rule letrec_sat_least[OF r\<gamma>, rotated 2])
        fix w :: Formula.env and j
        assume "length w = n" "?F\<gamma> (letrec_sat n ?F\<phi>) w j"
        then show "letrec_sat n ?F\<phi> w j"
          by (subst letrec_sat_unfold[OF r\<phi>]) simp
      next
        fix w :: Formula.env and j
        assume "j < i" "length w = n"
        then show "letrec_sat n ?F\<phi> w j = letrec_sat n ?F\<gamma> w j"
          by (simp add: less.IH)
      qed
    next
      assume "letrec_sat n ?F\<phi> v i"
      then show "letrec_sat n ?F\<gamma> v i"
      proof (rule letrec_sat_least[OF r\<phi>, rotated 2])
        fix w :: Formula.env and j
        assume w: "length w = n" "?F\<phi> (letrec_sat n ?F\<gamma>) w j"
        have D: "Dm u j'" if "letrec_sat n ?F\<gamma> u j'" for u j'
        proof -
          from letrec_sat_unfold[OF r\<gamma>, THEN iffD1, OF that]
          have "length u = n" "Dm (map ((!) u) [0..<n]) j'"
            by (simp_all only: sat\<gamma>)
          then show ?thesis
            by (simp only: nth)
        qed
        have "Dm w j"
        proof (rule closed[OF w(2)])
          fix u j'
          assume "letrec_sat n ?F\<gamma> u j'"
          then show "Dm u j'"
            by (rule D)
        qed
        with w show "letrec_sat n ?F\<gamma> w j"
          by (subst letrec_sat_unfold[OF r\<gamma>]) (simp add: sat\<gamma> nth)
      next
        fix w :: Formula.env and j
        assume "j < i" "length w = n"
        then show "letrec_sat n ?F\<gamma> w j = letrec_sat n ?F\<phi> w j"
          by (simp add: less.IH)
      qed
    qed
  qed
  then show ?thesis
    by (intro ext)
qed

text \<open>The recursive definition with the inferred guard defines the least fixpoint of its body.\<close>

corollary sat_LetRec_inferred:
  fixes f :: "'t \<Rightarrow> ty"
  assumes "infer_guard Ts (p, n) \<phi> = Some \<gamma>"
    and "safe_letrec (p, n) (formula.map_formula f \<phi>) \<le> RPos"
  shows "Formula.sat \<sigma> V v i (Formula.LetRec p (formula.map_formula f \<gamma>) (formula.map_formula f \<phi>) \<psi>) \<longleftrightarrow>
    Formula.sat \<sigma> (V((p, n) \<mapsto> letrec_sat n
      (\<lambda>X u k. Formula.sat \<sigma> (V((p, n) \<mapsto> X)) u k (formula.map_formula f \<phi>)))) v i \<psi>"
  supply fun_upd_apply[simp del]
proof -
  from assms(1) have "0 < n" and "\<exists>G. \<gamma> = Formula.LetPast p G (Formula.Pred p (map Formula.Var [0..<n]))"
    by (auto simp: infer_guard_def Let_def split: if_splits)
  then have "Formula.fv (formula.map_formula f \<gamma>) = {0..<n}"
    by auto
  moreover have "insert 0 (Suc ` {0..<n}) = {0..n}"
    by (auto simp: image_iff)
  moreover have "Max {0..n} = n"
    by (rule Max_eqI) simp_all
  ultimately have "Formula.nfv (formula.map_formula f \<gamma>) = n"
    by (simp add: Formula.nfv_def)
  then show ?thesis
    using inferred_guard_redundant[OF assms, of \<sigma> V] by (simp add: Let_def)
qed

subsection \<open>Safety of the inferred guard\<close>

text \<open>Every generator has the parameter as its only free variable, is safe and bounded in the future,
  and refers to the predicate at earlier time points only (in the past mode: not in the future).\<close>

lemma fvi_exs: "Formula.fvi b (exs ts \<phi>) = Formula.fvi (b + length ts) \<phi>"
  by (induct ts arbitrary: b) (simp_all add: ac_simps)

lemma fv_fill: "y \<in> Formula.fv \<psi> \<Longrightarrow> Formula.fv (fill M y \<psi>) = Formula.fv \<psi> \<union> ({..<M} - Formula.fv \<psi>)"
proof (induct M)
  case (Suc M)
  have "{..<Suc M} = insert M {..<M}"
    by auto
  with Suc show ?case
    by auto
qed simp

lemma fvi_empty: "(\<And>x. x \<in> Formula.fv \<phi> \<Longrightarrow> x < b) \<Longrightarrow> Formula.fvi b \<phi> = {}"
  using fvi_plus[of _ 0 b \<phi>] by fastforce

lemma fv_gproj:
  assumes "y \<in> Formula.fv \<psi>"
  shows "Formula.fv (gproj Ts y tgt \<psi>) = {tgt}"
proof -
  let ?M = "Formula.nfv \<psi>"
  have lt: "x < ?M" if "x \<in> Formula.fv \<psi>" for x
    using that fvi_less_nfv[of \<psi>] by blast
  have "Formula.fvi ?M (fill ?M y \<psi>) = {}"
    by (rule fvi_empty) (use lt in \<open>auto simp: fv_fill[OF assms]\<close>)
  moreover have "y < ?M"
    using lt[OF assms] .
  ultimately show ?thesis
    unfolding gproj_def Let_def fvi_exs by auto
qed

lemma safe_exs: "safe_formula \<phi> \<Longrightarrow> {0..<length ts} \<subseteq> Formula.fv \<phi> \<Longrightarrow> safe_formula (exs ts \<phi>)"
proof (induct ts)
  case (Cons t ts)
  have "length ts \<in> Formula.fv \<phi>"
    using Cons.prems(2) by auto
  then have "0 \<in> Formula.fv (exs ts \<phi>)"
    unfolding fvi_exs using fvi_plus[of 0 0 "length ts" \<phi>] by simp
  moreover have "{0..<length ts} \<subseteq> Formula.fv \<phi>"
    using Cons.prems(2) by auto
  ultimately show ?case
    using Cons by simp
qed simp

lemma safe_fill: "safe_formula \<psi> \<Longrightarrow> y \<in> Formula.fv \<psi> \<Longrightarrow> safe_formula (fill M y \<psi>)"
  by (induct M) (auto simp: safe_assignment_def fv_fill)

lemma safe_gproj:
  assumes "safe_formula \<psi>" "y \<in> Formula.fv \<psi>"
  shows "safe_formula (gproj Ts y tgt \<psi>)"
proof -
  let ?M = "Formula.nfv \<psi>"
  have lt: "x < ?M" if "x \<in> Formula.fv \<psi>" for x
    using that fvi_less_nfv[of \<psi>] by blast
  have fv: "Formula.fv (fill ?M y \<psi>) = {0..<?M}"
    unfolding fv_fill[OF assms(2)] using lt by auto
  have "safe_formula (Formula.And (fill ?M y \<psi>) (Formula.Eq (Formula.Var (tgt + ?M)) (Formula.Var y)))"
    using safe_fill[OF assms] lt[OF assms(2)] by (simp add: safe_assignment_def fv)
  moreover have "{0..<?M} \<subseteq> Formula.fv (Formula.And (fill ?M y \<psi>) (Formula.Eq (Formula.Var (tgt + ?M)) (Formula.Var y)))"
    by (auto simp: fv)
  ultimately show ?thesis
    unfolding gproj_def Let_def by (intro safe_exs) simp_all
qed

lemma safe_letpast_fill: "safe_letpast p (fill M y \<psi>) = safe_letpast p \<psi>"
  by (induct M) simp_all

lemma safe_letpast_exs: "safe_letpast p (exs ts \<phi>) = safe_letpast p \<phi>"
  by (induct ts) simp_all

lemma safe_letpast_gproj: "safe_letpast p (gproj Ts y tgt \<psi>) = safe_letpast p \<psi>"
  by (simp add: gproj_def Let_def safe_letpast_exs safe_letpast_fill)

lemma future_bounded_fill: "Safety.future_bounded (fill M y \<psi>) = Safety.future_bounded \<psi>"
  by (induct M) simp_all

lemma future_bounded_exs: "Safety.future_bounded (exs ts \<phi>) = Safety.future_bounded \<phi>"
  by (induct ts) simp_all

lemma future_bounded_gproj: "Safety.future_bounded (gproj Ts y tgt \<psi>) = Safety.future_bounded \<psi>"
  by (simp add: gproj_def Let_def future_bounded_exs future_bounded_fill)

lemma once_props:
  "Formula.fv (Formula.once I g) = Formula.fv g"
  "safe_formula g \<Longrightarrow> safe_formula (Formula.once I g)"
  "Safety.future_bounded (Formula.once I g) = Safety.future_bounded g"
  by (simp_all add: Formula.once_def Formula.TT_def)

definition gbound :: "gmode \<Rightarrow> rec_safety" where
  "gbound m = (case m of GCur \<Rightarrow> PastRec | GPast \<Rightarrow> NonFutuRec)"

lemma rec_safety_le_cases:
  "(x :: rec_safety) \<le> NonFutuRec \<Longrightarrow> x = Unused \<or> x = PastRec \<or> x = NonFutuRec"
  by (cases x) (simp_all add: less_eq_rec_safety.simps)

lemma gen_props:
  "gen p m Ts tgt x \<psi> = Some gs \<Longrightarrow> g \<in> set gs \<Longrightarrow>
    Formula.fv g = {tgt} \<and> safe_formula g \<and> Safety.future_bounded g \<and> safe_letpast p g \<le> gbound m"
proof (induction p m Ts tgt x \<psi> arbitrary: gs g rule: gen.induct)
  case (1 p m Ts tgt x e ts)
  from "1.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    with "1.prems"(2) show ?thesis
      by (auto simp: fv_gproj safe_gproj safe_letpast_gproj future_bounded_gproj)
  next
    case struct
    then have p: "(e, length ts) = p"
      by (auto split: if_splits)
    show ?thesis
    proof (cases m)
      case GCur
      with struct p "1.prems"(2) show ?thesis
        by (auto split: if_splits)
    next
      case GPast
      with struct p have x: "Formula.Var x \<in> set ts" and s: "safe_formula (Formula.Pred e ts :: 't Formula.formula)"
        and gs: "gs = [gproj Ts x tgt (Formula.Pred e ts)]"
        by (auto split: if_splits)
      have "x \<in> Formula.fv (Formula.Pred e ts :: 't Formula.formula)"
        using x by force
      with s gs "1.prems"(2) p GPast show ?thesis
        by (auto simp: fv_gproj safe_gproj safe_letpast_gproj future_bounded_gproj gbound_def)
    qed
  qed
next
  case (2 p m Ts tgt x \<phi> \<psi>)
  from "2.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    with "2.prems"(2) show ?thesis
      by (auto simp: fv_gproj safe_gproj safe_letpast_gproj future_bounded_gproj)
  next
    case struct
    then show ?thesis
      using "2.IH" "2.prems"(2) by (auto split: option.splits)
  qed
next
  case (3 p m Ts tgt x \<phi> \<psi>)
  from "3.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    with "3.prems"(2) show ?thesis
      by (auto simp: fv_gproj safe_gproj safe_letpast_gproj future_bounded_gproj)
  next
    case struct
    then obtain g1 g2 where g: "gen p m Ts tgt x \<phi> = Some g1" "gen p m Ts tgt x \<psi> = Some g2" "gs = g1 @ g2"
      by (auto split: option.splits)
    with "3.IH"(1)[OF g(1)] "3.IH"(2)[OF g(1,2)] "3.prems"(2) show ?thesis
      by auto
  qed
next
  case (4 p m Ts tgt x t \<phi>)
  from "4.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    with "4.prems"(2) show ?thesis
      by (auto simp: fv_gproj safe_gproj safe_letpast_gproj future_bounded_gproj)
  next
    case struct
    then show ?thesis
      using "4.IH" "4.prems"(2) by blast
  qed
next
  case (5 p m Ts tgt x l)
  from "5.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    with "5.prems"(2) show ?thesis
      by (auto simp: fv_gproj safe_gproj safe_letpast_gproj future_bounded_gproj)
  next
    case struct
    then have "List.find (\<lambda>r. r \<noteq> None) (map (gen p m Ts tgt x) l) = Some (Some gs)"
      by (auto split: option.splits)
    then obtain i where i: "i < length l" "gen p m Ts tgt x (l ! i) = Some gs"
      by (auto simp: find_Some_iff)
    then show ?thesis
      using "5.IH"[OF nth_mem[OF i(1)] i(2) "5.prems"(2)] by blast
  qed
next
  case (6 p m Ts tgt x I \<phi>)
  from "6.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    with "6.prems"(2) show ?thesis
      by (auto simp: fv_gproj safe_gproj safe_letpast_gproj future_bounded_gproj)
  next
    case struct
    then obtain gs' g' where gs': "gen p GPast Ts tgt x \<phi> = Some gs'" "g' \<in> set gs'" "g = Formula.Prev I g'"
      using "6.prems"(2) by auto
    from "6.IH"[OF gs'(1,2)] have "safe_letpast p g' \<le> NonFutuRec"
      by (simp add: gbound_def)
    then have "PastRec * safe_letpast p g' \<le> gbound m"
      by (auto dest!: rec_safety_le_cases simp: gbound_def less_eq_rec_safety.simps split: gmode.splits)
    with "6.IH"[OF gs'(1,2)] gs'(3) show ?thesis
      by simp
  qed
next
  case (7 p m Ts tgt x \<phi> I \<psi>)
  from "7.prems"(1)[unfolded gen.simps] show ?case
  proof (cases rule: gleafE)
    case leaf
    with "7.prems"(2) show ?thesis
      by (auto simp: fv_gproj safe_gproj safe_letpast_gproj future_bounded_gproj)
  next
    case struct
    then obtain gsP where gsP: "gen p GPast Ts tgt x \<psi> = Some gsP"
      by (auto split: option.splits)
    have P: "Formula.fv g' = {tgt} \<and> safe_formula g' \<and> Safety.future_bounded g' \<and> safe_letpast p g' \<le> NonFutuRec"
      if "g' \<in> set gsP" for g'
      using "7.IH"(1)[OF gsP that] by (simp add: gbound_def)
    have once: "Formula.fv (Formula.once J g') = {tgt} \<and> safe_formula (Formula.once J g') \<and>
        Safety.future_bounded (Formula.once J g') \<and>
        safe_letpast p (Formula.once J g') \<le> (if mem J 0 then NonFutuRec else PastRec)"
      if "g' \<in> set gsP" for g' J
    proof -
      have "safe_letpast p g' \<le> NonFutuRec"
        using P[OF that] by simp
      then have "safe_letpast p g' = Unused \<or> safe_letpast p g' = PastRec \<or> safe_letpast p g' = NonFutuRec"
        by (rule rec_safety_le_cases)
      then have "safe_letpast p (Formula.once J g') \<le> (if mem J 0 then NonFutuRec else PastRec)"
        by (elim disjE) simp_all
      moreover have "Formula.fv (Formula.once J g') = {tgt}" "safe_formula (Formula.once J g')"
        "Safety.future_bounded (Formula.once J g')"
        using P[OF that] by (simp_all add: once_props)
      ultimately show ?thesis
        by blast
    qed
    have prev: "Formula.fv (Formula.Prev all (Formula.once J g')) = {tgt} \<and>
        safe_formula (Formula.Prev all (Formula.once J g')) \<and>
        Safety.future_bounded (Formula.Prev all (Formula.once J g')) \<and>
        safe_letpast p (Formula.Prev all (Formula.once J g')) \<le> PastRec"
      if "g' \<in> set gsP" for g' J
    proof -
      note O = once[OF that, of J]
      have "safe_letpast p (Formula.once J g') \<le> NonFutuRec"
        using O by (cases "mem J 0") (auto intro: order_trans)
      then have "safe_letpast p (Formula.once J g') = Unused \<or> safe_letpast p (Formula.once J g') = PastRec \<or>
          safe_letpast p (Formula.once J g') = NonFutuRec"
        by (rule rec_safety_le_cases)
      then have "safe_letpast p (Formula.Prev all (Formula.once J g')) \<le> PastRec"
        by (elim disjE) simp_all
      moreover have "Formula.fv (Formula.Prev all (Formula.once J g')) = {tgt}"
        "safe_formula (Formula.Prev all (Formula.once J g'))"
        "Safety.future_bounded (Formula.Prev all (Formula.once J g'))"
        using O by simp_all
      ultimately show ?thesis
        by blast
    qed
    show ?thesis
    proof (cases m)
      case GPast
      with struct gsP "7.prems"(2) obtain g' where "g' \<in> set gsP" "g = Formula.once I g'"
        by auto
      with once[of g' I] GPast show ?thesis
        by (cases "safe_letpast p g'"; cases "memL I 0") (auto simp: gbound_def)
    next
      case GCur
      show ?thesis
      proof (cases "memL I 0")
        case False
        with struct gsP GCur "7.prems"(2) obtain g' where "g' \<in> set gsP" "g = Formula.once I g'"
          by auto
        moreover have "\<not> mem I 0"
          using False by simp
        ultimately show ?thesis
          using once[of g' I] GCur by (auto simp: gbound_def)
      next
        case True
        with struct gsP GCur obtain gsC where gsC: "gen p GCur Ts tgt x \<psi> = Some gsC"
          "gs = gsC @ map (\<lambda>g. Formula.Prev all (Formula.once (int_remove_lower_bound I) g)) gsP"
          by auto
        from "7.prems"(2)[unfolded gsC(2)] consider "g \<in> set gsC"
          | g' where "g' \<in> set gsP" "g = Formula.Prev all (Formula.once (int_remove_lower_bound I) g')"
          by auto
        then show ?thesis
        proof cases
          case 1
          from "7.IH"(2)[OF gsP GCur True gsC(1) 1] GCur show ?thesis
            by simp
        next
          case 2
          with prev[of g' "int_remove_lower_bound I"] GCur show ?thesis
            by (simp add: gbound_def)
        qed
      qed
    qed
  qed
qed (auto elim!: gleafE simp: fv_gproj safe_gproj safe_letpast_gproj future_bounded_gproj)

lemma fv_disj_list: "gs \<noteq> [] \<Longrightarrow> (\<And>g. g \<in> set gs \<Longrightarrow> Formula.fv g = A) \<Longrightarrow> Formula.fv (disj_list gs) = A"
  by (induct gs rule: disj_list.induct) auto

lemma safe_disj_list: "gs \<noteq> [] \<Longrightarrow> (\<And>g. g \<in> set gs \<Longrightarrow> Formula.fv g = A \<and> safe_formula g) \<Longrightarrow>
    safe_formula (disj_list gs)"
proof (induct gs rule: disj_list.induct)
  case (3 g h hs)
  have "Formula.fv (disj_list (h # hs)) = A"
    using 3 by (intro fv_disj_list) auto
  with 3 show ?case
    by auto
qed simp_all

lemma props_disj_list: "gs \<noteq> [] \<Longrightarrow> Safety.future_bounded (disj_list gs) \<longleftrightarrow> (\<forall>g\<in>set gs. Safety.future_bounded g)"
  "gs \<noteq> [] \<Longrightarrow> safe_letpast p (disj_list gs) = \<Squnion>(safe_letpast p ` set gs)"
  by (induct gs rule: disj_list.induct) simp_all

lemma props_conj_list: "gs \<noteq> [] \<Longrightarrow> Formula.fv (conj_list gs) = (\<Union>g\<in>set gs. Formula.fv g)"
  "gs \<noteq> [] \<Longrightarrow> (\<And>g. g \<in> set gs \<Longrightarrow> safe_formula g) \<Longrightarrow> safe_formula (conj_list gs)"
  "gs \<noteq> [] \<Longrightarrow> Safety.future_bounded (conj_list gs) \<longleftrightarrow> (\<forall>g\<in>set gs. Safety.future_bounded g)"
  "gs \<noteq> [] \<Longrightarrow> safe_letpast p (conj_list gs) = \<Squnion>(safe_letpast p ` set gs)"
  by (induct gs rule: conj_list.induct) simp_all

lemma Sup_rec_safety_le: "(\<And>x. x \<in> A \<Longrightarrow> x \<le> (b :: rec_safety)) \<Longrightarrow> \<Squnion> A \<le> b"
  using finite[of A] by (induct A rule: finite_induct) auto

text \<open>The inferred guard is safe.\<close>

theorem infer_guard_safe:
  assumes "infer_guard Ts (p, n) \<phi> = Some \<gamma>"
  shows "safe_formula \<gamma>" "Safety.future_bounded \<gamma>" "safe_letpast (p, n) \<gamma> = Unused"
    "Formula.fv \<gamma> = {0..<n}" "Formula.nfv \<gamma> = n"
proof -
  let ?pn = "(p, n)"
  define gss where "gss = map (\<lambda>c. gen ?pn GCur Ts c c \<phi>) [0..<n]"
  define G where "G = conj_list (map (\<lambda>r. disj_list (the r)) gss)"
  have unf: "infer_guard Ts ?pn \<phi> =
      (if 0 < n \<and> length Ts = n \<and> list_all (\<lambda>r. case r of Some (g # gs) \<Rightarrow> True | _ \<Rightarrow> False) gss then
        (if Formula.nfv G = n \<and> list_all (\<lambda>c. list_all (\<lambda>g. Formula.fv g \<subseteq> {c}) (the (gss ! c))) [0..<n]
         then Some (Formula.LetPast p G (Formula.Pred p (map Formula.Var [0..<n]))) else None)
       else None)"
    unfolding infer_guard_def gss_def G_def Let_def by simp
  from assms[unfolded unf] have n: "0 < n"
    and all: "list_all (\<lambda>r. case r of Some (g # gs) \<Rightarrow> True | _ \<Rightarrow> False) gss"
    and nfvG: "Formula.nfv G = n"
    and \<gamma>: "\<gamma> = Formula.LetPast p G (Formula.Pred p (map Formula.Var [0..<n]))"
    by (auto split: if_splits)
  have some: "\<exists>gs. gss ! c = Some gs \<and> gs \<noteq> [] \<and> gen ?pn GCur Ts c c \<phi> = Some gs" if "c < n" for c
  proof -
    from that have "gss ! c \<in> set gss"
      by (simp add: gss_def)
    with all have "case gss ! c of Some (g # gs) \<Rightarrow> True | _ \<Rightarrow> False"
      by (simp add: list_all_iff)
    with that show ?thesis
      by (auto simp: gss_def split: option.splits list.splits)
  qed
  define D where "D = (\<lambda>c. disj_list (the (gss ! c)))"
  have G_eq: "G = conj_list (map D [0..<n])"
    by (auto simp: G_def D_def gss_def intro!: arg_cong[where f = conj_list] map_cong)
  have Dprops: "Formula.fv (D c) = {c} \<and> safe_formula (D c) \<and> Safety.future_bounded (D c) \<and>
      safe_letpast ?pn (D c) \<le> PastRec" if "c < n" for c
  proof -
    from some[OF that] obtain gs where gs: "gss ! c = Some gs" "gs \<noteq> []" "gen ?pn GCur Ts c c \<phi> = Some gs"
      by blast
    have P: "Formula.fv g = {c} \<and> safe_formula g \<and> Safety.future_bounded g \<and> safe_letpast ?pn g \<le> PastRec"
      if "g \<in> set gs" for g
      using gen_props[OF gs(3) that] by (simp add: gbound_def)
    have "Formula.fv (disj_list gs) = {c}"
      by (rule fv_disj_list[OF gs(2)]) (use P in blast)
    moreover have "safe_formula (disj_list gs)"
      by (rule safe_disj_list[OF gs(2)]) (use P in blast)
    moreover have "Safety.future_bounded (disj_list gs)"
      using P by (simp add: props_disj_list(1)[OF gs(2)])
    moreover have "safe_letpast ?pn (disj_list gs) \<le> PastRec"
      unfolding props_disj_list(2)[OF gs(2)] using P by (auto intro!: Sup_rec_safety_le)
    ultimately show ?thesis
      unfolding D_def gs(1) option.sel by blast
  qed
  have ne: "map D [0..<n] \<noteq> []"
    using n by simp
  have fvG: "Formula.fv G = {0..<n}"
    unfolding G_eq props_conj_list(1)[OF ne] using Dprops by auto
  have safeG: "safe_formula G"
    unfolding G_eq by (rule props_conj_list(2)[OF ne]) (use Dprops in auto)
  have fbG: "Safety.future_bounded G"
    unfolding G_eq props_conj_list(3)[OF ne] using Dprops by auto
  have slG: "safe_letpast ?pn G \<le> PastRec"
    unfolding G_eq props_conj_list(4)[OF ne] using Dprops by (auto intro!: Sup_rec_safety_le)
  show "safe_formula \<gamma>"
    unfolding \<gamma> using nfvG fvG safeG slG by simp
  show "Safety.future_bounded \<gamma>"
    unfolding \<gamma> using nfvG fbG slG by simp
  show "safe_letpast ?pn \<gamma> = Unused"
    unfolding \<gamma> using nfvG by simp
  show fv\<gamma>: "Formula.fv \<gamma> = {0..<n}"
    unfolding \<gamma> by auto
  have "insert 0 (Suc ` {0..<n}) = {0..n}"
    by (auto simp: image_iff)
  moreover have "Max {0..n} = n"
    by (rule Max_eqI) simp_all
  ultimately show "Formula.nfv \<gamma> = n"
    using fv\<gamma> by (simp add: Formula.nfv_def)
qed

text \<open>A recursive definition without a guard is safe if the guard can be inferred and the body meets
  the conditions on a body.\<close>

corollary safe_LetRec_inferred:
  assumes "infer_guard Ts (p, n) \<phi> = Some \<gamma>"
    and "safe_letrec (p, n) \<phi> \<le> RPos" "safe_letpast (p, n) \<phi> \<le> NonFutuRec" "Formula.fv \<phi> = {0..<n}"
    and "safe_formula \<phi>" "safe_formula \<psi>"
  shows "safe_formula (Formula.LetRec p \<gamma> \<phi> \<psi>)"
  using infer_guard_safe[OF assms(1)] assms(2-) by simp

corollary future_bounded_LetRec_inferred:
  assumes "infer_guard Ts (p, n) \<phi> = Some \<gamma>"
    and "safe_letpast (p, n) \<phi> \<le> NonFutuRec" "Safety.future_bounded \<phi>" "Safety.future_bounded \<psi>"
  shows "Safety.future_bounded (Formula.LetRec p \<gamma> \<phi> \<psi>)"
  using infer_guard_safe[OF assms(1)] assms(2-) by simp

(*<*)
end
(*>*)
