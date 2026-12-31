(*<*)
theory Exec_Preparation
  imports Exec_Compiler Freeze_Hoisting Freeze_Floating Let_Inlining Early_Join Release_Sharing Closure_Linearization "MFODL_Logic.Preparation"
begin
(*>*)



section \<open>Preparation of the formula\<close>

subsection \<open>Safety check\<close>

text \<open>The preparation checks the safety of its intermediate formulas. In
  @{const Formula.Ands}, a conjunct that is not safe and not a negation makes the conjunction not
  safe; the code equation says so without checking that conjunct a second time, which would take
  time exponential in the nesting depth of such conjunctions.  Likewise, a release with 0 in its
  interval is safe if the conjunction of its operands is, and the right operand is the first
  conjunct; @{text "safe_conjunct V"} is the condition on the other conjunct, which leaves the first
  one, with the free variables @{text V}, unvisited.\<close>

lemma safe_formula_remove_neg_unsafe: "\<not> safe_formula \<phi> \<Longrightarrow>
  safe_formula (remove_neg \<phi>) = (case \<phi> of Formula.Neg \<phi>' \<Rightarrow> safe_formula \<phi>' | _ \<Rightarrow> False)"
  by (cases \<phi>) simp_all

lemma safe_formula_Ands_code:
  "safe_formula (Formula.Ands l) = (let (pos, neg) = partition safe_formula l in pos \<noteq> [] \<and>
     list_all (\<lambda>\<phi>. case \<phi> of Formula.Neg \<phi>' \<Rightarrow> safe_formula \<phi>' | _ \<Rightarrow> False) neg \<and>
     \<Union>(set (map Formula.fv neg)) \<subseteq> \<Union>(set (map Formula.fv pos)))"
proof -
  have "list_all safe_formula (map remove_neg (filter (Not \<circ> safe_formula) l)) =
    list_all (\<lambda>\<phi>. case \<phi> of Formula.Neg \<phi>' \<Rightarrow> safe_formula \<phi>' | _ \<Rightarrow> False) (filter (Not \<circ> safe_formula) l)"
    by (auto simp: list_all_iff safe_formula_remove_neg_unsafe)
  then show ?thesis
    by simp
qed

definition safe_conjunct :: "nat set \<Rightarrow> 't Formula.formula \<Rightarrow> bool" where
  "safe_conjunct V \<psi> = (safe_assignment V \<psi> \<or> safe_formula \<psi> \<or> Formula.fv \<psi> \<subseteq> V \<and> (is_constraint \<psi> \<or>
     (case \<psi> of
        Formula.Neg \<psi>' \<Rightarrow> safe_formula \<psi>'
      | Formula.Trigger \<phi>' I \<psi>' \<Rightarrow> safe_dual True safe_formula \<phi>' I \<psi>'
      | Formula.Release \<phi>' I \<psi>' \<Rightarrow> bounded I \<and> \<not> mem I 0 \<and>
          safe_formula \<phi>' \<and> safe_formula \<psi>' \<and> Formula.fv \<phi>' = Formula.fv \<psi>'
      | _ \<Rightarrow> False)))"

lemma safe_formula_And_code:
  "safe_formula (Formula.And \<phi> \<psi>) \<longleftrightarrow> safe_formula \<phi> \<and> safe_conjunct (Formula.fv \<phi>) \<psi>"
  unfolding safe_formula.simps safe_conjunct_def ..

lemma safe_formula_Release_code:
  "safe_formula (Formula.Release \<phi> I \<psi>) \<longleftrightarrow> mem I 0 \<and> bounded I \<and> safe_formula \<psi> \<and>
     Formula.fv \<phi> \<subseteq> Formula.fv \<psi> \<and> safe_conjunct (Formula.fv \<psi>) \<phi>"
  unfolding safe_formula.simps(19) safe_formula_And_code by blast

declare [[code drop: safe_formula]]
lemmas safe_formula_code[code] = safe_formula.simps(1-9) safe_formula_And_code safe_formula_Ands_code
  safe_formula.simps(12-18) safe_formula_Release_code safe_formula.simps(20-)

subsection \<open>Quantifiers and comparisons moved inward\<close>

text \<open>@{text "\<exists>y. ONCE[I] \<phi>"} equals @{text "ONCE[I] (\<exists>y. \<phi>)"}, and likewise for
  @{text EVENTUALLY}; inside the window the projection happens once, on the entering tuples.\<close>

text \<open>Equality on formulas is not executable, so @{const Formula.TT} is recognised by its shape.\<close>

definition is_TT :: "'t Formula.formula \<Rightarrow> bool" where
  [simp]: "is_TT \<phi> \<longleftrightarrow> \<phi> = Formula.TT"

lemma is_TT_code[code]:
  "is_TT \<phi> = (case \<phi> of Formula.Eq (Formula.Const (EInt i)) (Formula.Const (EInt j)) \<Rightarrow>
      i = 0 \<and> j = 0 | _ \<Rightarrow> False)"
proof (cases \<phi>)
  case (Eq t1 t2)
  then show ?thesis
    by (cases t1; cases t2) (auto simp: Formula.TT_def split: event_data.split)
qed (simp_all add: Formula.TT_def)

fun ex_into :: "'t \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "ex_into t (Formula.Since \<phi> I \<psi>) =
     (if is_TT \<phi> then Formula.Since Formula.TT I (ex_into t \<psi>)
      else Formula.Exists t (Formula.Since \<phi> I \<psi>))"
| "ex_into t (Formula.Until \<phi> I \<psi>) =
     (if is_TT \<phi> then Formula.Until Formula.TT I (ex_into t \<psi>)
      else Formula.Exists t (Formula.Until \<phi> I \<psi>))"
| "ex_into t \<phi> = Formula.Exists t \<phi>"

text \<open>A comparison or an equality with a variable, conjoined to a window aggregation, or to a
  multiway conjunction containing one, filters the groups before they are built; conjoined to a
  Since or Until whose right operand binds its variables, it moves into the right operand, as
  such constraints do not depend on the time point: it then filters the tuples entering the window
  rather than the window's result at every time point.  An equality of a variable with a constant
  also instantiates the variable in a predicate it is conjoined to, which then matches only the
  events with that constant.\<close>

definition is_cmp :: "'t Formula.formula \<Rightarrow> bool" where
  "is_cmp c = (case c of Formula.Less _ _ \<Rightarrow> True | Formula.LessEq _ _ \<Rightarrow> True
     | Formula.Eq t1 t2 \<Rightarrow> \<not> (Formula.is_Const t1 \<and> Formula.is_Const t2) | _ \<Rightarrow> False)"

definition eqc :: "'t Formula.formula \<Rightarrow> (nat \<times> event_data) option" where
  "eqc c = (case c of
      Formula.Eq (Formula.Var x) (Formula.Const d) \<Rightarrow> Some (x, d)
    | Formula.Eq (Formula.Const d) (Formula.Var x) \<Rightarrow> Some (x, d)
    | _ \<Rightarrow> None)"

definition inst_trm :: "nat \<Rightarrow> event_data \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm" where
  "inst_trm x d t = (case t of Formula.Var y \<Rightarrow> (if y = x then Formula.Const d else t) | _ \<Rightarrow> t)"

text \<open>The predicate of a conjunction, under the equalities with constants conjoined to it.\<close>

fun and_sel :: "'t Formula.formula \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "and_sel (Formula.Pred r ts) c = (case eqc c of
      Some (x, d) \<Rightarrow> Formula.And (Formula.Pred r (map (inst_trm x d) ts)) c
    | None \<Rightarrow> Formula.And (Formula.Pred r ts) c)"
| "and_sel (Formula.And \<beta> c0) c = (if eqc c0 \<noteq> None \<and> eqc c \<noteq> None \<and> Formula.fv c \<subseteq> Formula.fv \<beta>
      then Formula.And (and_sel \<beta> c) c0 else Formula.And (Formula.And \<beta> c0) c)"
| "and_sel \<beta> c = Formula.And \<beta> c"

definition is_wagg :: "'t Formula.formula \<Rightarrow> bool" where
  "is_wagg e = (case e of Formula.Agg _ _ _ _ (Formula.Since _ _ _) \<Rightarrow> True
     | Formula.Agg _ _ _ _ (Formula.Until _ _ _) \<Rightarrow> True | _ \<Rightarrow> False)"

definition is_psel :: "'t Formula.formula \<Rightarrow> bool" where
  "is_psel e = (case e of Formula.Pred _ _ \<Rightarrow> True | Formula.And _ c0 \<Rightarrow> eqc c0 \<noteq> None | _ \<Rightarrow> False)"

definition cstr_into :: "'t Formula.formula \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula option" where
  "cstr_into c e = (if is_wagg e \<and> \<not> safe_formula c \<and> safe_formula e \<and> Formula.fv c \<subseteq> Formula.fv e
       then Some (Formula.And e c)
     else (case e of
       Formula.Since \<alpha> I \<beta> \<Rightarrow> (if safe_formula e \<and> Formula.fv c \<subseteq> Formula.fv \<beta>
         then Some (Formula.Since \<alpha> I (and_sel \<beta> c)) else None)
     | Formula.Until \<alpha> I \<beta> \<Rightarrow> (if safe_formula e \<and> Formula.fv c \<subseteq> Formula.fv \<beta>
         then Some (Formula.Until \<alpha> I (and_sel \<beta> c)) else None)
     | _ \<Rightarrow> (if is_psel e \<and> eqc c \<noteq> None \<and> safe_formula e \<and> Formula.fv c \<subseteq> Formula.fv e
         then Some (and_sel e c) else None)))"

fun ands_cstr :: "'t Formula.formula \<Rightarrow> 't Formula.formula list \<Rightarrow> 't Formula.formula list option" where
  "ands_cstr c [] = None"
| "ands_cstr c (e # es) = (case cstr_into c e of Some e' \<Rightarrow> Some (e' # es)
     | None \<Rightarrow> map_option ((#) e) (ands_cstr c es))"

definition and_cstr :: "'t Formula.formula \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "and_cstr X c = (if is_cmp c then (case X of
      Formula.Ands l \<Rightarrow> (case ands_cstr c l of Some l' \<Rightarrow> Formula.Ands l' | None \<Rightarrow> Formula.And X c)
    | _ \<Rightarrow> (case cstr_into c X of Some X' \<Rightarrow> X' | None \<Rightarrow> Formula.And X c))
    else Formula.And X c)"

definition cstr_map :: "'t Formula.formula \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "cstr_map c e = (case cstr_into c e of Some e' \<Rightarrow> e' | None \<Rightarrow> e)"

text \<open>In a multiway conjunction, each comparison or equality among the conjuncts is also moved into
  every other conjunct it applies to; it stays a conjunct itself.\<close>

definition ands_push :: "'t Formula.formula list \<Rightarrow> 't Formula.formula list" where
  "ands_push l = fold (\<lambda>c. map (cstr_map c)) (filter is_cmp l) l"

fun push_ex :: "'t Formula.formula \<Rightarrow> 't Formula.formula" where
  "push_ex (Formula.Exists t \<phi>) = ex_into t (push_ex \<phi>)"
| "push_ex (Formula.Neg \<phi>) = Formula.Neg (push_ex \<phi>)"
| "push_ex (Formula.Or \<phi> \<psi>) = Formula.Or (push_ex \<phi>) (push_ex \<psi>)"
| "push_ex (Formula.And \<phi> \<psi>) = (case \<psi> of
      Formula.Trigger _ _ _ \<Rightarrow> Formula.And \<phi> \<psi>
    | Formula.Release _ _ _ \<Rightarrow> Formula.And \<phi> \<psi>
    | _ \<Rightarrow> and_cstr (push_ex \<phi>) (push_ex \<psi>))"
| "push_ex (Formula.Ands l) = Formula.Ands (ands_push (map push_ex l))"
| "push_ex (Formula.Let p \<phi> \<psi>) = Formula.Let p (push_ex \<phi>) (push_ex \<psi>)"
| "push_ex (Formula.Agg y \<omega> tys f \<phi>) = Formula.Agg y \<omega> tys f (push_ex \<phi>)"
| "push_ex (Formula.Prev I \<phi>) = Formula.Prev I (push_ex \<phi>)"
| "push_ex (Formula.Next I \<phi>) = Formula.Next I (push_ex \<phi>)"
| "push_ex (Formula.Since \<phi> I \<psi>) = Formula.Since (push_ex \<phi>) I (push_ex \<psi>)"
| "push_ex (Formula.Until \<phi> I \<psi>) = Formula.Until (push_ex \<phi>) I (push_ex \<psi>)"
| "push_ex \<phi> = \<phi>"

text \<open>The conjunction's case distinction, folded into a test for structural induction.\<close>

lemma push_ex_And:
  "push_ex (Formula.And \<phi> \<psi>) = (if Formula.is_Trigger \<psi> \<or> Formula.is_Release \<psi>
     then Formula.And \<phi> \<psi> else and_cstr (push_ex \<phi>) (push_ex \<psi>))"
  by (cases \<psi>) simp_all

declare push_ex.simps(4)[simp del]

lemma fvi_ex_into[simp]: "Formula.fvi b (ex_into t \<phi>) = Formula.fvi (Suc b) \<phi>"
  by (induct t \<phi> arbitrary: b rule: ex_into.induct) auto

lemma sat_ex_into[simp]:
  "Formula.sat \<sigma> V v i (ex_into t \<phi>) = (\<exists>z. Formula.sat \<sigma> V (z # v) i \<phi>)"
  by (induct t \<phi> arbitrary: v i rule: ex_into.induct) auto

lemma safe_ex_into[simp]: "safe_formula (ex_into t \<phi>) = (safe_formula \<phi> \<and> 0 \<in> Formula.fv \<phi>)"
  by (induct t \<phi> rule: ex_into.induct) auto

lemma future_bounded_ex_into[simp]:
  "Safety.future_bounded (ex_into t \<phi>) = Safety.future_bounded \<phi>"
  by (induct t \<phi> rule: ex_into.induct) auto

lemma matches_ex_into[simp]:
  "Safety.matches v (ex_into t \<phi>) e = (\<exists>z. Safety.matches (z # v) \<phi> e)"
  by (induct t \<phi> arbitrary: v rule: ex_into.induct) (auto simp: Formula.TT_def)

subsection \<open>Prepared formula and initial state\<close>

text \<open>With rewriting on, the monitor starts on @{term "eprep True \<phi>"}, which evaluates a
  transitive closure written by squaring as the linear one, hoists frozen predicates, moves
  quantifiers and equalities with constants inward and floats subformulas out of the freezes on which
  they do not depend.  Floating comes after
  @{const frz_opt}, which turns some freezes into definitions, and after @{const push_ex}, whose
  targets a definition would hide.  The last one is @{const early_opt}, as the others expect a
  conjunction in one piece.
  With rewriting off (option @{text "-no_rw"}), @{term "eprep False \<phi>"} is @{text \<phi>} itself.\<close>

definition eprep :: "bool \<Rightarrow> ty Formula.formula \<Rightarrow> ty Formula.formula" where
  "eprep rw \<phi> = (if rw then early_opt (float_opt (push_ex (frz_opt (sq_opt \<phi>)))) else \<phi>)"

definition eminit_push :: "bool \<Rightarrow> ty Formula.formula \<Rightarrow> emstate" where
  "eminit_push rw \<phi> = eminit_safe (eprep rw \<phi>)"

lemma fvi_list_map_formula[simp]:
  "Formula.fvi_list b (Formula.formula.map_formula g \<phi>) = Formula.fvi_list b \<phi>"
proof (induction b \<phi> rule: Formula.fvi_list.induct)
  case (20 b I r)
  then show ?case
    by (induction r) auto
next
  case (21 b I r)
  then show ?case
    by (induction r) auto
qed (auto simp: fold_map comp_def cong: fold_cong)

text \<open>With rewriting on, @{const inline_opt} comes first, so that the multiway conversion joins what the
  definitions hid from it.  Then follows @{const share_opt}: the multiway conversion copies a release's
  right operand, and @{const float_opt} moves the definitions that it introduces out of the freezes on
  which they do not depend.\<close>

definition eminit_verimon where
  "eminit_verimon ix mw rw sig \<phi> =
     map_sum id (\<lambda>\<psi>. eindex ix (eminit_push rw
       ((if mw then convert_multiway else id) (if rw then share_opt (inline_opt \<psi>) else \<psi>))))
       (prepare_verimon rw sig \<phi>)"

subsection \<open>Monitoring without rewriting\<close>

text \<open>Without rewriting, @{const prepare_verimon} only type checks the formula, and the monitor
  starts on the type-checked formula, after the multiway conversion if that is asked for.\<close>

lemma prepare_verimon_no_rw:
  "prepare_verimon False sig \<phi> = Inr \<psi> \<Longrightarrow> type_check sig \<phi> = Inr \<psi>"
  by (auto simp: prepare_verimon_def split: sum.splits if_splits)

lemma eminit_verimon_no_rw:
  "eminit_verimon ix mw False sig \<phi> =
     map_sum id (\<lambda>\<psi>. eindex ix (eminit_safe (if mw then convert_multiway \<psi> else \<psi>)))
       (prepare_verimon False sig \<phi>)"
  by (simp add: eminit_verimon_def eminit_push_def eprep_def cong: if_cong)

lemma (in verimon_prepare) \<psi>_no_rw:
  "\<not> rw \<Longrightarrow> \<psi> = Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>"
  using prepare_\<psi> type_check_\<phi> prepare_verimon_no_rw by fastforce

(*<*)
end
(*>*)
