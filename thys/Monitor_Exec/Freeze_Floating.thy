(*<*)
theory Freeze_Floating
  imports "Monitor_Algorithm.Monitor" "MFODL_Logic.Preparation"
begin
(*>*)

section \<open>Floating of subformulas out of freezes\<close>

text \<open>The monitor evaluates several copies of the body @{text \<psi>} of
  @{term "Formula.Frz p \<phi> \<psi>"} and may replay the body for the frozen tables.  A subformula
  @{text \<chi>} of @{text \<psi>} that does not depend on @{text p} has the same value in all of them, so
  that one evaluation outside the freeze suffices:

  @{text "FRZ p = \<phi> IN \<psi>[\<chi>]"} is equivalent to @{text "LET r = \<chi> IN FRZ p = \<phi> IN \<psi>[r(xs)]"},

  where @{text r} is fresh, @{text xs} are the free variables of @{text \<chi>}, and @{text \<chi>} mentions no
  predicate that @{text \<psi>} binds above it.  Without this step, each freeze nested in the
  body of another one multiplies the time by a constant factor.

  @{text float_opt} applies the equivalence to every freeze, whether the rewriter or the user wrote
  it, and moves each subformula past all the freezes on which it does not depend.\<close>

subsection \<open>Renumbering of free variables\<close>

text \<open>The columns of a definition are its free variables, which must be @{text "0, \<dots>, k - 1"}.  A
  subformula with other free variables is renumbered.\<close>

primrec map_trm :: "(nat \<Rightarrow> nat) \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm" where
  "map_trm f (Formula.Var x) = Formula.Var (f x)"
| "map_trm f (Formula.Const c) = Formula.Const c"
| "map_trm f (Formula.Plus x y) = Formula.Plus (map_trm f x) (map_trm f y)"
| "map_trm f (Formula.Minus x y) = Formula.Minus (map_trm f x) (map_trm f y)"
| "map_trm f (Formula.UMinus x) = Formula.UMinus (map_trm f x)"
| "map_trm f (Formula.Mult x y) = Formula.Mult (map_trm f x) (map_trm f y)"
| "map_trm f (Formula.Div x y) = Formula.Div (map_trm f x) (map_trm f y)"
| "map_trm f (Formula.Mod x y) = Formula.Mod (map_trm f x) (map_trm f y)"
| "map_trm f (Formula.F2i x) = Formula.F2i (map_trm f x)"
| "map_trm f (Formula.I2f x) = Formula.I2f (map_trm f x)"

definition lift_var :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "lift_var k f x = (if x < k then x else f (x - k) + k)"

primrec map_vars :: "(nat \<Rightarrow> nat) \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "map_vars f (Formula.Pred e ts) = Formula.Pred e (map (map_trm f) ts)"
| "map_vars f (Formula.Let p \<phi> \<psi>) = Formula.Let p \<phi> (map_vars f \<psi>)"
| "map_vars f (Formula.Frz p \<phi> \<psi>) = Formula.Frz p \<phi> (map_vars f \<psi>)"
| "map_vars f (Formula.LetPast p \<phi> \<psi>) = Formula.LetPast p \<phi> (map_vars f \<psi>)"
| "map_vars f (Formula.LetRec p \<phi> \<psi>) = Formula.LetRec p \<phi> (map_vars f \<psi>)"
| "map_vars f (Formula.Eq t1 t2) = Formula.Eq (map_trm f t1) (map_trm f t2)"
| "map_vars f (Formula.Less t1 t2) = Formula.Less (map_trm f t1) (map_trm f t2)"
| "map_vars f (Formula.LessEq t1 t2) = Formula.LessEq (map_trm f t1) (map_trm f t2)"
| "map_vars f (Formula.TP t) = Formula.TP (map_trm f t)"
| "map_vars f (Formula.TS t) = Formula.TS (map_trm f t)"
| "map_vars f (Formula.Neg \<phi>) = Formula.Neg (map_vars f \<phi>)"
| "map_vars f (Formula.Or \<phi> \<psi>) = Formula.Or (map_vars f \<phi>) (map_vars f \<psi>)"
| "map_vars f (Formula.And \<phi> \<psi>) = Formula.And (map_vars f \<phi>) (map_vars f \<psi>)"
| "map_vars f (Formula.Ands l) = Formula.Ands (map (map_vars f) l)"
| "map_vars f (Formula.Exists t \<phi>) = Formula.Exists t (map_vars (lift_var 1 f) \<phi>)"
| "map_vars f (Formula.Agg y \<omega> tys t \<phi>) = Formula.Agg (f y) \<omega> tys
     (map_trm (lift_var (length tys) f) t) (map_vars (lift_var (length tys) f) \<phi>)"
| "map_vars f (Formula.Prev I \<phi>) = Formula.Prev I (map_vars f \<phi>)"
| "map_vars f (Formula.Next I \<phi>) = Formula.Next I (map_vars f \<phi>)"
| "map_vars f (Formula.Since \<phi> I \<psi>) = Formula.Since (map_vars f \<phi>) I (map_vars f \<psi>)"
| "map_vars f (Formula.Until \<phi> I \<psi>) = Formula.Until (map_vars f \<phi>) I (map_vars f \<psi>)"
| "map_vars f (Formula.Trigger \<phi> I \<psi>) = Formula.Trigger (map_vars f \<phi>) I (map_vars f \<psi>)"
| "map_vars f (Formula.Release \<phi> I \<psi>) = Formula.Release (map_vars f \<phi>) I (map_vars f \<psi>)"
| "map_vars f (Formula.MatchF I r) = Formula.MatchF I (Regex.map_regex (map_vars f) r)"
| "map_vars f (Formula.MatchP I r) = Formula.MatchP I (Regex.map_regex (map_vars f) r)"

text \<open>The position of @{text x} in @{text vs}.\<close>

definition var_pos :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "var_pos vs x = length (takeWhile ((\<noteq>) x) vs)"

lemma size_regex_map_same:
  "(\<And>x. x \<in> Regex.atms r \<Longrightarrow> g (h x) = g x) \<Longrightarrow> Regex.size_regex g (Regex.map_regex h r) = Regex.size_regex g r"
  by (induct r) auto

lemma size_map_vars[simp]: "size (map_vars f \<phi>) = size \<phi>"
  by (induct \<phi> arbitrary: f) (auto simp: o_def size_regex_map_same size_list_conv_sum_list intro!: arg_cong[where f=sum_list] cong: map_cong)

subsection \<open>Names\<close>

text \<open>@{text "float_name L k"}, the name of the @{text k}-th definition, is @{text L} underscores and
  the digits of @{text k}.  It is longer than @{text L}, which is the length of the longest name that
  the formula mentions or binds (@{const max_name_len}), and so differs from all of them.\<close>

fun digits :: "nat \<Rightarrow> string" where
  "digits n = (if n < 10 then [char_of (48 + n)] else digits (n div 10) @ [char_of (48 + n mod 10)])"

declare digits.simps[simp del]

definition float_name :: "nat \<Rightarrow> nat \<Rightarrow> Formula.name" where
  "float_name L k = string8_literal (String.implode (replicate L CHR ''_'' @ digits k))"

subsection \<open>Levels\<close>

text \<open>The level of a predicate is the number of freezes that enclose its binder, counting the freeze
  itself if the freeze binds it; free predicates have level 0.  The environment of the traversal
  maps the predicates in scope to their name in the new formula and their level.  The level of a
  formula is the largest level of the predicates that occur in it.  Below @{text D} freezes, a
  subformula of level @{text "m < D"} can move out of the innermost @{text "D - m"} ones.\<close>

type_synonym lenv = "((Formula.name \<times> nat) \<times> (Formula.name \<times> nat)) list"

definition look :: "lenv \<Rightarrow> Formula.name \<times> nat \<Rightarrow> Formula.name \<times> nat" where
  "look \<rho> pn = (case map_of \<rho> pn of Some x \<Rightarrow> x | None \<Rightarrow> (fst pn, 0))"

fun level :: "lenv \<Rightarrow> 't Formula.formula \<Rightarrow> nat" where
  "level \<rho> (Formula.Pred e ts) = snd (look \<rho> (e, length ts))"
| "level \<rho> (Formula.Let p \<phi> \<psi>) = max (level \<rho> \<phi>) (level (((p, Formula.nfv \<phi>), (p, 0)) # \<rho>) \<psi>)"
| "level \<rho> (Formula.Frz p \<phi> \<psi>) = max (level \<rho> \<phi>) (level (((p, Formula.nfv \<phi>), (p, 0)) # \<rho>) \<psi>)"
| "level \<rho> (Formula.LetPast p \<phi> \<psi>) = (let \<rho>' = ((p, Formula.nfv \<phi>), (p, 0)) # \<rho> in max (level \<rho>' \<phi>) (level \<rho>' \<psi>))"
| "level \<rho> (Formula.LetRec p \<phi> \<psi>) = (let \<rho>' = ((p, Formula.nfv \<phi>), (p, 0)) # \<rho> in max (level \<rho>' \<phi>) (level \<rho>' \<psi>))"
| "level \<rho> (Formula.Neg \<phi>) = level \<rho> \<phi>"
| "level \<rho> (Formula.Exists t \<phi>) = level \<rho> \<phi>"
| "level \<rho> (Formula.Agg y \<omega> tys f \<phi>) = level \<rho> \<phi>"
| "level \<rho> (Formula.Prev I \<phi>) = level \<rho> \<phi>"
| "level \<rho> (Formula.Next I \<phi>) = level \<rho> \<phi>"
| "level \<rho> (Formula.Or \<phi> \<psi>) = max (level \<rho> \<phi>) (level \<rho> \<psi>)"
| "level \<rho> (Formula.And \<phi> \<psi>) = max (level \<rho> \<phi>) (level \<rho> \<psi>)"
| "level \<rho> (Formula.Since \<phi> I \<psi>) = max (level \<rho> \<phi>) (level \<rho> \<psi>)"
| "level \<rho> (Formula.Until \<phi> I \<psi>) = max (level \<rho> \<phi>) (level \<rho> \<psi>)"
| "level \<rho> (Formula.Trigger \<phi> I \<psi>) = max (level \<rho> \<phi>) (level \<rho> \<psi>)"
| "level \<rho> (Formula.Release \<phi> I \<psi>) = max (level \<rho> \<phi>) (level \<rho> \<psi>)"
| "level \<rho> (Formula.Ands l) = foldr max (map (level \<rho>) l) 0"
| "level \<rho> (Formula.MatchF I r) = foldr max (regex_list (\<lambda>\<phi>. [level \<rho> \<phi>]) r) 0"
| "level \<rho> (Formula.MatchP I r) = foldr max (regex_list (\<lambda>\<phi>. [level \<rho> \<phi>]) r) 0"
| "level \<rho> _ = 0"

text \<open>A definition is worth its table only if it saves the evaluation of an operator that looks at
  other time points.\<close>

fun stateful :: "'t Formula.formula \<Rightarrow> bool" where
  "stateful (Formula.Pred e ts) = False"
| "stateful (Formula.Eq t1 t2) = False"
| "stateful (Formula.Less t1 t2) = False"
| "stateful (Formula.LessEq t1 t2) = False"
| "stateful (Formula.TP t) = False"
| "stateful (Formula.TS t) = False"
| "stateful (Formula.Let p \<phi> \<psi>) = (stateful \<phi> \<or> stateful \<psi>)"
| "stateful (Formula.Neg \<phi>) = stateful \<phi>"
| "stateful (Formula.Or \<phi> \<psi>) = (stateful \<phi> \<or> stateful \<psi>)"
| "stateful (Formula.And \<phi> \<psi>) = (stateful \<phi> \<or> stateful \<psi>)"
| "stateful (Formula.Ands l) = (\<exists>\<phi> \<in> set l. stateful \<phi>)"
| "stateful (Formula.Exists t \<phi>) = stateful \<phi>"
| "stateful (Formula.Agg y \<omega> tys f \<phi>) = stateful \<phi>"
| "stateful _ = True"

text \<open>@{text "cand D \<rho> \<phi>"} decides whether @{text \<phi>} becomes a definition, and returns its level, the
  renumbered formula and the arguments of the atom that takes its place.  The definition must be
  monitorable by itself; this is checked on the renumbered formula.\<close>

definition cand :: "nat \<Rightarrow> lenv \<Rightarrow> 't Formula.formula \<Rightarrow> (nat \<times> 't Formula.formula \<times> nat list) option" where
  "cand D \<rho> \<phi> = (if D = 0 \<or> \<not> stateful \<phi> then None else let m = level \<rho> \<phi> in
     if D \<le> m then None else let vs = sort (Formula.fv_list \<phi>); \<chi> = map_vars (var_pos vs) \<phi> in
     if safe_formula \<chi> then Some (m, \<chi>, vs) else None)"

lemma cand_size[termination_simp]: "cand D \<rho> \<phi> = Some (m, \<chi>, vs) \<Longrightarrow> size \<chi> = size \<phi>"
  by (auto simp: cand_def Let_def split: if_splits)

type_synonym 't bnd = "nat \<times> nat \<times> 't Formula.formula"

subsection \<open>Floating\<close>

text \<open>One traversal collects the definitions, each with its level @{text l} and its index @{text k}.
  @{text "flt n D \<rho> \<phi>"} floats @{text \<phi>} below @{text D} freezes, with @{text n} as the next index.  The
  largest candidates are taken first, and @{text flt_in} continues inside them: what depends on
  fewer freezes than the candidate moves further.  The definition of a @{const Formula.Let} in the
  body of a freeze moves out by the same rule, so that the subformulas that mention it can follow.
  A freeze below @{text D} others binds the definitions of level @{text D}, in the order in which they were
  collected, and passes on those of lower level.\<close>

context
  fixes L :: nat
begin

definition lets :: "'t bnd list \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "lets bs \<phi> = foldr (\<lambda>(_, k, \<chi>). Formula.Let (float_name L k) \<chi>) bs \<phi>"

function (sequential) flt :: "nat \<Rightarrow> nat \<Rightarrow> lenv \<Rightarrow> 't Formula.formula \<Rightarrow> nat \<times> 't bnd list \<times> 't Formula.formula"
  and flt_in :: "nat \<Rightarrow> nat \<Rightarrow> lenv \<Rightarrow> 't Formula.formula \<Rightarrow> nat \<times> 't bnd list \<times> 't Formula.formula"
  and flt_list :: "nat \<Rightarrow> nat \<Rightarrow> lenv \<Rightarrow> 't Formula.formula list \<Rightarrow> nat \<times> 't bnd list \<times> 't Formula.formula list"
  and flt_regex :: "nat \<Rightarrow> nat \<Rightarrow> lenv \<Rightarrow> 't Formula.formula Regex.regex \<Rightarrow> nat \<times> 't bnd list \<times> 't Formula.formula Regex.regex" where
  "flt n D \<rho> \<phi> = (case cand D \<rho> \<phi> of
      Some (m, \<chi>, vs) \<Rightarrow> (let (n1, b1, \<chi>') = flt_in n m \<rho> \<chi> in
        (Suc n1, b1 @ [(m, n1, \<chi>')], Formula.Pred (float_name L n1) (map Formula.Var vs)))
    | None \<Rightarrow> flt_in n D \<rho> \<phi>)"
| "flt_in n D \<rho> (Formula.Pred e ts) = (n, [], Formula.Pred (fst (look \<rho> (e, length ts))) ts)"
| "flt_in n D \<rho> (Formula.Let p \<phi> \<psi>) = (let m = level \<rho> \<phi> in
     if m < D then (let (n1, b1, \<phi>') = flt_in n m \<rho> \<phi>;
         (n2, b2, \<psi>') = flt (Suc n1) D (((p, Formula.nfv \<phi>), (float_name L n1, m)) # \<rho>) \<psi> in
       (n2, b1 @ (m, n1, \<phi>') # b2, \<psi>'))
     else (let (n1, b1, \<phi>') = flt n D \<rho> \<phi>;
         (n2, b2, \<psi>') = flt n1 D (((p, Formula.nfv \<phi>), (p, D)) # \<rho>) \<psi> in
       (n2, b1 @ b2, Formula.Let p \<phi>' \<psi>')))"
| "flt_in n D \<rho> (Formula.Frz p \<phi> \<psi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi>;
       (n2, b2, \<psi>') = flt n1 (Suc D) (((p, Formula.nfv \<phi>), (p, Suc D)) # \<rho>) \<psi> in
     (n2, b1 @ filter (\<lambda>(l, _). l < D) b2, lets (filter (\<lambda>(l, _). \<not> l < D) b2) (Formula.Frz p \<phi>' \<psi>')))"
| "flt_in n D \<rho> (Formula.LetPast p \<phi> \<psi>) = (let \<rho>' = ((p, Formula.nfv \<phi>), (p, D)) # \<rho>;
       (n1, b1, \<phi>') = flt n D \<rho>' \<phi>; (n2, b2, \<psi>') = flt n1 D \<rho>' \<psi> in
     (n2, b1 @ b2, Formula.LetPast p \<phi>' \<psi>'))"
| "flt_in n D \<rho> (Formula.LetRec p \<phi> \<psi>) = (let \<rho>' = ((p, Formula.nfv \<phi>), (p, D)) # \<rho>;
       (n1, b1, \<phi>') = flt n D \<rho>' \<phi>; (n2, b2, \<psi>') = flt n1 D \<rho>' \<psi> in
     (n2, b1 @ b2, Formula.LetRec p \<phi>' \<psi>'))"
| "flt_in n D \<rho> (Formula.Neg \<phi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi> in (n1, b1, Formula.Neg \<phi>'))"
| "flt_in n D \<rho> (Formula.Or \<phi> \<psi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi>; (n2, b2, \<psi>') = flt n1 D \<rho> \<psi> in
     (n2, b1 @ b2, Formula.Or \<phi>' \<psi>'))"
| "flt_in n D \<rho> (Formula.And \<phi> \<psi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi>; (n2, b2, \<psi>') = flt n1 D \<rho> \<psi> in
     (n2, b1 @ b2, Formula.And \<phi>' \<psi>'))"
| "flt_in n D \<rho> (Formula.Ands l) = (let (n1, b1, l') = flt_list n D \<rho> l in (n1, b1, Formula.Ands l'))"
| "flt_in n D \<rho> (Formula.Exists t \<phi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi> in (n1, b1, Formula.Exists t \<phi>'))"
| "flt_in n D \<rho> (Formula.Agg y \<omega> tys f \<phi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi> in (n1, b1, Formula.Agg y \<omega> tys f \<phi>'))"
| "flt_in n D \<rho> (Formula.Prev I \<phi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi> in (n1, b1, Formula.Prev I \<phi>'))"
| "flt_in n D \<rho> (Formula.Next I \<phi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi> in (n1, b1, Formula.Next I \<phi>'))"
| "flt_in n D \<rho> (Formula.Since \<phi> I \<psi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi>; (n2, b2, \<psi>') = flt n1 D \<rho> \<psi> in
     (n2, b1 @ b2, Formula.Since \<phi>' I \<psi>'))"
| "flt_in n D \<rho> (Formula.Until \<phi> I \<psi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi>; (n2, b2, \<psi>') = flt n1 D \<rho> \<psi> in
     (n2, b1 @ b2, Formula.Until \<phi>' I \<psi>'))"
| "flt_in n D \<rho> (Formula.Trigger \<phi> I \<psi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi>; (n2, b2, \<psi>') = flt n1 D \<rho> \<psi> in
     (n2, b1 @ b2, Formula.Trigger \<phi>' I \<psi>'))"
| "flt_in n D \<rho> (Formula.Release \<phi> I \<psi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi>; (n2, b2, \<psi>') = flt n1 D \<rho> \<psi> in
     (n2, b1 @ b2, Formula.Release \<phi>' I \<psi>'))"
| "flt_in n D \<rho> (Formula.MatchF I r) = (let (n1, b1, r') = flt_regex n D \<rho> r in (n1, b1, Formula.MatchF I r'))"
| "flt_in n D \<rho> (Formula.MatchP I r) = (let (n1, b1, r') = flt_regex n D \<rho> r in (n1, b1, Formula.MatchP I r'))"
| "flt_in n D \<rho> \<phi> = (n, [], \<phi>)"
| "flt_list n D \<rho> [] = (n, [], [])"
| "flt_list n D \<rho> (\<phi> # l) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi>; (n2, b2, l') = flt_list n1 D \<rho> l in
     (n2, b1 @ b2, \<phi>' # l'))"
| "flt_regex n D \<rho> (Regex.Skip k) = (n, [], Regex.Skip k)"
| "flt_regex n D \<rho> (Regex.Test \<phi>) = (let (n1, b1, \<phi>') = flt n D \<rho> \<phi> in (n1, b1, Regex.Test \<phi>'))"
| "flt_regex n D \<rho> (Regex.Plus r s) = (let (n1, b1, r') = flt_regex n D \<rho> r; (n2, b2, s') = flt_regex n1 D \<rho> s in
     (n2, b1 @ b2, Regex.Plus r' s'))"
| "flt_regex n D \<rho> (Regex.Times r s) = (let (n1, b1, r') = flt_regex n D \<rho> r; (n2, b2, s') = flt_regex n1 D \<rho> s in
     (n2, b1 @ b2, Regex.Times r' s'))"
| "flt_regex n D \<rho> (Regex.Star r) = (let (n1, b1, r') = flt_regex n D \<rho> r in (n1, b1, Regex.Star r'))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>x. case x of
      Inl (Inl (_, _, _, \<phi>)) \<Rightarrow> 2 * size \<phi> + 1 | Inl (Inr (_, _, _, \<phi>)) \<Rightarrow> 2 * size \<phi>
    | Inr (Inl (_, _, _, l)) \<Rightarrow> 2 * size_list size l + 1 | Inr (Inr (_, _, _, r)) \<Rightarrow> 2 * Regex.size_regex size r + 1)")
    (auto simp: cand_size)

end

definition float_rw :: "'t Formula.formula \<Rightarrow> 't Formula.formula" where
  "float_rw \<phi> = snd (snd (flt (max_name_len (pred_names \<phi>)) 0 0 [] \<phi>))"

text \<open>Floating can lose monitorability below a @{const Formula.LetRec}.  Its boundedness check accepts
  the result of an aggregation as a column of the recursive predicate only if the aggregation refers to that
  predicate at earlier time points alone.  A definition with such a reference counts as a reference at the
  current time point where it is used.  So @{text "LETREC p(x) = P(x) OR (FRZ q(y) = Q(y) IN
  ((q(x) AND p(x)) OR (x <- CNT y; (q(y) AND PREVIOUS p(y))))) IN p(x)"} is monitorable, but not with
  @{text "PREVIOUS p(y)"} bound outside the freeze.  The original is kept in this case.\<close>

definition float_opt :: "ty Formula.formula \<Rightarrow> ty Formula.formula" where
  "float_opt \<phi> = (let \<phi>' = float_rw \<phi> in if mmonitorable \<phi>' then \<phi>' else \<phi>)"

(*<*)
end
(*>*)
