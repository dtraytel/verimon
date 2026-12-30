(*<*)
theory Let_Inlining
  imports Freeze_Floating
begin
(*>*)

section \<open>Inlining of definitions that are used once\<close>

text \<open>A definition that is used once saves no work, but it hides its formula from the rewrites and
  from the join: the quantifier in @{text "LET r(x,y) = ONCE[I] A(x,y) IN \<exists>y. r(x,y)"} moves into the
  window only if the window takes the place of the atom, and the columns of the window are ordered by the
  definition and not by the use.  @{text inline_opt} replaces the atom by the definition.\<close>

subsection \<open>Replacing the uses\<close>

definition var_of :: "Formula.trm \<Rightarrow> nat" where
  "var_of t = (case t of Formula.Var x \<Rightarrow> x | _ \<Rightarrow> 0)"

text \<open>@{text "inline pn \<phi> \<psi>"} replaces the atoms of the predicate @{text pn} by @{text \<phi>}, with
  the arguments of the atom in place of the variables @{text "0, \<dots>, snd pn - 1"}.  It leaves alone the
  atoms with other arguments than variables, those below a definition of a predicate that @{text \<phi>}
  mentions, and those in the body of
  @{const Formula.Frz}, @{const Formula.LetPast} or @{const Formula.LetRec}, which may be evaluated
  several times.  It also leaves alone those below an aggregation: a window that has a name keeps the
  aggregation over it up to date, while an aggregation written over a window is computed with the
  window at every time point.\<close>

primrec inline :: "Formula.name \<times> nat \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "inline pn \<phi> (Formula.Pred e ts) = (if (e, length ts) = pn \<and> list_all Formula.is_Var ts
     then map_vars (\<lambda>i. var_of (ts ! i)) \<phi> else Formula.Pred e ts)"
| "inline pn \<phi> (Formula.Let p \<alpha> \<beta>) = Formula.Let p (inline pn \<phi> \<alpha>)
     (if p = fst pn \<or> p \<in> set (pred_names \<phi>) then \<beta> else inline pn \<phi> \<beta>)"
| "inline pn \<phi> (Formula.Frz p \<alpha> \<beta>) = Formula.Frz p \<alpha> \<beta>"
| "inline pn \<phi> (Formula.LetPast p \<alpha> \<beta>) = Formula.LetPast p \<alpha> \<beta>"
| "inline pn \<phi> (Formula.LetRec p \<alpha> \<beta>) = Formula.LetRec p \<alpha> \<beta>"
| "inline pn \<phi> (Formula.Eq t1 t2) = Formula.Eq t1 t2"
| "inline pn \<phi> (Formula.Less t1 t2) = Formula.Less t1 t2"
| "inline pn \<phi> (Formula.LessEq t1 t2) = Formula.LessEq t1 t2"
| "inline pn \<phi> (Formula.TP t) = Formula.TP t"
| "inline pn \<phi> (Formula.TS t) = Formula.TS t"
| "inline pn \<phi> (Formula.Neg \<alpha>) = Formula.Neg (inline pn \<phi> \<alpha>)"
| "inline pn \<phi> (Formula.Or \<alpha> \<beta>) = Formula.Or (inline pn \<phi> \<alpha>) (inline pn \<phi> \<beta>)"
| "inline pn \<phi> (Formula.And \<alpha> \<beta>) = Formula.And (inline pn \<phi> \<alpha>) (inline pn \<phi> \<beta>)"
| "inline pn \<phi> (Formula.Ands l) = Formula.Ands (map (inline pn \<phi>) l)"
| "inline pn \<phi> (Formula.Exists t \<alpha>) = Formula.Exists t (inline pn \<phi> \<alpha>)"
| "inline pn \<phi> (Formula.Agg y \<omega> tys f \<alpha>) = Formula.Agg y \<omega> tys f \<alpha>"
| "inline pn \<phi> (Formula.Prev I \<alpha>) = Formula.Prev I (inline pn \<phi> \<alpha>)"
| "inline pn \<phi> (Formula.Next I \<alpha>) = Formula.Next I (inline pn \<phi> \<alpha>)"
| "inline pn \<phi> (Formula.Since \<alpha> I \<beta>) = Formula.Since (inline pn \<phi> \<alpha>) I (inline pn \<phi> \<beta>)"
| "inline pn \<phi> (Formula.Until \<alpha> I \<beta>) = Formula.Until (inline pn \<phi> \<alpha>) I (inline pn \<phi> \<beta>)"
| "inline pn \<phi> (Formula.Trigger \<alpha> I \<beta>) = Formula.Trigger \<alpha> I \<beta>"
| "inline pn \<phi> (Formula.Release \<alpha> I \<beta>) = Formula.Release \<alpha> I \<beta>"
| "inline pn \<phi> (Formula.MatchF I r) = Formula.MatchF I r"
| "inline pn \<phi> (Formula.MatchP I r) = Formula.MatchP I r"

subsection \<open>Rewrite\<close>

text \<open>The definition goes if its predicate occurs at most once and does not occur any more
  afterwards.\<close>

definition inline_let :: "Formula.name \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "inline_let p \<phi> \<psi> = (let n = Formula.nfv \<phi>; \<psi>' = inline (p, n) \<phi> \<psi> in
     if {0..<n} \<subseteq> Formula.fv \<phi> \<and> count_list (pred_names \<psi>) p \<le> 1 \<and>
       p \<notin> set (pred_names \<phi>) \<and> p \<notin> set (pred_names \<psi>')
     then \<psi>' else Formula.Let p \<phi> \<psi>)"

primrec inline_rw :: "'t Formula.formula \<Rightarrow> 't Formula.formula" where
  "inline_rw (Formula.Pred e ts) = Formula.Pred e ts"
| "inline_rw (Formula.Let p \<phi> \<psi>) = inline_let p (inline_rw \<phi>) (inline_rw \<psi>)"
| "inline_rw (Formula.Frz p \<phi> \<psi>) = Formula.Frz p (inline_rw \<phi>) (inline_rw \<psi>)"
| "inline_rw (Formula.LetPast p \<phi> \<psi>) = Formula.LetPast p (inline_rw \<phi>) (inline_rw \<psi>)"
| "inline_rw (Formula.LetRec p \<phi> \<psi>) = Formula.LetRec p (inline_rw \<phi>) (inline_rw \<psi>)"
| "inline_rw (Formula.Eq t1 t2) = Formula.Eq t1 t2"
| "inline_rw (Formula.Less t1 t2) = Formula.Less t1 t2"
| "inline_rw (Formula.LessEq t1 t2) = Formula.LessEq t1 t2"
| "inline_rw (Formula.TP t) = Formula.TP t"
| "inline_rw (Formula.TS t) = Formula.TS t"
| "inline_rw (Formula.Neg \<phi>) = Formula.Neg (inline_rw \<phi>)"
| "inline_rw (Formula.Or \<phi> \<psi>) = Formula.Or (inline_rw \<phi>) (inline_rw \<psi>)"
| "inline_rw (Formula.And \<phi> \<psi>) = Formula.And (inline_rw \<phi>) (inline_rw \<psi>)"
| "inline_rw (Formula.Ands l) = Formula.Ands (map inline_rw l)"
| "inline_rw (Formula.Exists t \<phi>) = Formula.Exists t (inline_rw \<phi>)"
| "inline_rw (Formula.Agg y \<omega> tys f \<phi>) = Formula.Agg y \<omega> tys f (inline_rw \<phi>)"
| "inline_rw (Formula.Prev I \<phi>) = Formula.Prev I (inline_rw \<phi>)"
| "inline_rw (Formula.Next I \<phi>) = Formula.Next I (inline_rw \<phi>)"
| "inline_rw (Formula.Since \<phi> I \<psi>) = Formula.Since (inline_rw \<phi>) I (inline_rw \<psi>)"
| "inline_rw (Formula.Until \<phi> I \<psi>) = Formula.Until (inline_rw \<phi>) I (inline_rw \<psi>)"
| "inline_rw (Formula.Trigger \<phi> I \<psi>) = Formula.Trigger (inline_rw \<phi>) I (inline_rw \<psi>)"
| "inline_rw (Formula.Release \<phi> I \<psi>) = Formula.Release (inline_rw \<phi>) I (inline_rw \<psi>)"
| "inline_rw (Formula.MatchF I r) = Formula.MatchF I (Regex.map_regex inline_rw r)"
| "inline_rw (Formula.MatchP I r) = Formula.MatchP I (Regex.map_regex inline_rw r)"

text \<open>The rewrite applies only if its result is monitorable.\<close>

definition inline_opt :: "ty Formula.formula \<Rightarrow> ty Formula.formula" where
  "inline_opt \<phi> = (let \<phi>' = inline_rw \<phi> in if mmonitorable \<phi>' then \<phi>' else \<phi>)"

(*<*)
end
(*>*)
