(*<*)
theory Release_Sharing
  imports Freeze_Floating "MFODL_Logic.Multiway"
begin
(*>*)

section \<open>Sharing the release's right operand\<close>

text \<open>For a release with 0 in its interval, @{const convert_multiway} copies the right operand
  into the left one, so that a release nested in the right operand of another one doubles the
  formula.  @{text share_rel} binds the right operand with @{const Formula.Let} to a predicate that
  the left operand does not mention, and only the atom of that predicate is copied.  The definition
  is renumbered as in @{const cand}, so gaps in the free variables do not matter.  An atom is not
  bound.  With 0 outside the interval, nothing is copied.\<close>

definition share_rel :: "'t Formula.formula \<Rightarrow> \<I> \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "share_rel \<phi> I \<psi> = (if mem I 0 \<and> \<not> Formula.is_Pred \<psi> then
       let q = fresh_name (pred_names \<phi>); vs = sort (Formula.fv_list \<psi>) in
       Formula.Let q (map_vars (var_pos vs) \<psi>) (Formula.Release \<phi> I (Formula.Pred q (map Formula.Var vs)))
     else Formula.Release \<phi> I \<psi>)"

text \<open>The rewrite applies it to every release of the formula.\<close>

primrec share_rw :: "'t Formula.formula \<Rightarrow> 't Formula.formula" where
  "share_rw (Formula.Pred e ts) = Formula.Pred e ts"
| "share_rw (Formula.Let p \<phi> \<psi>) = Formula.Let p (share_rw \<phi>) (share_rw \<psi>)"
| "share_rw (Formula.Frz p \<phi> \<psi>) = Formula.Frz p (share_rw \<phi>) (share_rw \<psi>)"
| "share_rw (Formula.LetPast p \<phi> \<psi>) = Formula.LetPast p (share_rw \<phi>) (share_rw \<psi>)"
| "share_rw (Formula.LetRec p \<phi> \<psi>) = Formula.LetRec p (share_rw \<phi>) (share_rw \<psi>)"
| "share_rw (Formula.Eq t1 t2) = Formula.Eq t1 t2"
| "share_rw (Formula.Less t1 t2) = Formula.Less t1 t2"
| "share_rw (Formula.LessEq t1 t2) = Formula.LessEq t1 t2"
| "share_rw (Formula.TP t) = Formula.TP t"
| "share_rw (Formula.TS t) = Formula.TS t"
| "share_rw (Formula.Neg \<phi>) = Formula.Neg (share_rw \<phi>)"
| "share_rw (Formula.Or \<phi> \<psi>) = Formula.Or (share_rw \<phi>) (share_rw \<psi>)"
| "share_rw (Formula.And \<phi> \<psi>) = Formula.And (share_rw \<phi>) (share_rw \<psi>)"
| "share_rw (Formula.Ands l) = Formula.Ands (map share_rw l)"
| "share_rw (Formula.Exists t \<phi>) = Formula.Exists t (share_rw \<phi>)"
| "share_rw (Formula.Agg y \<omega> tys f \<phi>) = Formula.Agg y \<omega> tys f (share_rw \<phi>)"
| "share_rw (Formula.Prev I \<phi>) = Formula.Prev I (share_rw \<phi>)"
| "share_rw (Formula.Next I \<phi>) = Formula.Next I (share_rw \<phi>)"
| "share_rw (Formula.Since \<phi> I \<psi>) = Formula.Since (share_rw \<phi>) I (share_rw \<psi>)"
| "share_rw (Formula.Until \<phi> I \<psi>) = Formula.Until (share_rw \<phi>) I (share_rw \<psi>)"
| "share_rw (Formula.Trigger \<phi> I \<psi>) = Formula.Trigger (share_rw \<phi>) I (share_rw \<psi>)"
| "share_rw (Formula.Release \<phi> I \<psi>) = share_rel (share_rw \<phi>) I (share_rw \<psi>)"
| "share_rw (Formula.MatchF I r) = Formula.MatchF I (Regex.map_regex share_rw r)"
| "share_rw (Formula.MatchP I r) = Formula.MatchP I (Regex.map_regex share_rw r)"

text \<open>The rewrite applies only if its result is monitorable.\<close>

definition share_opt :: "ty Formula.formula \<Rightarrow> ty Formula.formula" where
  "share_opt \<phi> = (let \<phi>' = share_rw \<phi> in if mmonitorable \<phi>' then \<phi>' else \<phi>)"

(*<*)
end
(*>*)
