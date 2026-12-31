(*<*)
theory Early_Join
  imports Freeze_Floating
begin
(*>*)

section \<open>Joining early what is known early\<close>

text \<open>A multiway conjunction joins the tables of its conjuncts once all of them are known.  If one of
  them refers to the future, the tables of the others wait in a buffer, although a small one may leave
  little of a large one: in @{text "A(x,y) \<and> (\<phi> S B(x,y)) \<and> \<not> \<diamond>[0,3] C(y)"}, the whole result of the
  Since waits for three time units.  @{text early_opt} makes a conjunction of its own from the conjuncts that
  are known earlier, so that only their join waits.  It does so only where this join is not
  larger than a table with the events of one time point.\<close>

subsection \<open>Which conjuncts\<close>

text \<open>@{text "late E \<phi>"} says that a verdict of @{text \<phi>} may depend on later time points, where
  @{text E} says the same of the predicates that are bound around @{text \<phi>}.\<close>

type_synonym late_env = "(Formula.name \<times> bool) list"

primrec late :: "late_env \<Rightarrow> 't Formula.formula \<Rightarrow> bool" where
  "late E (Formula.Pred e ts) = (map_of E e = Some True)"
| "late E (Formula.Let p \<phi> \<psi>) = late ((p, late E \<phi>) # E) \<psi>"
| "late E (Formula.Frz p \<phi> \<psi>) = late ((p, late E \<phi>) # E) \<psi>"
| "late E (Formula.LetPast p \<phi> \<psi>) = late ((p, late ((p, False) # E) \<phi>) # E) \<psi>"
| "late E (Formula.LetRec p \<phi> \<psi>) = late ((p, late ((p, False) # E) \<phi>) # E) \<psi>"
| "late E (Formula.Eq t1 t2) = False"
| "late E (Formula.Less t1 t2) = False"
| "late E (Formula.LessEq t1 t2) = False"
| "late E (Formula.TP t) = False"
| "late E (Formula.TS t) = False"
| "late E (Formula.Neg \<phi>) = late E \<phi>"
| "late E (Formula.Or \<phi> \<psi>) = (late E \<phi> \<or> late E \<psi>)"
| "late E (Formula.And \<phi> \<psi>) = (late E \<phi> \<or> late E \<psi>)"
| "late E (Formula.Ands l) = list_ex id (map (late E) l)"
| "late E (Formula.Exists t \<phi>) = late E \<phi>"
| "late E (Formula.Agg y \<omega> tys f \<phi>) = late E \<phi>"
| "late E (Formula.Prev I \<phi>) = late E \<phi>"
| "late E (Formula.Next I \<phi>) = True"
| "late E (Formula.Since \<phi> I \<psi>) = (late E \<phi> \<or> late E \<psi>)"
| "late E (Formula.Until \<phi> I \<psi>) = True"
| "late E (Formula.Trigger \<phi> I \<psi>) = (late E \<phi> \<or> late E \<psi>)"
| "late E (Formula.Release \<phi> I \<psi>) = True"
| "late E (Formula.MatchF I r) = True"
| "late E (Formula.MatchP I r) = list_ex id (regex_list (\<lambda>b. [b]) (Regex.map_regex (late E) r))"

text \<open>The table of a @{text momentary} conjunct is not larger than the events of a time point.  Such
  are the predicates of the log, but not those bound in the formula, which may name a window.\<close>

fun momentary :: "late_env \<Rightarrow> 't Formula.formula \<Rightarrow> bool" where
  "momentary E (Formula.Pred e ts) = (map_of E e = None)"
| "momentary E (Formula.Or \<phi> \<psi>) = (momentary E \<phi> \<and> momentary E \<psi>)"
| "momentary E (Formula.And \<phi> \<psi>) = momentary E \<phi>"
| "momentary E (Formula.Exists t \<phi>) = momentary E \<phi>"
| "momentary E (Formula.Agg y \<omega> tys f \<phi>) = momentary E \<phi>"
| "momentary E (Formula.Prev I \<phi>) = momentary E \<phi>"
| "momentary E _ = False"

subsection \<open>Rewrite\<close>

text \<open>Every momentary conjunct in turn takes the conjuncts whose variables it has.  If another one has
  taken it before, that one has taken those as well.\<close>

definition nest :: "('t Formula.formula \<Rightarrow> bool) \<Rightarrow> 't Formula.formula list \<Rightarrow> 't Formula.formula list" where
  "nest P l = (case partition P l of (now, rest) \<Rightarrow>
     if length now \<le> 1 then l else Formula.Ands now # rest)"

definition nest_all :: "late_env \<Rightarrow> 't Formula.formula list \<Rightarrow> 't Formula.formula list" where
  "nest_all E l = (if list_ex (late E) l
     then fold (\<lambda>g. nest (\<lambda>\<phi>. \<not> late E \<phi> \<and> Formula.fv \<phi> \<subseteq> Formula.fv g))
       (filter (\<lambda>g. momentary E g \<and> \<not> late E g) l) l
     else l)"

primrec early_rw :: "late_env \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "early_rw E (Formula.Pred e ts) = Formula.Pred e ts"
| "early_rw E (Formula.Let p \<phi> \<psi>) = Formula.Let p (early_rw E \<phi>) (early_rw ((p, late E \<phi>) # E) \<psi>)"
| "early_rw E (Formula.Frz p \<phi> \<psi>) = Formula.Frz p (early_rw E \<phi>) (early_rw ((p, late E \<phi>) # E) \<psi>)"
| "early_rw E (Formula.LetPast p \<phi> \<psi>) = Formula.LetPast p (early_rw ((p, False) # E) \<phi>)
     (early_rw ((p, late ((p, False) # E) \<phi>) # E) \<psi>)"
| "early_rw E (Formula.LetRec p \<phi> \<psi>) = Formula.LetRec p (early_rw ((p, False) # E) \<phi>)
     (early_rw ((p, late ((p, False) # E) \<phi>) # E) \<psi>)"
| "early_rw E (Formula.Eq t1 t2) = Formula.Eq t1 t2"
| "early_rw E (Formula.Less t1 t2) = Formula.Less t1 t2"
| "early_rw E (Formula.LessEq t1 t2) = Formula.LessEq t1 t2"
| "early_rw E (Formula.TP t) = Formula.TP t"
| "early_rw E (Formula.TS t) = Formula.TS t"
| "early_rw E (Formula.Neg \<phi>) = Formula.Neg (early_rw E \<phi>)"
| "early_rw E (Formula.Or \<phi> \<psi>) = Formula.Or (early_rw E \<phi>) (early_rw E \<psi>)"
| "early_rw E (Formula.And \<phi> \<psi>) = Formula.And (early_rw E \<phi>) (early_rw E \<psi>)"
| "early_rw E (Formula.Ands l) = Formula.Ands (nest_all E (map (early_rw E) l))"
| "early_rw E (Formula.Exists t \<phi>) = Formula.Exists t (early_rw E \<phi>)"
| "early_rw E (Formula.Agg y \<omega> tys f \<phi>) = Formula.Agg y \<omega> tys f (early_rw E \<phi>)"
| "early_rw E (Formula.Prev I \<phi>) = Formula.Prev I (early_rw E \<phi>)"
| "early_rw E (Formula.Next I \<phi>) = Formula.Next I (early_rw E \<phi>)"
| "early_rw E (Formula.Since \<phi> I \<psi>) = Formula.Since (early_rw E \<phi>) I (early_rw E \<psi>)"
| "early_rw E (Formula.Until \<phi> I \<psi>) = Formula.Until (early_rw E \<phi>) I (early_rw E \<psi>)"
| "early_rw E (Formula.Trigger \<phi> I \<psi>) = Formula.Trigger (early_rw E \<phi>) I (early_rw E \<psi>)"
| "early_rw E (Formula.Release \<phi> I \<psi>) = Formula.Release (early_rw E \<phi>) I (early_rw E \<psi>)"
| "early_rw E (Formula.MatchF I r) = Formula.MatchF I (Regex.map_regex (early_rw E) r)"
| "early_rw E (Formula.MatchP I r) = Formula.MatchP I (Regex.map_regex (early_rw E) r)"

text \<open>The rewrite applies only if its result is monitorable.\<close>

definition early_opt :: "ty Formula.formula \<Rightarrow> ty Formula.formula" where
  "early_opt \<phi> = (let \<phi>' = early_rw [] \<phi> in if mmonitorable \<phi>' then \<phi>' else \<phi>)"

(*<*)
end
(*>*)
