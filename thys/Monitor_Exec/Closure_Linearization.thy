(*<*)
theory Closure_Linearization
  imports "Monitor_Algorithm.Monitor" "MFODL_Logic.Typing" Freeze_Hoisting Release_Sharing
begin
(*>*)



section \<open>Linear evaluation of a closure by squaring\<close>

text \<open>@{text "p(x,y) = c(x,y) OR (EXISTS z. p(x,z) AND p(z,y))"} defines the transitive closure
  of @{text c} by squaring: each round joins the table with itself.  If @{text c} reads @{text p}
  at earlier time points only, the closure is also the least solution of the linear rule
  @{text "p(x,y) = b(x,y) OR (EXISTS z. p(x,z) AND b(z,y))"} with @{text "b = c"}, which the
  monitor iterates on the tuples each round adds.  The rewrite binds @{text c} to the reserved
  name @{text "__base"} with @{const Formula.Let}.\<close>

definition sq_name :: Formula.name where
  "sq_name = string8_literal STR ''__base''"

definition is_pv :: "Formula.name \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 't Formula.formula \<Rightarrow> bool" where
  "is_pv p a b \<phi> = (case \<phi> of
      Formula.Pred q ts \<Rightarrow> q = p \<and> ts = [Formula.Var a, Formula.Var b] | _ \<Rightarrow> False)"

definition sq_pair :: "Formula.name \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula \<Rightarrow> bool" where
  "sq_pair p \<alpha> \<beta> \<longleftrightarrow> is_pv p 1 0 \<alpha> \<and> is_pv p 0 2 \<beta> \<or> is_pv p 0 2 \<alpha> \<and> is_pv p 1 0 \<beta>"

text \<open>The step of the closure, with the quantifier's type and whether its conjunction is multiway
  (@{const convert_multiway} runs before the rewrite).\<close>

definition sq_step :: "Formula.name \<Rightarrow> 't Formula.formula \<Rightarrow> ('t \<times> bool) option" where
  "sq_step p \<phi> = (case \<phi> of
      Formula.Exists t (Formula.And \<alpha> \<beta>) \<Rightarrow> if sq_pair p \<alpha> \<beta> then Some (t, False) else None
    | Formula.Exists t (Formula.Ands [\<alpha>, \<beta>]) \<Rightarrow> if sq_pair p \<alpha> \<beta> then Some (t, True) else None
    | _ \<Rightarrow> None)"

text \<open>The base formula has the free variables @{text x} and @{text y} and reads @{text p} at
  earlier time points only.\<close>

definition sq_ok :: "Formula.name \<Rightarrow> 't Formula.formula \<Rightarrow> bool" where
  "sq_ok p c \<longleftrightarrow> p \<noteq> sq_name \<and> Formula.nfv c = 2 \<and> safe_letpast (p, 2) c \<le> PastRec"

definition sq_lin :: "Formula.name \<Rightarrow> 't \<times> bool \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "sq_lin p tm c = (let a = Formula.Pred p [Formula.Var 1, Formula.Var 0];
       b = Formula.Pred sq_name [Formula.Var 0, Formula.Var 2] in
     Formula.Let sq_name c (Formula.Or (Formula.Pred sq_name [Formula.Var 0, Formula.Var 1])
       (Formula.Exists (fst tm) (if snd tm then Formula.Ands [a, b] else Formula.And a b))))"

definition sq_body :: "Formula.name \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "sq_body p \<phi> = (case \<phi> of
      Formula.Or \<alpha> \<beta> \<Rightarrow> (case sq_step p \<beta> of
          Some tm \<Rightarrow> if sq_ok p \<alpha> then sq_lin p tm \<alpha> else \<phi>
        | None \<Rightarrow> (case sq_step p \<alpha> of
            Some tm \<Rightarrow> if sq_ok p \<beta> then sq_lin p tm \<beta> else \<phi>
          | None \<Rightarrow> \<phi>))
    | _ \<Rightarrow> \<phi>)"

text \<open>The rewrite reaches the definitions that @{const frz_rw} and @{const share_rw} reach.\<close>

fun sq_rw :: "'t Formula.formula \<Rightarrow> 't Formula.formula" where
  "sq_rw (Formula.LetRec p \<phi> \<psi>) = Formula.LetRec p (sq_body p (sq_rw \<phi>)) (sq_rw \<psi>)"
| "sq_rw (Formula.Let p \<phi> \<psi>) = Formula.Let p (sq_rw \<phi>) (sq_rw \<psi>)"
| "sq_rw (Formula.Neg \<phi>) = Formula.Neg (sq_rw \<phi>)"
| "sq_rw (Formula.And \<phi> \<psi>) = Formula.And (sq_rw \<phi>) (sq_rw \<psi>)"
| "sq_rw (Formula.Or \<phi> \<psi>) = Formula.Or (sq_rw \<phi>) (sq_rw \<psi>)"
| "sq_rw (Formula.Ands l) = Formula.Ands (map sq_rw l)"
| "sq_rw (Formula.Exists t \<phi>) = Formula.Exists t (sq_rw \<phi>)"
| "sq_rw (Formula.Agg y \<omega> tys f \<phi>) = Formula.Agg y \<omega> tys f (sq_rw \<phi>)"
| "sq_rw (Formula.Prev I \<phi>) = Formula.Prev I (sq_rw \<phi>)"
| "sq_rw (Formula.Next I \<phi>) = Formula.Next I (sq_rw \<phi>)"
| "sq_rw (Formula.Since \<phi> I \<psi>) = Formula.Since (sq_rw \<phi>) I (sq_rw \<psi>)"
| "sq_rw (Formula.Until \<phi> I \<psi>) = Formula.Until (sq_rw \<phi>) I (sq_rw \<psi>)"
| "sq_rw \<phi> = \<phi>"

text \<open>The rewrite applies only if its result is monitorable.\<close>

definition sq_opt :: "ty Formula.formula \<Rightarrow> ty Formula.formula" where
  "sq_opt \<phi> = (let \<phi>' = sq_rw \<phi> in if mmonitorable \<phi>' then \<phi>' else \<phi>)"

(*<*)
end
(*>*)
