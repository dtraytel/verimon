(*<*)
theory Monitorable
  imports
    Safety
begin
(*>*)

section \<open>Monitorable formulas\<close>

subsection \<open>Definition and executable check\<close>

definition "mmonitorable \<phi> \<longleftrightarrow> safe_formula \<phi> \<and> Safety.future_bounded \<phi>"

definition is_simple_eq :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> bool" where
  "is_simple_eq t1 t2 = (Formula.is_Const t1 \<and> (Formula.is_Const t2 \<or> Formula.is_Var t2) \<or>
    Formula.is_Var t1 \<and> Formula.is_Const t2)"

text \<open>Both conjuncts are executable; the check of the intervals comes first, as it is the cheaper.\<close>

lemma monitorable_formula_code[code]: "mmonitorable \<phi> \<longleftrightarrow> Safety.future_bounded \<phi> \<and> safe_formula \<phi>"
  by (auto simp: mmonitorable_def)

(*<*)
end
(*>*)
