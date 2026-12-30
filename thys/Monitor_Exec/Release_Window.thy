(*<*)
theory Release_Window
  imports Exec_Since "Monitor_Data_Structures.Sliding_Window_Agg"
begin
(*>*)

section \<open>Release structure\<close>

subsection \<open>Sliding window of summaries\<close>

text \<open>
  Over a stretch of points a tuple is pending, released or dead; summaries of stretches compose
  associatively, so the list becomes a sliding window aggregation with bounded work per step.
\<close>

type_synonym 'b esum = "'b list set \<times> 'b list set"

definition ecomp :: "'b esum \<Rightarrow> 'b esum \<Rightarrow> 'b esum" where
  "ecomp x y = (case x of (a1, r1) \<Rightarrow> case y of (a2, r2) \<Rightarrow>
     (a1 \<inter> a2, if r2 = {} then r1 else r1 \<union> (a1 \<inter> r2)))"

definition esum_of :: "args \<Rightarrow> bool list \<Rightarrow> 'b list set \<Rightarrow> 'b list set \<Rightarrow> 'b esum" where
  "esum_of args msk l r = (if l = {} then (if args_pos args then (r, {}) else ({}, r))
     else (esemi msk (\<not> args_pos args) r l, esemi msk (args_pos args) r l))"

definition eunion :: "'b esum \<Rightarrow> 'b list set" where
  "eunion x = fst x \<union> snd x"

type_synonym 'b eraux = "ts \<times> 'b list set list \<times> (ts, 'b esum, 'b esum) swag"

definition eraux_init :: "'b eraux" where
  "eraux_init = (0, [], sw_empty)"

definition eraux_shift :: "\<I> \<Rightarrow> ts \<Rightarrow> 'b eraux \<Rightarrow> 'b eraux" where
  "eraux_shift I nt aux = (case aux of (cur, outs, s) \<Rightarrow>
     (case sw_popx ecomp id (\<lambda>t. \<not> memR I (nt - t)) s of (ys, s') \<Rightarrow>
       (cur, outs @ map (\<lambda>y. eunion (sw_out ecomp y)) ys, s')))"

definition eraux_update :: "args \<Rightarrow> bool list \<Rightarrow> 'b list set \<Rightarrow> 'b list set \<Rightarrow> ts \<Rightarrow>
    'b eraux \<Rightarrow> 'b eraux" where
  "eraux_update args msk l r nt aux = (case eraux_shift (args_ivl args) nt aux of
     (cur, outs, s) \<Rightarrow> (nt, outs, sw_push ecomp id nt (esum_of args msk l r) s))"

definition eraux_eval :: "\<I> \<Rightarrow> ts \<Rightarrow> 'b eraux \<Rightarrow> 'b list set list \<times> 'b eraux" where
  "eraux_eval I nt aux = (case eraux_shift I nt aux of
     (cur, outs, s) \<Rightarrow> (outs, (cur, [], s)))"

(*<*)
end
(*>*)
