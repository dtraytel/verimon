(*<*)
theory Trigger_Window
  imports Exec_Until "Monitor_Data_Structures.Sliding_Window_Agg" Release_Window
begin
(*>*)

section \<open>Trigger structure\<close>

subsection \<open>Interval side condition\<close>

text \<open>
  Without zero in the interval, points not yet in it contribute their left tables to the read,
  which is a table only if the left operand has the node's columns.
\<close>

definition tok :: "cols \<Rightarrow> cols \<Rightarrow> args \<Rightarrow> bool" where
  "tok cR cL args \<longleftrightarrow> mem (args_ivl args) 0 \<or> (cL = cR \<and> args_pos args)"

subsection \<open>Sliding window of summaries\<close>

text \<open>
  The release's summaries, composed backwards in time; points not yet in the interval wait in a
  second window over union.
\<close>

definition tcomp :: "'b esum \<Rightarrow> 'b esum \<Rightarrow> 'b esum" where
  "tcomp x y = ecomp y x"

type_synonym 'b twaux = "bool list \<times> (ts, 'b list set \<times> 'b list set, 'b list set) swag \<times>
  (ts, 'b esum, 'b esum) swag"

definition tw_init :: "args \<Rightarrow> bool list \<Rightarrow> 'b twaux" where
  "tw_init args msk = (msk, sw_empty, sw_empty)"

definition tw_push :: "args \<Rightarrow> bool list \<Rightarrow> ts \<Rightarrow> (ts \<times> 'b list set \<times> 'b list set) list \<Rightarrow>
    (ts, 'b esum, 'b esum) swag \<Rightarrow> (ts, 'b esum, 'b esum) swag" where
  "tw_push args msk nt mv W = fold (\<lambda>(t, l, r) W. if memR (args_ivl args) (nt - t)
     then sw_push tcomp id t (esum_of args msk l r) W else W) mv W"

definition tw_update :: "args \<Rightarrow> ts \<Rightarrow> 'b list set \<Rightarrow> 'b list set \<Rightarrow> 'b twaux \<Rightarrow> 'b twaux" where
  "tw_update args nt l r ax = (case ax of (msk, P, W) \<Rightarrow>
     let W1 = snd (sw_pop tcomp id (\<lambda>t. \<not> memR (args_ivl args) (nt - t)) W) in
     if mem (args_ivl args) 0 then (msk, P, sw_push tcomp id nt (esum_of args msk l r) W1)
     else (case sw_pop (\<union>) fst (\<lambda>t. memL (args_ivl args) (nt - t)) (sw_push (\<union>) fst nt (l, r) P) of
       (mv, P') \<Rightarrow> (msk, P', tw_push args msk nt mv W1)))"

definition tw_result :: "'b twaux \<Rightarrow> 'b list set" where
  "tw_result ax = (case ax of (msk, P, W) \<Rightarrow>
     (case sw_query tcomp W of None \<Rightarrow> {} | Some s \<Rightarrow> eunion s) \<union>
     (case sw_query (\<union>) P of None \<Rightarrow> {} | Some u \<Rightarrow> u))"

definition tw_empty :: "'b twaux \<Rightarrow> bool" where
  "tw_empty ax = sw_null (snd (snd ax))"

(*<*)
end
(*>*)
