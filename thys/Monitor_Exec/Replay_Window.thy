(*<*)
theory Replay_Window
  imports Exec_Since
begin
(*>*)

section \<open>Since structure for replays\<close>

text \<open>A freeze replays its body over a window for every frozen table and looks at one result of the
  replay.  For the Since at the top of the body, all structures that make the next result cheap are
  then wasted.  This structure only keeps the tables of the window, in the order in which they
  came: @{term "Inl X"} is a table of the left operand and @{term "Inr (t, Y)"} one of the right
  operand at time @{text t}.  A result is computed when it is read, in one pass from the newest table to
  the oldest one.  The pass filters each right table once, by all left tables after it: these are
  collected in their intersection, or in their union if the left operand is negated.\<close>

type_synonym 'b rpwin = "ts \<times> ('b list set + ts \<times> 'b list set) queue"

definition rp_init :: "'b rpwin" where
  "rp_init = (0, empty_queue)"

text \<open>Left tables without an older right table have no effect.\<close>

definition rp_old :: "args \<Rightarrow> ts \<Rightarrow> 'b list set + ts \<times> 'b list set \<Rightarrow> bool" where
  "rp_old args nt e = (case e of Inl X \<Rightarrow> True | Inr (t, Y) \<Rightarrow> \<not> memR (args_ivl args) (nt - t))"

definition rp_add_new_ts :: "args \<Rightarrow> ts \<Rightarrow> 'b rpwin \<Rightarrow> 'b rpwin" where
  "rp_add_new_ts args nt d = (case d of (t, q) \<Rightarrow> (nt, dropWhile_queue (rp_old args nt) q))"

definition rp_join :: "'b list set \<Rightarrow> 'b rpwin \<Rightarrow> 'b rpwin" where
  "rp_join X d = (case d of (t, q) \<Rightarrow> (t, append_queue (Inl X) q))"

definition rp_add_new_table :: "'b list set \<Rightarrow> 'b rpwin \<Rightarrow> 'b rpwin" where
  "rp_add_new_table Y d = (case d of (t, q) \<Rightarrow> (t, append_queue (Inr (t, Y)) q))"

definition rp_semi :: "bool list \<Rightarrow> bool \<Rightarrow> 'b list set option \<Rightarrow> 'b list set \<Rightarrow> 'b list set" where
  "rp_semi msk pos K Y = (case K of None \<Rightarrow> Y
     | Some X \<Rightarrow> if True \<in> set msk then esemi msk pos Y X else if ([] \<in> X) = pos then Y else {})"

definition rp_acc :: "bool \<Rightarrow> 'b list set option \<Rightarrow> 'b list set \<Rightarrow> 'b list set option" where
  "rp_acc pos K X = Some (case K of None \<Rightarrow> X | Some Z \<Rightarrow> if pos then Z \<inter> X else Z \<union> X)"

fun rp_read :: "\<I> \<Rightarrow> bool list \<Rightarrow> bool \<Rightarrow> ts \<Rightarrow> 'b list set option \<Rightarrow> 'b list set \<Rightarrow>
    ('b list set + ts \<times> 'b list set) list \<Rightarrow> 'b list set" where
  "rp_read I msk pos t K A [] = A"
| "rp_read I msk pos t K A (Inl X # es) = rp_read I msk pos t (rp_acc pos K X) A es"
| "rp_read I msk pos t K A (Inr (u, Y) # es) =
     rp_read I msk pos t K (if memL I (t - u) then A \<union> rp_semi msk pos K Y else A) es"

definition rp_result :: "args \<Rightarrow> 'b rpwin \<Rightarrow> 'b list set" where
  "rp_result args d = (case d of (t, q) \<Rightarrow>
     rp_read (args_ivl args) (emsk (args_R args) (args_L args)) (args_pos args) t None {} (rev (linearize q)))"

(*<*)
end
(*>*)
