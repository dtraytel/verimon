(*<*)
theory And_Release_Window
  imports Trigger_Window
begin
(*>*)

section \<open>Release structure in a conjunction\<close>

text \<open>
  A release without 0 in its interval is evaluated as the right operand of a conjunction.  Its
  pending time points form a contiguous suffix of the processed ones.  Relative to the oldest of
  them, the later points fall into those before its interval, whose left tables release every
  tuple of the interval, and those in it, whose summaries compose as for a release with 0 in its
  interval.  The first are kept in a sliding window over union, the second in a sliding window
  of summaries; points move from the second to the first when the oldest point leaves, and the
  oldest point is always in the first.
\<close>

subsection \<open>Two windows over the pending points\<close>

text \<open>The state holds the mask, the number of pending points, the verdicts not yet read, the
  window before the interval and the window in it.  A verdict @{term None} means an empty
  interval.\<close>

type_synonym 'b rwaux = "bool list \<times> nat \<times> 'b list set option list \<times>
  (ts, 'b list set, 'b list set) swag \<times> (ts, 'b list set \<times> 'b esum, 'b esum) swag"

text \<open>The oldest timestamp of a window, flipping its back when the front is empty.\<close>

definition sw_peek :: "('a \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> ('e \<Rightarrow> 'a) \<Rightarrow> ('t, 'e, 'a) swag \<Rightarrow>
    't option \<times> ('t, 'e, 'a) swag" where
  "sw_peek f g s = (case s of (fr, bk, B) \<Rightarrow> (case fr of (t, _) # _ \<Rightarrow> (Some t, s)
     | [] \<Rightarrow> (case bk of [] \<Rightarrow> (None, s)
       | _ \<Rightarrow> (let fl = sw_flip f g bk [] in (Some (fst (hd fl)), (fl, [], None))))))"

definition rw_init :: "bool list \<Rightarrow> 'b rwaux" where
  "rw_init msk = (msk, 0, [], sw_empty, sw_empty)"

definition rw_front :: "'b rwaux \<Rightarrow> ts option \<times> 'b rwaux" where
  "rw_front ax = (case ax of (msk, c, outs, U, S) \<Rightarrow> (case sw_peek (\<union>) id U of
      (Some t, U') \<Rightarrow> (Some t, (msk, c, outs, U', S))
    | (None, U') \<Rightarrow> (case sw_peek ecomp snd S of (to, S') \<Rightarrow> (to, (msk, c, outs, U', S')))))"

text \<open>When the oldest pending point becomes @{term t}, the points of the interval window before
  @{term t}'s interval move to the other window.\<close>

definition rw_move :: "args \<Rightarrow> ts \<Rightarrow> 'b rwaux \<Rightarrow> 'b rwaux" where
  "rw_move args t ax = (case ax of (msk, c, outs, U, S) \<Rightarrow>
     (case sw_pop ecomp snd (\<lambda>u. \<not> memL (args_ivl args) (u - t)) S of (ms, S') \<Rightarrow>
       (msk, c, outs, fold (\<lambda>(u, l, _). sw_push (\<union>) id u l) ms U, S')))"

text \<open>The points with the oldest timestamp leave with their verdicts: the tuples of the left
  tables from each of them to the end of the first window, and those alive in the interval.\<close>

definition rw_pop :: "ts \<Rightarrow> 'b rwaux \<Rightarrow> 'b rwaux" where
  "rw_pop t ax = (case ax of (msk, c, outs, U, S) \<Rightarrow>
     (case sw_popx (\<union>) id (\<lambda>u. u \<le> t) U of (ys, U') \<Rightarrow>
       let v = map_option eunion (sw_query ecomp S) in
       (msk, c - length ys, outs @ map (\<lambda>y. map_option (\<lambda>e. e \<union> sw_out (\<union>) y) v) ys, U', S)))"

text \<open>The points whose interval ends before @{term nt} leave, oldest first; each round removes at
  least one point, so the number of pending points bounds the rounds.\<close>

fun rw_shift :: "args \<Rightarrow> ts \<Rightarrow> nat \<Rightarrow> 'b rwaux \<Rightarrow> 'b rwaux" where
  "rw_shift args nt 0 ax = ax"
| "rw_shift args nt (Suc n) ax = (case rw_front ax of
     (None, ax1) \<Rightarrow> ax1
   | (Some t, ax1) \<Rightarrow> if memR (args_ivl args) (nt - t) then ax1 else
       (case rw_front (rw_pop t ax1) of
         (None, ax2) \<Rightarrow> ax2
       | (Some t', ax2) \<Rightarrow> rw_shift args nt n (rw_move args t' ax2)))"

definition rw_update :: "args \<Rightarrow> ts \<Rightarrow> 'b list set \<Rightarrow> 'b list set \<Rightarrow> 'b rwaux \<Rightarrow> 'b rwaux" where
  "rw_update args nt l r ax = (case rw_front (rw_shift args nt (fst (snd ax)) ax) of
     (to, (msk, c, outs, U, S)) \<Rightarrow>
       if (case to of None \<Rightarrow> False | Some t \<Rightarrow> memL (args_ivl args) (nt - t))
       then (msk, Suc c, outs, U, sw_push ecomp snd nt (l, esum_of args msk l r) S)
       else (msk, Suc c, outs, sw_push (\<union>) id nt l U, S))"

definition rw_eval :: "args \<Rightarrow> ts \<Rightarrow> 'b rwaux \<Rightarrow> 'b list set option list \<times> 'b rwaux" where
  "rw_eval args nt ax = (case rw_shift args nt (fst (snd ax)) ax of
     (msk, c, outs, U, S) \<Rightarrow> (outs, (msk, c, [], U, S)))"

subsection \<open>Refinement relation\<close>

text \<open>The verdict of the first point of a list of pending points, and the relation of the state
  to the list of pending points (\<open>rwin\<close>) and to the kernel's list of entries.\<close>

definition rres :: "args \<Rightarrow> bool list \<Rightarrow> (ts \<times> 'b list set \<times> 'b list set) list \<Rightarrow>
    'b list set option" where
  "rres args msk L = (case L of [] \<Rightarrow> None | (t, _) # _ \<Rightarrow>
     let W = filter (\<lambda>x. mem (args_ivl args) (fst x - t)) L in
     if W = [] then None
     else Some ((\<Union>x \<in> set (filter (\<lambda>x. \<not> memL (args_ivl args) (fst x - t)) L). fst (snd x)) \<union>
       eunion (the (efold (map (\<lambda>x. esum_of args msk (fst (snd x)) (snd (snd x))) W)))))"

definition rent :: "args \<Rightarrow> bool list \<Rightarrow> ts \<times> 'b list set \<times> 'b list set \<Rightarrow>
    ts \<times> 'b list set \<times> 'b esum" where
  "rent args msk x = (fst x, fst (snd x), esum_of args msk (fst (snd x)) (snd (snd x)))"

definition rwin :: "args \<Rightarrow> bool list \<Rightarrow> ts \<Rightarrow> 'b rwaux \<Rightarrow> (ts \<times> 'b list set \<times> 'b list set) list \<Rightarrow>
    bool" where
  "rwin args msk t ax P \<longleftrightarrow> (case ax of (msk', c, outs, U, S) \<Rightarrow> msk' = msk \<and> c = length P \<and>
     sw_rel (\<union>) id U
       (map (\<lambda>x. (fst x, fst (snd x))) (filter (\<lambda>x. \<not> memL (args_ivl args) (fst x - t)) P)) \<and>
     sw_rel ecomp snd S (map (rent args msk) (filter (\<lambda>x. memL (args_ivl args) (fst x - t)) P)))"

definition rrel :: "args \<Rightarrow> bool list \<Rightarrow> ts \<Rightarrow> 'b rwaux \<Rightarrow> (ts \<times> 'b list set \<times> 'b list set) list \<Rightarrow>
    bool" where
  "rrel args msk cur ax L \<longleftrightarrow> (let n = length (fst (snd (snd ax))) in
     n \<le> length L \<and> fst (snd (snd ax)) = map (\<lambda>k. rres args msk (drop k L)) [0..<n] \<and>
     List.sorted (map fst L) \<and> (\<forall>x \<in> set L. fst x \<le> cur) \<and>
     (\<forall>x \<in> set (take n L). \<not> memR (args_ivl args) (cur - fst x)) \<and>
     (\<forall>x \<in> set (drop n L). memR (args_ivl args) (cur - fst x)) \<and>
     rwin args msk (fst (hd (drop n L))) ax (drop n L))"

(*<*)
end
(*>*)
