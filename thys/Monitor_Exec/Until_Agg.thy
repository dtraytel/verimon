(*<*)
theory Until_Agg
  imports Since_Agg
begin
(*>*)

section \<open>Until window with fused aggregation\<close>

subsection \<open>Executable fused window\<close>

type_synonym uw_entry = "ts \<times> event_data table \<times> bool"

type_synonym uuwauxm = "ts queue \<times> uw_entry queue \<times> uw_entry queue \<times> nat \<times> bool \<times>
  ucnt \<times> event_data list set list"

type_synonym uuwagg = "uuwauxm \<times> ugagg option"

definition uuwm_init :: "args \<Rightarrow> uuwauxm" where
  "uuwm_init args = (empty_queue, empty_queue, empty_queue, 0, True, Mapping.empty, [])"

function uua_extend :: "args \<Rightarrow> eaggp \<Rightarrow> nat \<Rightarrow> ts \<Rightarrow> uw_entry queue \<Rightarrow> uw_entry queue \<Rightarrow> bool \<Rightarrow>
    ucnt \<Rightarrow> ugagg option \<Rightarrow>
    uw_entry queue \<times> uw_entry queue \<times> bool \<times> ucnt \<times> ugagg option" where
  "uua_extend args p w ts0 win rest bend cc ax =
     (if \<not> bend then (win, rest, bend, cc, ax)
      else (case safe_hd rest of
              (None, rest') \<Rightarrow> (win, rest', bend, cc, ax)
            | (Some e, rest') \<Rightarrow>
                (if memR (args_ivl args) (fst e - ts0)
                 then uua_extend args p w ts0 (append_queue e win) (tl_queue rest')
                        (snd (snd e)) (ucnt_add (fst (snd e)) cc)
                        (uag_ins p w (fst (snd e)) cc ax)
                 else (win, rest', bend, cc, ax))))"
  by pat_completeness auto
termination
  using length_tl_queue_safe_hd[OF sym]
  by (relation "measure (\<lambda>(args, p, w, ts0, win, rest, bend, cc, ax). length (linearize rest))")
     (fastforce split: prod.splits)+

declare uua_extend.simps[simp del]

definition uua_init :: "args \<Rightarrow> eaggp \<Rightarrow> uuwagg" where
  "uua_init args p = (uuwm_init args, ag_init p (args_n args))"

definition uua_step :: "args \<Rightarrow> eaggp \<Rightarrow> nat \<Rightarrow> ts \<Rightarrow> uuwagg \<Rightarrow> uuwagg" where
  "uua_step args p w ts0 a = (case a of ((nts, win, rest, len, bend, cc, dn), ax) \<Rightarrow>
     (case uua_extend args p w ts0 win rest bend cc ax of (win, rest, bend, cc, ax) \<Rightarrow>
        (case safe_hd win of
           (None, win') \<Rightarrow> ((tl_queue nts, win', rest, len - 1, bend, cc,
                             uag_res None p w cc ax # dn), ax)
         | (Some e, win') \<Rightarrow>
           (let win'' = tl_queue win';
                r = uag_res None p w cc ax;
                cc' = ucnt_del (fst (snd e)) cc;
                ax' = uag_del p w (fst (snd e)) cc ax;
                bend' = (if Queue.is_empty win'' then True else bend)
            in ((tl_queue nts, win'', rest, len - 1, bend', cc', r # dn), ax')))))"

function uua_shift :: "args \<Rightarrow> eaggp \<Rightarrow> nat \<Rightarrow> ts \<Rightarrow> uuwagg \<Rightarrow> uuwagg" where
  "uua_shift args p w nt a = (case a of ((nts, win, rest, len, bend, cc, dn), ax) \<Rightarrow>
     (case safe_hd nts of
        (None, nts') \<Rightarrow> ((nts', win, rest, len, bend, cc, dn), ax)
      | (Some ts0, nts') \<Rightarrow>
        (if memR (args_ivl args) (nt - ts0) \<or> len = 0
         then ((nts', win, rest, len, bend, cc, dn), ax)
         else uua_shift args p w nt
                (uua_step args p w ts0 ((nts', win, rest, len, bend, cc, dn), ax)))))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(args, p, w, nt, ((nts, win, rest, len, bend, cc, dn), ax)). len)")
     (auto simp: uua_step_def Let_def split: prod.splits option.splits)

declare uua_shift.simps[simp del]

definition uua_add_new :: "args \<Rightarrow> eaggp \<Rightarrow> nat \<Rightarrow> event_data list set \<Rightarrow> event_data list set \<Rightarrow> ts \<Rightarrow>
    uuwagg \<Rightarrow> uuwagg" where
  "uua_add_new args p w rel1 rel2 nt a =
     (case uua_shift args p w nt a of ((nts, win, rest, len, bend, cc, dn), ax) \<Rightarrow>
       (let b = (if args_pos args then \<not> Set.is_empty rel1 else Set.is_empty rel1)
        in ((append_queue nt nts, win, append_queue (nt, rel2, b) rest, len + 1, bend, cc, dn), ax)))"

definition uua_eval :: "args \<Rightarrow> eaggp \<Rightarrow> nat \<Rightarrow> ts \<Rightarrow> uuwagg \<Rightarrow>
    event_data list set list \<times> uuwagg" where
  "uua_eval args p w nt a =
     (case uua_shift args p w nt a of ((nts, win, rest, len, bend, cc, dn), ax) \<Rightarrow>
       (rev dn, ((nts, win, rest, len, bend, cc, []), ax)))"

(*<*)
end
(*>*)
