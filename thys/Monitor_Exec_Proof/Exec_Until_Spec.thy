(*<*)
theory Exec_Until_Spec
  imports "Monitor_Exec.Exec_Until" Exec_Since_Spec
begin
(*>*)

section \<open>Specification of the general Until structure\<close>

subsection \<open>Insertion over ascending columns\<close>

definition euntil_elem_step_dq :: "('a tuple, nat) mapping \<Rightarrow> bool list \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow>
    (nat \<Rightarrow> bool) \<Rightarrow> ts + tp \<Rightarrow> 'a tuple \<Rightarrow> 'a until_acc_dq \<Rightarrow> 'a until_acc_dq" where
  "euntil_elem_step_dq a1_map msk pos tp len inz P d as acc =
    (let acc' = (if inz then until_step_dq P d (tp - len) (tp, as) acc else acc) in
     case Mapping.lookup a1_map (eproj msk as) of
        None \<Rightarrow> (if \<not>pos then until_step_dq P d (tp - len) (tp - len, as) acc' else acc')
      | Some tp' \<Rightarrow> until_step_dq P d (tp - len) (if pos then (max (tp - len) tp', as)
          else (max (tp - len) (tp' + 1), as)) acc')"

definition eadd_new_dq :: "args \<Rightarrow> bool list \<Rightarrow> event_data table \<Rightarrow> event_data table \<Rightarrow> ts \<Rightarrow>
    event_data mmuaux_dq \<Rightarrow> event_data mmuaux_dq" where
  "eadd_new_dq args msk rel1 rel2 nt aux =
    (let (tp, tss, tables, len, result, a1_map, a2_dq, tstp_dq, dn) = shift_dq args nt aux;
     I = args_ivl args; pos = args_pos args; inz = memL I 0;
     new_tstp = (if inz then Inr tp else Inl nt);
     tstp_dq = dq_push nt tstp_dq;
     P = (\<lambda>t. memL I (nt - dq_nth tstp_dq (t - (tp - len))));
     (tbl, a2_dq', result') = fold (euntil_elem_step_dq a1_map msk pos tp len inz P new_tstp)
       (csl rel2) ({}, a2_dq, result);
     tables = append_queue (tbl, new_tstp) tables;
     a2_dq = dq_push Mapping.empty a2_dq';
     a1_map = (if pos then Mapping.filter (\<lambda>as _. as \<in> rel1)
       (upd_set a1_map (\<lambda>_. tp) (rel1 - Mapping.keys a1_map)) else upd_set a1_map (\<lambda>_. tp) rel1);
     tss = append_queue nt tss in
     (tp + 1, tss, tables, len + 1, result', a1_map, a2_dq, tstp_dq, dn))"

subsection \<open>Validity over ascending columns\<close>

definition evalid_muaux :: "args \<Rightarrow> bool list \<Rightarrow> ts \<Rightarrow> event_data mmuaux_dq \<Rightarrow> event_data muaux \<Rightarrow>
    bool" where
  "evalid_muaux args msk cur daux auxlist \<longleftrightarrow> valid_muaux_dq args cur (MU_dq daux) auxlist"

definition euaux' :: "cols \<Rightarrow> cols \<Rightarrow> cols \<Rightarrow> cols \<Rightarrow> args \<Rightarrow> ts \<Rightarrow> event_data mmuaux_dq \<Rightarrow>
    event_data muaux \<Rightarrow> bool" where
  "euaux' kL cL kR cR args cur daux auxlist \<longleftrightarrow>
     (\<forall>(t, a1, a2) \<in> set auxlist. table kL a1 \<and> table kR a2) \<and>
     evalid_muaux (eargs cR cL args) (emsk cR cL) cur daux (eauxlist3 kL cL kR cR auxlist)"

subsubsection \<open>Shape of a state\<close>

fun ushape :: "'b gmuaux \<Rightarrow> bool" where
  "ushape (tp, tss, tables, len, result, a1_map, a2_dq, tstp_dq, dn) \<longleftrightarrow>
     dq_inv a2_dq \<and> dq_len a2_dq = len + 1 \<and> dq_inv tstp_dq \<and> dq_len tstp_dq = len \<and>
     length (linearize tss) = len"

fun ulen :: "'b gmuaux \<Rightarrow> nat" where
  "ulen (tp, tss, tables, len, result, a1_map, a2_dq, tstp_dq, dn) = len"

fun utp :: "'b gmuaux \<Rightarrow> nat" where
  "utp (tp, tss, tables, len, result, a1_map, a2_dq, tstp_dq, dn) = tp"

fun ua1 :: "'b gmuaux \<Rightarrow> ('b list, nat) mapping" where
  "ua1 (tp, tss, tables, len, result, a1_map, a2_dq, tstp_dq, dn) = a1_map"

subsubsection \<open>Result off the front entry\<close>

fun fix_res :: "'b gmuaux \<Rightarrow> 'b gmuaux" where
  "fix_res (tp, tss, tables, len, result, a1_map, a2_dq, tstp_dq, dn) =
     (tp, tss, tables, len, Mapping.keys (dq_hd_s a2_dq Mapping.empty), a1_map,
      a2_dq, tstp_dq, dn)"

lemma ushape_fix_res[simp]: "ushape (fix_res d) = ushape d"
  and ulen_fix_res[simp]: "ulen (fix_res d) = ulen d"
  and utp_fix_res[simp]: "utp (fix_res d) = utp d"
  and ua1_fix_res[simp]: "ua1 (fix_res d) = ua1 d"
  and glength_fix_res[simp]: "glength_dq args (fix_res d) = glength_dq args d"
  by (induct d rule: fix_res.induct, simp)+

lemma fix_res_ginit_dq[simp]: "fix_res (ginit_dq args) = ginit_dq args"
  by (simp add: ginit_dq_def dq_hd_s_def dq_push_def dq_empty_def)

text \<open>The kernel's insertion adds a tuple to the result exactly when it enters the front entry, so
  the result stays the front entry's key set.\<close>

definition lift_acc :: "'b guntil_acc \<Rightarrow> 'b list set \<times> ('b list, ts + tp) mapping dq \<times> 'b list set"
  where "lift_acc acc = (fst acc, snd acc, Mapping.keys (dq_hd_s (snd acc) Mapping.empty))"

definition qacc :: "nat \<Rightarrow> 'b guntil_acc \<Rightarrow> bool" where
  "qacc n acc \<longleftrightarrow> dq_inv (snd acc) \<and> dq_len (snd acc) = n \<and> 0 < n"

(*<*)
end
(*>*)
