(*<*)
theory Exec_Monitor
  imports Indexed_Eval
begin
(*>*)



section \<open>Executable state machine\<close>

record emstate =
  emstate_i :: nat
  emstate_j :: nat
  emstate_m :: ieformula
  emstate_n :: nat
  emstate_cs :: cols
  emstate_t :: "ts mbuf_t"

text \<open>The pending timestamps are an @{typ "'a mbuf_t"}, a copy of @{typ "'a list"} implemented
  by a queue, in which appending and removing the head take amortised constant time.\<close>

text \<open>Where the timestamps run out, the index still advances by the number of verdicts, as in
  the kernel.\<close>

fun eannotate :: "nat \<Rightarrow> ts mbuf_t \<Rightarrow> 'a list \<Rightarrow> (nat \<times> ts \<times> 'a) list \<Rightarrow>
    nat \<times> ts mbuf_t \<times> (nat \<times> ts \<times> 'a) list" where
  "eannotate i tq [] acc = (i, tq, rev acc)"
| "eannotate i tq (v # vs) acc = (case mbuf_t_cases tq of
      (None, tq') \<Rightarrow> (i + 1 + length vs, tq', rev acc)
    | (Some t, tq') \<Rightarrow> eannotate (i + 1) tq' vs ((i, t, v) # acc))"

definition emstep :: "database \<times> ts \<Rightarrow> emstate \<Rightarrow>
    (nat \<times> ts \<times> event_data table) list \<times> emstate" where
  "emstep tdb st =
    (case ieval [] (emstate_j st + 1) [snd tdb] (demb (fst tdb)) (emstate_m st) of
      (xs, m) \<Rightarrow>
      (case eannotate (emstate_i st) (emstate_t st @@ [snd tdb]) (map iset xs) [] of
        (i', tq, vs) \<Rightarrow> (vs,
        \<lparr> emstate_i = i',
          emstate_j = emstate_j st + 1,
          emstate_m = m,
          emstate_n = emstate_n st,
          emstate_cs = emstate_cs st,
          emstate_t = tq \<rparr>)))"

text \<open>Several time points at once, with a database that has a table per time point.\<close>

definition emstepn :: "database \<times> ts list \<Rightarrow> emstate \<Rightarrow>
    (nat \<times> ts \<times> event_data table) list \<times> emstate" where
  "emstepn dbts st =
    (case ieval [] (emstate_j st + length (snd dbts)) (snd dbts) (demb (fst dbts)) (emstate_m st) of
      (xs, m) \<Rightarrow>
      (case eannotate (emstate_i st) (emstate_t st @@ snd dbts) (map iset xs) [] of
        (i', tq, vs) \<Rightarrow> (vs,
        \<lparr> emstate_i = i',
          emstate_j = emstate_j st + length (snd dbts),
          emstate_m = m,
          emstate_n = emstate_n st,
          emstate_cs = emstate_cs st,
          emstate_t = tq \<rparr>)))"

lemma emstep_emstepn: "emstep tdb st = emstepn (fst tdb, [snd tdb]) st"
  by (simp add: emstep_def emstepn_def)

primrec emsteps0_stateless where
  "emsteps0_stateless [] st = []"
| "emsteps0_stateless (tdb # \<pi>) st =
    (let (V', st') = emstep (apfst mk_db tdb) st in V' @ emsteps0_stateless \<pi> st')"

lift_definition emsteps_stateless :: "Formula.prefix \<Rightarrow> emstate \<Rightarrow>
    (nat \<times> ts \<times> event_data table) list" is emsteps0_stateless .

definition emonitor :: "emstate \<Rightarrow> Formula.prefix \<Rightarrow> (nat \<times> ts \<times> event_data table) list" where
  "emonitor st \<pi> = emsteps_stateless \<pi> st"

definition eindex :: "ipolicy \<Rightarrow> emstate \<Rightarrow> emstate" where
  "eindex ix st = st\<lparr>emstate_m := eemb ix [] (eabs (emstate_m st))\<rparr>"

definition emsim_state :: "nat \<Rightarrow> cols \<Rightarrow> cols \<Rightarrow> ts \<Rightarrow> (mmasaux, muaux_dq, event_data mmtaux) mstate \<Rightarrow>
    emstate \<Rightarrow> bool" where
  "emsim_state n ks cs tw st dst \<longleftrightarrow>
     emstate_i dst = mstate_i st \<and> emstate_j dst = mstate_j st \<and>
     Rep_mbuf_t (emstate_t dst) = mstate_t st \<and> mstate_n st = n \<and> emstate_n dst = n \<and>
     emstate_cs dst = cs \<and> esim n ks cs tw (eabs (emstate_m dst)) (mstate_m st)"

context verimon_spec
begin

end

(*<*)
end
(*>*)
