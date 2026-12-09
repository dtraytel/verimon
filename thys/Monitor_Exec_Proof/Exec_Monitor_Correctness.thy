(*<*)
theory Exec_Monitor_Correctness
  imports "Monitor_Exec.Exec_Monitor" Indexed_Eval_Simulation "Monitor_Impl_Proof.Monitor_Instance_Valid"
begin
(*>*)

section \<open>Correctness of the executable monitor\<close>

subsection \<open>Instance of @{locale verimon}\<close>

sublocale verimon_spec \<subseteq> dmon: verimon \<phi> SIG ENV
  valid_mmasaux "init_mmasaux :: _ \<Rightarrow> mmasaux" add_new_ts_mmasaux gc_join_mmasaux
    add_new_table_mmasaux result_mmasaux
  valid_muaux_dq "init_muaux_dq :: _ \<Rightarrow> muaux_dq" add_new_muaux_dq length_muaux_dq eval_muaux_dq
  valid_mmtaux init_mmtaux update_mmtaux result_mmtaux bin_join mmulti_join
  by unfold_locales (simp_all del: bin_join.simps mmulti_join.simps add: bin_join_table mmulti_join_correct)

lemma eannotate_eq:
  "eannotate i tq vs acc = (i', tq', vs') \<Longrightarrow>
     i' = i + length vs \<and> Rep_mbuf_t tq' = drop (length vs) (Rep_mbuf_t tq) \<and>
     vs' = rev acc @ List.indexed_from i (zip (Rep_mbuf_t tq) vs)"
proof (induct vs arbitrary: i tq acc i' tq' vs')
  case (Cons v vs)
  obtain a tq0 where h: "mbuf_t_cases tq = (a, tq0)" by (cases "mbuf_t_cases tq")
  show ?case
  proof (cases a)
    case None
    then show ?thesis using Cons(2) h by simp
  next
    case (Some t)
    have lt: "Rep_mbuf_t tq = t # Rep_mbuf_t tq0" using h Some by simp
    have step: "eannotate (i + 1) tq0 vs ((i, t, v) # acc) = (i', tq', vs')"
      using Cons(2) h Some by simp
    show ?thesis using Cons(1)[OF step] lt by simp
  qed
qed simp

subsection \<open>Irrelevance of the indices\<close>

text \<open>The indices a state keeps do not change its verdicts, so they can be chosen when the monitor
  starts (@{text eindex}).\<close>

definition eforget :: "emstate \<Rightarrow> nat \<times> nat \<times> eformula \<times> nat \<times> cols \<times> ts mbuf_t" where
  "eforget st = (emstate_i st, emstate_j st, eabs (emstate_m st), emstate_n st, emstate_cs st,
     emstate_t st)"

lemma eforget_eindex[simp]: "eforget (eindex ix st) = eforget st"
  by (simp add: eforget_def eindex_def)

lemma eabs_eindex[simp]: "eabs (emstate_m (eindex ix st)) = eabs (emstate_m st)"
  by (simp add: eindex_def)

lemma emstep_eforget:
  assumes "eforget s1 = eforget s2"
  shows "fst (emstep tdb s1) = fst (emstep tdb s2) \<and>
    eforget (snd (emstep tdb s1)) = eforget (snd (emstep tdb s2))"
proof -
  obtain xs1 m1 where e1: "ieval [] (emstate_j s1 + 1) [snd tdb] (demb (fst tdb)) (emstate_m s1) = (xs1, m1)"
    by fastforce
  obtain xs2 m2 where e2: "ieval [] (emstate_j s2 + 1) [snd tdb] (demb (fst tdb)) (emstate_m s2) = (xs2, m2)"
    by fastforce
  have "map iset xs1 = map iset xs2 \<and> eabs m1 = eabs m2"
    using ieval_eeval[OF e1] ieval_eeval[OF e2] assms by (simp add: eforget_def)
  then show ?thesis
    using assms by (simp only: emstep_def e1 e2 prod.case) (auto simp: eforget_def split: prod.splits)
qed

lemma emsteps0_stateless_eforget:
  "eforget s1 = eforget s2 \<Longrightarrow> emsteps0_stateless \<pi> s1 = emsteps0_stateless \<pi> s2"
proof (induct \<pi> arbitrary: s1 s2)
  case (Cons tdb \<pi>)
  note e = emstep_eforget[OF Cons(2), of "apfst mk_db tdb"]
  show ?case
    using e Cons(1)[OF conjunct2[OF e]]
    by (simp add: Let_def split: prod.splits) (metis fst_conv snd_conv)
qed simp

lemma emonitor_eindex[simp]: "emonitor (eindex ix st) \<pi> = emonitor st \<pi>"
  unfolding emonitor_def emsteps_stateless.rep_eq by (rule emsteps0_stateless_eforget) simp

subsection \<open>Simulation of a step\<close>

lemma enumerate_zip_map:
  "List.indexed_from i (zip us (map f xs))
     = map (\<lambda>(k, u, X). (k, u, f X)) (List.indexed_from i (zip us xs))"
  by (simp add: List.indexed_from_eq_zip zip_map2 case_prod_beta)

lemma emstep_mstep:
  assumes r: "emsim_state n ks cs tw st dst" and le: "tw \<le> snd tdb"
    and kg: "kgood n ks (mstate_j st + 1) [snd tdb] (fst tdb) (mstate_m st)"
  shows "fst (emstep tdb dst)
       = map (\<lambda>(i, t, X). (i, t, etabc ks cs X)) (fst (mstep tdb st))
     \<and> emsim_state n ks cs (snd tdb) (snd (mstep tdb st)) (snd (emstep tdb dst))
     \<and> (\<forall>(i, t, X) \<in> set (fst (mstep tdb st)). table ks X)"
proof -
  have i: "emstate_i dst = mstate_i st" and j: "emstate_j dst = mstate_j st"
    and t: "Rep_mbuf_t (emstate_t dst) = mstate_t st" and mn: "mstate_n st = n"
    and dn: "emstate_n dst = n"
    and dcs: "emstate_cs dst = cs" and sim: "esim n ks cs tw (eabs (emstate_m dst)) (mstate_m st)"
    using r unfolding emsim_state_def by auto
  obtain xs m where e: "meval (mstate_j st + 1) n [snd tdb] (fst tdb) (mstate_m st) = (xs, m)"
    by (cases "meval (mstate_j st + 1) n [snd tdb] (fst tdb) (mstate_m st)")
  obtain dm where d: "eeval (mstate_j st + 1) [snd tdb] (fst tdb) (eabs (emstate_m dst))
      = (map (etabc ks cs) xs, dm)"
    and sim': "esim n ks cs (enext tw [snd tdb]) dm m"
    using esim_deval[OF sim _ e] le kg by auto
  obtain ixs im where iev: "ieval [] (mstate_j st + 1) [snd tdb] (demb (fst tdb)) (emstate_m dst) = (ixs, im)"
    by (cases "ieval [] (mstate_j st + 1) [snd tdb] (demb (fst tdb)) (emstate_m dst)")
  have ixs: "map iset ixs = map (etabc ks cs) xs" and dm: "dm = eabs im"
    using ieval_eeval[OF iev] d by simp_all
  have tb: "list_all (ftable ks) xs"
    by (rule kgood_tables[OF kg e])
  have dnx: "enext tw [snd tdb] = snd tdb" by (simp add: enext_def)
  have E: "mstep tdb st = (List.indexed_from (mstate_i st) (zip (mstate_t st @ [snd tdb]) xs),
      \<lparr> mstate_i = mstate_i st + length xs, mstate_j = mstate_j st + 1, mstate_m = m,
        mstate_n = n, mstate_t = drop (length xs) (mstate_t st @ [snd tdb]) \<rparr>)"
    unfolding default_maux.mstep_def using e mn by (simp del: drop_append)
  obtain i' tq vs where A: "eannotate (mstate_i st) (emstate_t dst @@ [snd tdb])
      (map (etabc ks cs) xs) [] = (i', tq, vs)"
    by (cases "eannotate (mstate_i st) (emstate_t dst @@ [snd tdb])
      (map (etabc ks cs) xs) []")
  have ie: "i' = mstate_i st + length xs"
    and te: "Rep_mbuf_t tq = drop (length xs) (mstate_t st @ [snd tdb])"
    and ve: "vs = List.indexed_from (mstate_i st)
      (zip (mstate_t st @ [snd tdb]) (map (etabc ks cs) xs))"
    using eannotate_eq[OF A] by (simp_all add: mbuf_t_append.rep_eq t)
  have D: "emstep tdb dst = (vs,
      \<lparr> emstate_i = i', emstate_j = mstate_j st + 1, emstate_m = im,
        emstate_n = n, emstate_cs = cs, emstate_t = tq \<rparr>)"
    using iev ixs A unfolding emstep_def i j dn dcs by simp
  show ?thesis
    unfolding E D fst_conv snd_conv ie ve
    using sim'[unfolded dnx dm] tb te
    by (auto simp: emsim_state_def enumerate_zip_map List.in_set_indexed_from_eq list_all_iff
        set_zip)
qed

lemma emstepn_mstepn:
  assumes r: "emsim_state n ks cs tw st dst" and le: "\<forall>t \<in> set ts. tw \<le> t"
    and kg: "kgood n ks (mstate_j st + length ts) ts db (mstate_m st)"
  shows "fst (emstepn (db, ts) dst)
       = map (\<lambda>(i, t, X). (i, t, etabc ks cs X)) (fst (mstepn (db, ts) st))
     \<and> emsim_state n ks cs (enext tw ts) (snd (mstepn (db, ts) st)) (snd (emstepn (db, ts) dst))
     \<and> (\<forall>(i, t, X) \<in> set (fst (mstepn (db, ts) st)). table ks X)"
proof -
  have i: "emstate_i dst = mstate_i st" and j: "emstate_j dst = mstate_j st"
    and t: "Rep_mbuf_t (emstate_t dst) = mstate_t st" and mn: "mstate_n st = n"
    and dn: "emstate_n dst = n"
    and dcs: "emstate_cs dst = cs" and sim: "esim n ks cs tw (eabs (emstate_m dst)) (mstate_m st)"
    using r unfolding emsim_state_def by auto
  obtain xs m where e: "meval (mstate_j st + length ts) n ts db (mstate_m st) = (xs, m)"
    by (cases "meval (mstate_j st + length ts) n ts db (mstate_m st)")
  obtain dm where d: "eeval (mstate_j st + length ts) ts db (eabs (emstate_m dst))
      = (map (etabc ks cs) xs, dm)"
    and sim': "esim n ks cs (enext tw ts) dm m"
    using esim_deval[OF sim le e kg] by auto
  obtain ixs im where iev: "ieval [] (mstate_j st + length ts) ts (demb db) (emstate_m dst) = (ixs, im)"
    by (cases "ieval [] (mstate_j st + length ts) ts (demb db) (emstate_m dst)")
  have ixs: "map iset ixs = map (etabc ks cs) xs" and dm: "dm = eabs im"
    using ieval_eeval[OF iev] d by simp_all
  have tb: "list_all (ftable ks) xs"
    by (rule kgood_tables[OF kg e])
  have E: "mstepn (db, ts) st = (List.indexed_from (mstate_i st) (zip (mstate_t st @ ts) xs),
      \<lparr> mstate_i = mstate_i st + length xs, mstate_j = mstate_j st + length ts, mstate_m = m,
        mstate_n = n, mstate_t = drop (length xs) (mstate_t st @ ts) \<rparr>)"
    unfolding default_maux.mstepn_def using e mn by (simp del: drop_append)
  obtain i' tq vs where A: "eannotate (mstate_i st) (emstate_t dst @@ ts)
      (map (etabc ks cs) xs) [] = (i', tq, vs)"
    by (cases "eannotate (mstate_i st) (emstate_t dst @@ ts) (map (etabc ks cs) xs) []")
  have ie: "i' = mstate_i st + length xs"
    and te: "Rep_mbuf_t tq = drop (length xs) (mstate_t st @ ts)"
    and ve: "vs = List.indexed_from (mstate_i st) (zip (mstate_t st @ ts) (map (etabc ks cs) xs))"
    using eannotate_eq[OF A] by (simp_all add: mbuf_t_append.rep_eq t)
  have D: "emstepn (db, ts) dst = (vs,
      \<lparr> emstate_i = i', emstate_j = mstate_j st + length ts, emstate_m = im,
        emstate_n = n, emstate_cs = cs, emstate_t = tq \<rparr>)"
    using iev ixs A unfolding emstepn_def i j dn dcs by simp
  show ?thesis
    unfolding E D fst_conv snd_conv ie ve
    using sim'[unfolded dm] tb te
    by (auto simp: emsim_state_def enumerate_zip_map List.in_set_indexed_from_eq list_all_iff
        set_zip)
qed

lemma emsim_state_dframe: "emsim_state n ks cs tw st dst \<Longrightarrow> eframe ks cs"
  unfolding emsim_state_def by (auto dest: esim_dframe)

subsection \<open>Simulation of a prefix\<close>

text \<open>The timestamp bound of @{const esim} is the last timestamp of the prefix read so far; the
  prefix's sortedness keeps it below the next one.\<close>

lemma emsteps0_stateless_rel:
  "emsim_state n (Formula.fv_list \<phi>) cs (last_ts \<pi>0) st dst \<Longrightarrow> kwf_mstate S E \<phi> \<pi>0 R st \<Longrightarrow>
   sorted (map snd \<pi>) \<Longrightarrow> (\<forall>x \<in> set \<pi>. last_ts \<pi>0 \<le> snd x) \<Longrightarrow>
   (\<forall>x \<in> set \<pi>. finite (fst x) \<and> wty_db S (fst x)) \<Longrightarrow>
   emsteps0_stateless \<pi> dst = map (\<lambda>(i, t, X). (i, t, etabc (Formula.fv_list \<phi>) cs X)) (msteps0_stateless \<pi> st)
   \<and> (\<forall>(i, t, X) \<in> set (msteps0_stateless \<pi> st). table (Formula.fv_list \<phi>) X)"
proof (induct \<pi> arbitrary: st dst \<pi>0)
  case Nil
  then show ?case by simp
next
  case (Cons tdb \<pi>)
  note IH = Cons(1) and r = Cons(2) and wfm = Cons(3) and srt = Cons(4)
    and lt = Cons(5) and fin = Cons(6)
  have le': "last_ts \<pi>0 \<le> snd tdb" and ft: "finite (fst tdb)" and wtd: "wty_db S (fst tdb)"
    using lt fin by simp_all
  have le: "last_ts \<pi>0 \<le> snd (apfst mk_db tdb)" using le' by simp
  have mn: "mstate_n st = n" using r by (simp add: emsim_state_def)
  have kg: "kgood n (Formula.fv_list \<phi>) (mstate_j st + 1) [snd (apfst mk_db tdb)] (fst (apfst mk_db tdb))
      (mstate_m st)"
    using kgood_mstep[OF wfm wtd le' ft] mn by simp
  have step: "fst (emstep (apfst mk_db tdb) dst)
      = map (\<lambda>(i, t, X). (i, t, etabc (Formula.fv_list \<phi>) cs X)) (fst (mstep (apfst mk_db tdb) st))"
    and r': "emsim_state n (Formula.fv_list \<phi>) cs (snd tdb) (snd (mstep (apfst mk_db tdb) st))
        (snd (emstep (apfst mk_db tdb) dst))"
    and tb: "\<forall>(i, t, X) \<in> set (fst (mstep (apfst mk_db tdb) st)). table (Formula.fv_list \<phi>) X"
    using emstep_mstep[OF r le kg] by simp_all
  have wfm': "kwf_mstate S E \<phi> (psnoc \<pi>0 tdb) R (snd (mstep (apfst mk_db tdb) st))"
    by (rule kmaux_wf_mstate_mstep[OF wfm wtd le' ft])
  have b': "\<forall>x \<in> set \<pi>. snd tdb \<le> snd x" using srt by simp
  have lts: "last_ts (psnoc \<pi>0 tdb) = snd tdb"
    using le' by transfer (auto split: list.splits)
  have lt': "\<forall>x \<in> set \<pi>. last_ts (psnoc \<pi>0 tdb) \<le> snd x" using b' lts by simp
  have r'': "emsim_state n (Formula.fv_list \<phi>) cs (last_ts (psnoc \<pi>0 tdb))
      (snd (mstep (apfst mk_db tdb) st)) (snd (emstep (apfst mk_db tdb) dst))"
    using r' lts by simp
  have srt': "sorted (map snd \<pi>)" using srt by simp
  have fin': "\<forall>x \<in> set \<pi>. finite (fst x) \<and> wty_db S (fst x)" using fin by simp
  show ?case using IH[OF r'' wfm' srt' lt' fin'] step tb by (simp add: split_beta) blast
qed

lemma emsteps_stateless_rel:
  assumes r: "emsim_state n (Formula.fv_list \<phi>) cs 0 st dst"
    and wfm: "kwf_mstate S E \<phi> pnil R st" and f: "pfinite \<pi>" and wty: "wty_prefix S \<pi>"
  shows "emsteps_stateless \<pi> dst
       = map (\<lambda>(i, t, X). (i, t, etabc (Formula.fv_list \<phi>) cs X)) (msteps_stateless \<pi> st)
     \<and> (\<forall>(i, t, X) \<in> set (msteps_stateless \<pi> st). table (Formula.fv_list \<phi>) X)"
proof -
  have srt: "sorted (map snd (Rep_prefix \<pi>))" using Rep_prefix[of \<pi>] by simp
  have fin: "\<forall>x \<in> set (Rep_prefix \<pi>). finite (fst x) \<and> wty_db S (fst x)"
    using f wty by (simp add: pfinite.rep_eq wty_prefix.rep_eq)
  show ?thesis
    unfolding emsteps_stateless.rep_eq default_maux.msteps_stateless.rep_eq
    by (rule emsteps0_stateless_rel[OF _ wfm srt _ fin]) (use r in \<open>simp_all add: last_ts.rep_eq pnil.rep_eq\<close>)
qed

subsection \<open>Several time points at once\<close>

text \<open>A state is good after a prefix if it simulates a kernel state valid after the prefix, with
  verdict tables unrestricted.  The verdicts output from a good state are determined by the prefix,
  so processing several time points at once outputs what processing them one by one does.\<close>

primrec emsteps0_state :: "(Formula.database \<times> nat) list \<Rightarrow> emstate \<Rightarrow> emstate" where
  "emsteps0_state [] ds = ds"
| "emsteps0_state (tdb # \<pi>) ds = emsteps0_state \<pi> (snd (emstep (apfst mk_db tdb) ds))"

lift_definition emsteps_state :: "Formula.prefix \<Rightarrow> emstate \<Rightarrow> emstate" is emsteps0_state .

lemma emsteps0_stateless_append: "emsteps0_stateless (\<pi> @ \<pi>') ds =
  emsteps0_stateless \<pi> ds @ emsteps0_stateless \<pi>' (emsteps0_state \<pi> ds)"
  by (induction \<pi> arbitrary: ds) (simp_all add: split_beta)

lemma emsteps0_state_append: "emsteps0_state (\<pi> @ \<pi>') ds = emsteps0_state \<pi>' (emsteps0_state \<pi> ds)"
  by (induction \<pi> arbitrary: ds) simp_all

definition emgood :: "sig \<Rightarrow> tyenv \<Rightarrow> ty Formula.formula \<Rightarrow> nat \<Rightarrow> cols \<Rightarrow> Formula.prefix \<Rightarrow>
    emstate \<Rightarrow> bool" where
  "emgood S E \<phi> n cs \<pi> dst \<longleftrightarrow> (\<exists>st. emsim_state n (Formula.fv_list \<phi>) cs (last_ts \<pi>) st dst \<and>
     kwf_mstate S E \<phi> \<pi> UNIV st)"

definition emout :: "Formula.trace \<Rightarrow> ty Formula.formula \<Rightarrow> cols \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> ts \<times> event_data table) list" where
  "emout \<sigma> \<phi> cs a b = map (\<lambda>i. (i, \<tau> \<sigma> i, etabc (Formula.fv_list \<phi>) cs {v. wf_tuple (Formula.fv_list \<phi>) v \<and>
     Formula.sat \<sigma> Map.empty (val (Formula.nfv \<phi>) (Formula.fv_list \<phi>) v) i \<phi>})) [a..<b]"

lemma emout_append: "a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> emout \<sigma> \<phi> cs a b @ emout \<sigma> \<phi> cs b c = emout \<sigma> \<phi> cs a c"
  by (simp add: emout_def upt_add_eq_append'[of a b c])

lemma last_ts_le_append: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ b \<Longrightarrow> \<forall>t \<in> set (map snd b). last_ts \<pi> \<le> t"
  using Rep_prefix[of \<pi>']
  by (cases "Rep_prefix \<pi>" rule: rev_cases) (auto simp: last_ts.rep_eq sorted_append list.case_eq_if)

lemma enext_last_ts: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ b \<Longrightarrow> enext (last_ts \<pi>) (map snd b) = last_ts \<pi>'"
  by (cases b rule: rev_cases) (auto simp: enext_def last_ts.rep_eq list.case_eq_if)

lemma emgood_emstepn:
  assumes g: "emgood S E \<phi> n cs \<pi> dst" and R: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ b"
    and wty: "wty_prefix S \<pi>'" and fin: "pfinite \<pi>'"
  shows "emgood S E \<phi> n cs \<pi>' (snd (emstepn (mk_dbs (map fst b), map snd b) dst))"
    and "prefix_of \<pi>' \<sigma> \<Longrightarrow> wty_trace S \<sigma> \<Longrightarrow> \<forall>k. finite (\<Gamma> \<sigma> k) \<Longrightarrow>
      fst (emstepn (mk_dbs (map fst b), map snd b) dst) =
        emout \<sigma> \<phi> cs (progress \<sigma> Map.empty \<phi> (plen \<pi>)) (progress \<sigma> Map.empty \<phi> (plen \<pi>'))"
proof -
  obtain st where r: "emsim_state n (Formula.fv_list \<phi>) cs (last_ts \<pi>) st dst"
    and wf: "kwf_mstate S E \<phi> \<pi> UNIV st"
    using g unfolding emgood_def by blast
  have mn: "mstate_n st = n"
    using r by (simp add: emsim_state_def)
  have kg: "kgood n (Formula.fv_list \<phi>) (mstate_j st + length (map snd b)) (map snd b)
      (mk_dbs (map fst b)) (mstate_m st)"
    using kgood_mstepn[OF wf R wty fin] by (simp add: mn)
  note E = emstepn_mstepn[OF r last_ts_le_append[OF R] kg]
  have wf': "kwf_mstate S E \<phi> \<pi>' UNIV (snd (mstepn (mk_dbs (map fst b), map snd b) st))"
    by (rule kmaux_wf_mstate_mstepn[OF wf R wty fin])
  show "emgood S E \<phi> n cs \<pi>' (snd (emstepn (mk_dbs (map fst b), map snd b) dst))"
    unfolding emgood_def using E wf' enext_last_ts[OF R] by auto
  show "fst (emstepn (mk_dbs (map fst b), map snd b) dst) =
      emout \<sigma> \<phi> cs (progress \<sigma> Map.empty \<phi> (plen \<pi>)) (progress \<sigma> Map.empty \<phi> (plen \<pi>'))"
    if p: "prefix_of \<pi>' \<sigma>" "wty_trace S \<sigma>" "\<forall>k. finite (\<Gamma> \<sigma> k)"
    using E kmaux_mstepn_output[OF wf R p] by (simp add: emout_def)
qed

lemma emgood_emsteps0:
  assumes "emgood S E \<phi> n cs \<pi> dst" and "Rep_prefix \<pi>' = Rep_prefix \<pi> @ b"
    and "wty_prefix S \<pi>'" and "pfinite \<pi>'"
  shows "emgood S E \<phi> n cs \<pi>' (emsteps0_state b dst) \<and>
    (\<forall>\<sigma>. prefix_of \<pi>' \<sigma> \<and> wty_trace S \<sigma> \<and> (\<forall>k. finite (\<Gamma> \<sigma> k)) \<longrightarrow>
      emsteps0_stateless b dst =
        emout \<sigma> \<phi> cs (progress \<sigma> Map.empty \<phi> (plen \<pi>)) (progress \<sigma> Map.empty \<phi> (plen \<pi>')))"
  using assms
proof (induction b arbitrary: \<pi> dst)
  case Nil
  have "\<pi>' = \<pi>"
    using Nil.prems(2) by (simp add: Rep_prefix_inject[symmetric])
  then show ?case
    using Nil.prems(1) by (simp add: emout_def)
next
  case (Cons x b)
  have s1: "sorted (map snd (Rep_prefix \<pi> @ [x]))"
    using Rep_prefix[of \<pi>'] Cons.prems(2) by (simp add: sorted_append)
  define \<pi>1 where "\<pi>1 = Abs_prefix (Rep_prefix \<pi> @ [x])"
  have R1: "Rep_prefix \<pi>1 = Rep_prefix \<pi> @ [x]"
    unfolding \<pi>1_def using s1 by (simp add: Abs_prefix_inverse)
  have R2: "Rep_prefix \<pi>' = Rep_prefix \<pi>1 @ b"
    using Cons.prems(2) R1 by simp
  have wty1: "wty_prefix S \<pi>1" and fin1: "pfinite \<pi>1"
    using Cons.prems(3,4) R1 R2 by (simp_all add: wty_prefix.rep_eq pfinite.rep_eq)
  have st: "emstep (apfst mk_db x) dst = emstepn (mk_dbs (map fst [x]), map snd [x]) dst"
    by (simp add: emstep_emstepn mk_dbs_single)
  note G1 = emgood_emstepn[OF Cons.prems(1) R1 wty1 fin1, folded st]
  note IH = Cons.IH[OF G1(1) R2 Cons.prems(3,4)]
  show ?case
  proof (intro conjI allI impI)
    show "emgood S E \<phi> n cs \<pi>' (emsteps0_state (x # b) dst)"
      using IH by simp
    fix \<sigma>
    assume p: "prefix_of \<pi>' \<sigma> \<and> wty_trace S \<sigma> \<and> (\<forall>k. finite (\<Gamma> \<sigma> k))"
    have le1: "\<pi>1 \<le> \<pi>'"
      using R2 by (auto simp: less_eq_prefix.rep_eq)
    have p1: "prefix_of \<pi>1 \<sigma>"
      using prefix_of_antimono[OF le1] p by blast
    have l1: "plen \<pi>1 = Suc (plen \<pi>)" and l2: "plen \<pi>' = plen \<pi>1 + length b"
      using R1 R2 by (simp_all add: plen.rep_eq)
    have m1: "progress \<sigma> Map.empty \<phi> (plen \<pi>) \<le> progress \<sigma> Map.empty \<phi> (plen \<pi>1)"
      using progress_mono[of "plen \<pi>" "plen \<pi>1" Map.empty \<sigma> \<phi>] l1 by simp
    have m2: "progress \<sigma> Map.empty \<phi> (plen \<pi>1) \<le> progress \<sigma> Map.empty \<phi> (plen \<pi>')"
      using progress_mono[of "plen \<pi>1" "plen \<pi>'" Map.empty \<sigma> \<phi>] l2 by simp
    show "emsteps0_stateless (x # b) dst =
        emout \<sigma> \<phi> cs (progress \<sigma> Map.empty \<phi> (plen \<pi>)) (progress \<sigma> Map.empty \<phi> (plen \<pi>'))"
      using G1(2)[OF p1 conjunct1[OF conjunct2[OF p]] conjunct2[OF conjunct2[OF p]]] p IH emout_append[OF m1 m2]
      by (simp add: split_beta)
  qed
qed

text \<open>From a good state, the verdicts of several time points processed at once are those of the
  time points processed one by one.\<close>

lemma emgood_emstepn_emsteps0:
  assumes "emgood S E \<phi> n cs \<pi> dst" and R: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ b"
    and wty: "wty_prefix S \<pi>'" and fin: "pfinite \<pi>'"
  shows "fst (emstepn (mk_dbs (map fst b), map snd b) dst) = emsteps0_stateless b dst"
proof -
  obtain \<sigma> where p: "prefix_of \<pi>' \<sigma>" "wty_trace S \<sigma>" "\<forall>k. finite (\<Gamma> \<sigma> k)"
    using ex_prefix_of_wty_finite[OF wty fin] by blast
  show ?thesis
    using emgood_emstepn(2)[OF assms p] emgood_emsteps0[OF assms] p by simp
qed

text \<open>The verdicts output from two good states after the same prefix agree.\<close>

lemma emgood_emsteps0_eq:
  assumes "emgood S E \<phi> n cs \<pi> dst" "emgood S E \<phi> n cs \<pi> dst'" and R: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ b"
    and wty: "wty_prefix S \<pi>'" and fin: "pfinite \<pi>'"
  shows "emsteps0_stateless b dst = emsteps0_stateless b dst'"
proof -
  obtain \<sigma> where p: "prefix_of \<pi>' \<sigma>" "wty_trace S \<sigma>" "\<forall>k. finite (\<Gamma> \<sigma> k)"
    using ex_prefix_of_wty_finite[OF wty fin] by blast
  show ?thesis
    using emgood_emsteps0[OF assms(1) R wty fin] emgood_emsteps0[OF assms(2) R wty fin] p by simp
qed

lemma prefix_split:
  assumes "Rep_prefix \<pi>' = Rep_prefix \<pi> @ b1 @ b2" "wty_prefix S \<pi>'" "pfinite \<pi>'"
  obtains \<pi>1 where "Rep_prefix \<pi>1 = Rep_prefix \<pi> @ b1" "Rep_prefix \<pi>' = Rep_prefix \<pi>1 @ b2"
    "wty_prefix S \<pi>1" "pfinite \<pi>1"
proof -
  have s1: "sorted (map snd (Rep_prefix \<pi> @ b1))"
    using Rep_prefix[of \<pi>'] assms(1) by (simp add: sorted_append)
  define \<pi>1 where "\<pi>1 = Abs_prefix (Rep_prefix \<pi> @ b1)"
  have R1: "Rep_prefix \<pi>1 = Rep_prefix \<pi> @ b1"
    unfolding \<pi>1_def using s1 by (simp add: Abs_prefix_inverse)
  show thesis
    by (rule that[OF R1]) (use assms R1 in \<open>auto simp: wty_prefix.rep_eq pfinite.rep_eq\<close>)
qed

lemma emgood_split:
  assumes g: "emgood S E \<phi> n cs \<pi> dst" and R: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ b1 @ b2"
    and wty: "wty_prefix S \<pi>'" and fin: "pfinite \<pi>'"
  shows "fst (emstepn (mk_dbs (map fst b1), map snd b1) dst) @
      emsteps0_stateless b2 (snd (emstepn (mk_dbs (map fst b1), map snd b1) dst)) = emsteps0_stateless (b1 @ b2) dst"
    and "emgood S E \<phi> n cs \<pi>' (emsteps0_state b2 (snd (emstepn (mk_dbs (map fst b1), map snd b1) dst)))"
proof -
  obtain \<pi>1 where R1: "Rep_prefix \<pi>1 = Rep_prefix \<pi> @ b1" and R2: "Rep_prefix \<pi>' = Rep_prefix \<pi>1 @ b2"
    and wty1: "wty_prefix S \<pi>1" and fin1: "pfinite \<pi>1"
    using prefix_split[OF R wty fin] .
  note G = emgood_emstepn[OF g R1 wty1 fin1]
  have g2: "emgood S E \<phi> n cs \<pi>1 (emsteps0_state b1 dst)"
    using emgood_emsteps0[OF g R1 wty1 fin1] by blast
  show "fst (emstepn (mk_dbs (map fst b1), map snd b1) dst) @
      emsteps0_stateless b2 (snd (emstepn (mk_dbs (map fst b1), map snd b1) dst)) = emsteps0_stateless (b1 @ b2) dst"
    unfolding emsteps0_stateless_append emgood_emstepn_emsteps0[OF g R1 wty1 fin1]
    using emgood_emsteps0_eq[OF G(1) g2 R2 wty fin] by simp
  show "emgood S E \<phi> n cs \<pi>' (emsteps0_state b2 (snd (emstepn (mk_dbs (map fst b1), map snd b1) dst)))"
    using emgood_emsteps0[OF G(1) R2 wty fin] by blast
qed

subsection \<open>Transfer of the kernel's theorems\<close>

text \<open>The kernel's results hold with @{const emonitor} in place of the kernel's monitor, for every
  related initial state: its verdict tables are the kernel's with the columns @{text cs}.\<close>

lemma flatten_verdicts_map_image:
  "flatten_verdicts (map (\<lambda>(i, t, X). (i, t, f ` X)) Vs) = (\<lambda>(i, t, v). (i, t, f v)) ` flatten_verdicts Vs"
  by (auto simp: flatten_verdicts_def image_UN image_image split_beta)

lemma map_etabw_etabc:
  "eframe ks cs \<Longrightarrow> \<forall>(i, t, X) \<in> set V. table ks X \<Longrightarrow>
   map (\<lambda>(i, t, X). (i, t, etabw ks cs X)) (map (\<lambda>(i, t, X). (i, t, etabc ks cs X)) V) = V"
  by (induct V) (auto simp: etabw_dtabc)

context verimon_spec
begin

theorem emonitor_monitor:
  assumes r: "emsim_state n (Formula.fv_list \<phi>) cs 0 (minit_safe \<phi>) dst"
    and f: "pfinite \<pi>" and wty: "wty_prefix SIG \<pi>"
  shows "emonitor dst \<pi> = map (\<lambda>(i, t, X). (i, t, etabc (Formula.fv_list \<phi>) cs X)) (Monitor_Instance.monitor \<phi> \<pi>)"
    and "\<forall>(i, t, X) \<in> set (Monitor_Instance.monitor \<phi> \<pi>). table (Formula.fv_list \<phi>) X"
  using emsteps_stateless_rel[OF r kmaux_wf_mstate_minit_safe[OF well_typed monitorable] f wty]
  by (simp_all add: emonitor_def default_maux.monitor_def)

theorem emonitor_widen:
  assumes r: "emsim_state n (Formula.fv_list \<phi>) cs 0 (minit_safe \<phi>) dst"
    and f: "pfinite \<pi>" and wty: "wty_prefix SIG \<pi>"
  shows "map (\<lambda>(i, t, X). (i, t, etabw (Formula.fv_list \<phi>) cs X)) (emonitor dst \<pi>) = Monitor_Instance.monitor \<phi> \<pi>"
  unfolding emonitor_monitor(1)[OF r f wty]
  by (rule map_etabw_etabc[OF emsim_state_dframe[OF r] emonitor_monitor(2)[OF r f wty]])

theorem emonitor_mverdicts:
  assumes r: "emsim_state n (Formula.fv_list \<phi>) cs 0 (minit_safe \<phi>) dst"
    and f: "pfinite \<pi>" and wty: "wty_prefix SIG \<pi>"
  shows "flatten_verdicts (emonitor dst \<pi>) =
    (\<lambda>(i, t, v). (i, t, restrict cs (Formula.fv_list \<phi>) v)) ` Mt \<pi>"
  unfolding emonitor_monitor(1)[OF r f wty] etabc_def flatten_verdicts_map_image
    Monitor_Instance.monitor_def dmon.monitor_mverdicts[OF wty f] ..

theorem emstep_mverdicts:
  assumes r: "emsim_state n (Formula.fv_list \<phi>) cs (last_ts \<pi>) st dst"
    and wf: "dmon.wf_mstate SIG ENV \<phi> \<pi> R st"
    and wtydb: "wty_db SIG (fst tdb)" and fin: "finite (fst tdb)"
    and le: "last_ts \<pi> \<le> snd tdb"
    and restrict: "mem_restr R (Formula.fv_list \<phi>) v"
  shows "(i, t, v) \<in> flatten_verdicts (map (\<lambda>(i, t, X). (i, t, etabw (Formula.fv_list \<phi>) cs X))
        (fst (emstep (apfst mk_db tdb) dst)))
     \<longleftrightarrow> (i, t, v) \<in> Mt (psnoc \<pi> tdb) - Mt \<pi>"
proof -
  have tle': "last_ts \<pi> \<le> snd (apfst mk_db tdb)" using le by simp
  have mn: "mstate_n st = n" using r by (simp add: emsim_state_def)
  have kg: "kgood n (Formula.fv_list \<phi>) (mstate_j st + 1) [snd (apfst mk_db tdb)] (fst (apfst mk_db tdb))
      (mstate_m st)"
    using kgood_mstep[OF wf wtydb le fin] mn by simp
  have step: "fst (emstep (apfst mk_db tdb) dst)
      = map (\<lambda>(i, t, X). (i, t, etabc (Formula.fv_list \<phi>) cs X)) (fst (mstep (apfst mk_db tdb) st))"
    and tb: "\<forall>(i, t, X) \<in> set (fst (mstep (apfst mk_db tdb) st)). table (Formula.fv_list \<phi>) X"
    using emstep_mstep[OF r tle' kg] by simp_all
  have "map (\<lambda>(i, t, X). (i, t, etabw (Formula.fv_list \<phi>) cs X)) (fst (emstep (apfst mk_db tdb) dst))
      = fst (mstep (apfst mk_db tdb) st)"
    unfolding step by (rule map_etabw_etabc[OF emsim_state_dframe[OF r] tb])
  then show ?thesis
    unfolding Monitor_Instance.mstep_def
    using dmon.mstep_mverdicts[OF wf wtydb le restrict fin] by simp
qed

end

(*<*)
end
(*>*)
