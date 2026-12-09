(*<*)
theory Log_Monitor_Online
  imports Log_Monitor_Correctness
begin
(*>*)

section \<open>Online correctness of the log monitor\<close>

text \<open>The invariant @{text wf_vstate} relates the state to the bytes read and the prefix they
  denote; each chunk preserves it and outputs exactly the verdicts the longer prefix adds.\<close>

subsection \<open>Monitor state after a prefix\<close>

lemma emstep_indices:
  assumes "emstep tdb ds = (vs, ds')"
  shows "emstate_i ds \<le> emstate_i ds'" and "(k, t, X) \<in> set vs \<Longrightarrow> emstate_i ds \<le> k \<and> k < emstate_i ds'"
proof -
  obtain xs m where d: "ieval [] (emstate_j ds + 1) [snd tdb] (demb (fst tdb)) (emstate_m ds) = (xs, m)"
    by fastforce
  obtain i' tq vs' where a: "eannotate (emstate_i ds) (emstate_t ds @@ [snd tdb]) (map iset xs) [] = (i', tq, vs')"
    by (metis prod.exhaust)
  have "fst (emstep tdb ds) = vs'" "emstate_i (snd (emstep tdb ds)) = i'"
    using d a by (simp_all add: emstep_def)
  then have vs: "vs = vs'" and i': "emstate_i ds' = i'"
    by (simp_all add: assms)
  note e = eannotate_eq[OF a]
  show "emstate_i ds \<le> emstate_i ds'"
    using e by (simp add: i')
  assume "(k, t, X) \<in> set vs"
  then show "emstate_i ds \<le> k \<and> k < emstate_i ds'"
    using e by (auto simp: vs i' List.in_set_indexed_from_eq)
qed

lemma emsteps0_state_mono: "emstate_i ds \<le> emstate_i (emsteps0_state \<pi> ds)"
proof (induction \<pi> arbitrary: ds)
  case (Cons tdb \<pi>)
  obtain vs ds1 where s: "emstep (apfst mk_db tdb) ds = (vs, ds1)"
    by fastforce
  show ?case
    using Cons.IH[of ds1] emstep_indices(1)[OF s] by (simp add: s)
qed simp

lemma emsteps0_indices:
  "(k, t, X) \<in> set (emsteps0_stateless \<pi> ds) \<Longrightarrow> emstate_i ds \<le> k \<and> k < emstate_i (emsteps0_state \<pi> ds)"
proof (induction \<pi> arbitrary: ds)
  case (Cons tdb \<pi>)
  obtain vs ds1 where s: "emstep (apfst mk_db tdb) ds = (vs, ds1)"
    by fastforce
  from Cons.prems have "(k, t, X) \<in> set vs \<or> (k, t, X) \<in> set (emsteps0_stateless \<pi> ds1)"
    by (simp add: s)
  then show ?case
  proof
    assume "(k, t, X) \<in> set vs"
    with emstep_indices[OF s] emsteps0_state_mono[of ds1 \<pi>] show ?thesis
      by (fastforce simp: s)
  next
    assume "(k, t, X) \<in> set (emsteps0_stateless \<pi> ds1)"
    with Cons.IH[of ds1] emstep_indices(1)[OF s] show ?thesis
      by (fastforce simp: s)
  qed
qed simp

lemma flatten_verdicts_dmsteps0_append:
  "flatten_verdicts (emsteps0_stateless \<pi>' (emsteps0_state \<pi> ds)) =
    flatten_verdicts (emsteps0_stateless (\<pi> @ \<pi>') ds) - flatten_verdicts (emsteps0_stateless \<pi> ds)"
proof -
  let ?k = "emstate_i (emsteps0_state \<pi> ds)"
  let ?A = "flatten_verdicts (emsteps0_stateless \<pi> ds)"
  let ?B = "flatten_verdicts (emsteps0_stateless \<pi>' (emsteps0_state \<pi> ds))"
  have A: "x \<in> ?A \<Longrightarrow> fst x < ?k" for x
    using emsteps0_indices[of _ _ _ \<pi> ds] by (fastforce simp: flatten_verdicts_def)
  have B: "x \<in> ?B \<Longrightarrow> ?k \<le> fst x" for x
    using emsteps0_indices[of _ _ _ \<pi>' "emsteps0_state \<pi> ds"] emsteps0_state_mono[of ds \<pi>]
    by (fastforce simp: flatten_verdicts_def)
  have "flatten_verdicts (emsteps0_stateless (\<pi> @ \<pi>') ds) = ?A \<union> ?B"
    by (simp add: emsteps0_stateless_append)
  moreover have "?A \<inter> ?B = {}"
    using A B by fastforce
  ultimately show ?thesis
    by blast
qed

subsection \<open>Feeding the parsed items\<close>

lemma usteps_state:
  "(snd (usteps tps ust)) = emsteps0_state (map (apfst set) tps) (ust)"
proof (induction tps arbitrary: ust)
  case (Cons tp tps)
  obtain xs t where tp: "tp = (xs, t)"
    by (cases tp)
  obtain vs1 ust1 where u: "emstep (build_db xs, t) ust = (vs1, ust1)"
    by fastforce
  have "emstep (mk_db (set xs), t) ust = (vs1, ust1)"
    using u by (simp add: build_db_mk_db)
  then show ?case
    using Cons.IH[of ust1] u by (cases "usteps tps ust1") (simp add: tp)
qed simp

lemma vitems_from:
  assumes oks: "oks xs = Some es" and v: "vitems cf xs (ust, lt) = (vs, z')"
  shows "those (map (conv_item cf) es) = None \<Longrightarrow> has_verror vs"
    and "those (map (conv_item cf) es) = Some tps \<Longrightarrow> \<not> has_verror vs \<longleftrightarrow> sorted (lt # map snd tps)"
    and "those (map (conv_item cf) es) = Some tps \<Longrightarrow> \<not> has_verror vs \<Longrightarrow>
      vverdicts vs = fst (vrunb cf tps ust) \<and> z' = (snd (vrunb cf tps ust), last (lt # map snd tps))"
proof -
  show "those (map (conv_item cf) es) = None \<Longrightarrow> has_verror vs"
    using vitemsb_err[of xs cf "(ust, lt)" "[]" "[]"] oks v by (auto simp: vitems_def)
  assume tps: "those (map (conv_item cf) es) = Some tps"
  have ok: "\<not> has_verror vs \<and> vverdicts vs = fst (vrunb cf tps ust) \<and> z' = (snd (vrunb cf tps ust), last (lt # map snd tps))"
    if "sorted (lt # map snd tps)"
    using vitemsb_ok[OF oks tps that, of "[]" ust] v by (simp add: vitems_def)
  have err: "has_verror vs" if "\<not> sorted (lt # map snd tps)"
    using vitemsb_err[of xs cf "(ust, lt)" "[]" "[]"] oks tps that v by (auto simp: vitems_def)
  show "\<not> has_verror vs \<longleftrightarrow> sorted (lt # map snd tps)"
    using ok err by blast
  show "\<not> has_verror vs \<Longrightarrow> vverdicts vs = fst (vrunb cf tps ust) \<and> z' = (snd (vrunb cf tps ust), last (lt # map snd tps))"
    using ok err by blast
qed

subsection \<open>Prefix denoted by the items\<close>

lemma those_append: "those (xs @ ys) = Option.bind (those xs) (\<lambda>as. map_option ((@) as) (those ys))"
proof (induction xs)
  case (Cons x xs)
  then show ?case
    by (cases x; cases "those xs") (auto simp: option.map_comp comp_def intro!: option.map_cong0)
qed (simp add: option.map_ident)

lemma sorted_append_last_ts:
  assumes "sorted (map snd (Rep_prefix \<pi>))"
  shows "sorted (map snd (Rep_prefix \<pi> @ xs)) \<longleftrightarrow> sorted (last_ts \<pi> # map snd xs)"
proof (cases "Rep_prefix \<pi>" rule: rev_cases)
  case Nil
  then show ?thesis
    by (simp add: last_ts.rep_eq)
next
  case (snoc ys y)
  have lt: "last_ts \<pi> = snd y"
    by (simp add: last_ts.rep_eq snoc list.case_eq_if)
  from assms show ?thesis
    by (auto simp: snoc lt sorted_append intro: order.trans)
qed

lemma last_ts_append:
  "Rep_prefix \<pi>' = Rep_prefix \<pi> @ xs \<Longrightarrow> last_ts \<pi>' = last (last_ts \<pi> # map snd xs)"
  by (cases xs rule: rev_cases) (auto simp: last_ts.rep_eq list.case_eq_if)

lemma less_eq_prefix_append: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ xs \<Longrightarrow> \<pi> \<le> \<pi>'"
  by transfer auto

lemma prefix_of_items_append:
  assumes lk: "vc_lookup cf = lsig_lookup (vc_lsig cf)"
    and p: "prefix_of_items (sf (vc_pf cf)) (vc_lsig cf) None es1 = Some \<pi>"
  shows "prefix_of_items (sf (vc_pf cf)) (vc_lsig cf) fin (es1 @ abs_items es2) =
    (case those (map (conv_item cf) es2) of
      None \<Rightarrow> None
    | Some tps \<Rightarrow> (let \<delta> = map (apfst set) (tps @ fin_tps fin) in
        if sorted (last_ts \<pi> # map snd \<delta>) then Some (prefix_of_list (Rep_prefix \<pi> @ \<delta>)) else None))"
proof -
  let ?tp = "tp_of_item (sf (vc_pf cf)) (vc_lsig cf)"
  from p obtain T1 where T1: "those (map ?tp es1) = Some T1" and srt: "sorted (map snd T1)"
    and \<pi>: "\<pi> = prefix_of_list T1"
    by (auto simp: prefix_of_items_def split: option.splits if_splits)
  have R: "Rep_prefix \<pi> = T1"
    using srt by (simp add: \<pi> Rep_prefix_of_list)
  have F: "(case fin of None \<Rightarrow> [] | Some t \<Rightarrow> [({}, t)]) = map (apfst set) (fin_tps fin)"
    by (simp add: fin_tps_def split: option.splits)
  have T2: "those (map ?tp (abs_items es2)) = map_option (map (apfst set)) (those (map (conv_item cf) es2))"
    by (rule those_conv_item[OF lk])
  have T: "those (map ?tp (es1 @ abs_items es2)) =
    map_option ((@) T1) (map_option (map (apfst set)) (those (map (conv_item cf) es2)))"
    by (simp only: map_append those_append T1 T2 bind.simps)
  show ?thesis
  proof (cases "those (map (conv_item cf) es2)")
    case None
    then show ?thesis
      unfolding prefix_of_items_def T by simp
  next
    case (Some tps)
    let ?\<delta> = "map (apfst set) (tps @ fin_tps fin)"
    have S: "sorted (map snd (T1 @ ?\<delta>)) \<longleftrightarrow> sorted (last_ts \<pi> # map snd ?\<delta>)"
      using sorted_append_last_ts[of \<pi> ?\<delta>] srt by (simp only: R)
    have E: "(T1 @ map (apfst set) tps) @ (case fin of None \<Rightarrow> [] | Some t \<Rightarrow> [({}, t)]) = T1 @ ?\<delta>"
      by (simp add: F)
    have "those (map ?tp (es1 @ abs_items es2)) = Some (T1 @ map (apfst set) tps)"
      unfolding T Some by simp
    then show ?thesis
      unfolding prefix_of_items_def Let_def by (simp only: option.case Some E S R)
  qed
qed

lemma vitems_fin:
  fixes fin :: "nat option" and pos :: integer
  assumes oks: "oks xs = Some es" and v: "vitems cf xs (ust, lt) = (vs, z')"
  defines "V \<equiv> vs @ (case fin of None \<Rightarrow> [] | Some t \<Rightarrow> [fst (vtp pos [] t z')])"
  shows "those (map (conv_item cf) es) = None \<Longrightarrow> has_verror V"
    and "those (map (conv_item cf) es) = Some tps \<Longrightarrow> \<not> has_verror V \<longleftrightarrow> sorted (lt # map snd (tps @ fin_tps fin))"
    and "those (map (conv_item cf) es) = Some tps \<Longrightarrow> \<not> has_verror V \<Longrightarrow>
      vverdicts V = fst (vrunb cf tps ust) @ (case fin of None \<Rightarrow> []
        | Some t \<Rightarrow> fst (emstep (build_db [], t) (snd (vrunb cf tps ust))))"
proof -
  note F = vitems_from[OF oks v]
  show "those (map (conv_item cf) es) = None \<Longrightarrow> has_verror V"
    using F(1) by (simp add: V_def)
  assume tps: "those (map (conv_item cf) es) = Some tps"
  have A: "\<not> has_verror vs \<longleftrightarrow> sorted (lt # map snd tps)"
    using F(2)[OF tps] .
  have B: "\<not> has_verror vs \<Longrightarrow> vverdicts vs = fst (vrunb cf tps ust) \<and> z' = (snd (vrunb cf tps ust), last (lt # map snd tps))"
    using F(3)[OF tps] .
  have E: "(\<not> has_verror V \<longleftrightarrow> sorted (lt # map snd (tps @ fin_tps fin))) \<and>
    (\<not> has_verror V \<longrightarrow> vverdicts V = fst (vrunb cf tps ust) @ (case fin of None \<Rightarrow> []
        | Some t \<Rightarrow> fst (emstep (build_db [], t) (snd (vrunb cf tps ust)))))"
  proof (cases fin)
    case None
    then show ?thesis
      using A B by (auto simp: V_def fin_tps_def)
  next
    case (Some t)
    obtain vs1 ust1 where u: "emstep (build_db [], t) (snd (vrunb cf tps ust)) = (vs1, ust1)"
      by (metis prod.exhaust)
    have S1: "sorted (lt # map snd tps) \<Longrightarrow> sorted (lt # map snd (tps @ fin_tps fin)) \<longleftrightarrow> \<not> t < last (lt # map snd tps)"
      using sorted_snoc_last[of lt "map snd tps" t] by (auto simp: Some fin_tps_def not_less)
    have S2: "\<not> sorted (lt # map snd tps) \<Longrightarrow> \<not> sorted (lt # map snd (tps @ fin_tps fin))"
      by (auto simp: sorted_append)
    show ?thesis
      using A B u S1 S2 by (auto simp: V_def Some vtp_def fin_tps_def split: prod.splits)
  qed
  then show "\<not> has_verror V \<longleftrightarrow> sorted (lt # map snd (tps @ fin_tps fin))"
    and "\<not> has_verror V \<Longrightarrow> vverdicts V = fst (vrunb cf tps ust) @ (case fin of None \<Rightarrow> []
        | Some t \<Rightarrow> fst (emstep (build_db [], t) (snd (vrunb cf tps ust))))"
    by auto
qed

subsection \<open>Prefix denoted by the bytes read\<close>

text \<open>The prefix of the items the streaming parser has output for the bytes read, if they denote one.\<close>

definition stream_prefix :: "(string \<Rightarrow> bool) \<Rightarrow> (string \<Rightarrow> double option) \<Rightarrow> lsig \<Rightarrow> string \<Rightarrow>
    Formula.prefix option" where
  "stream_prefix K pf S s = Option.bind (fstream_run K s fstream_init) (\<lambda>(es, _). prefix_of_items pf S None es)"

lemma vinit_Inr_state:
  assumes "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (e, ust, n))"
  shows "cf = VConf (vskip_fun (vskip filt \<phi> S)) S (lsig_lookup_fun S) pf bt" and "e = einit" and "n = 0"
    and "eminit_verimon ix mw rw (lsig_tsig S) \<phi> = Inr ust" and "efail_nodes (eabs (emstate_m ust)) = 0"
  using assms by (auto simp: vinit_def Let_def split: if_splits sum.splits)

lemma emsteps_state_Rep: "emsteps_state \<pi> ds = emsteps0_state (Rep_prefix \<pi>) ds"
  by (simp add: emsteps_state_def)

lemma emonitor_Rep: "emonitor ds \<pi> = emsteps0_stateless (Rep_prefix \<pi>) ds"
  by (simp add: emonitor_def emsteps_stateless.rep_eq)

lemma prefix_of_list_Nil: "prefix_of_list [] = pnil"
  by transfer simp

lemma prefix_of_items_Nil: "prefix_of_items pf S None [] = Some pnil"
  by (simp add: prefix_of_items_def prefix_of_list_Nil)

lemma sorted_Rep_prefix: "sorted (map snd (Rep_prefix \<pi>))"
  using Rep_prefix[of \<pi>] by simp

lemma prefix_of_items_append_Some:
  assumes "prefix_of_items pf S fin (es @ es') = Some \<pi>'"
  obtains \<pi> where "prefix_of_items pf S None es = Some \<pi>" and "\<pi> \<le> \<pi>'"
proof -
  let ?F = "case fin of None \<Rightarrow> [] | Some t \<Rightarrow> [({}, t)]"
  obtain T where T: "those (map (tp_of_item pf S) (es @ es')) = Some T"
    and srt: "sorted (map snd (T @ ?F))" and R: "Rep_prefix \<pi>' = T @ ?F"
    using prefix_of_items_Some[OF assms] .
  then obtain T1 T2 where T1: "those (map (tp_of_item pf S) es) = Some T1" and T12: "T = T1 @ T2"
    by (cases "those (map (tp_of_item pf S) es)"; cases "those (map (tp_of_item pf S) es')")
      (auto simp: those_append)
  have s1: "sorted (map snd T1)"
    using srt by (simp add: T12 sorted_append)
  show thesis
  proof (rule that)
    show "prefix_of_items pf S None es = Some (prefix_of_list T1)"
      using s1 by (simp add: prefix_of_items_def T1)
    show "prefix_of_list T1 \<le> \<pi>'"
      by (rule less_eq_prefix_append) (simp add: R T12 Rep_prefix_of_list[OF s1])
  qed
qed

lemma stream_prefix_append_Some:
  assumes "stream_prefix K pf S (s @ s') = Some \<pi>'"
  obtains \<pi> where "stream_prefix K pf S s = Some \<pi>" and "\<pi> \<le> \<pi>'"
proof -
  from assms obtain es st es2 st2 where r: "fstream_run K s fstream_init = Some (es, st)"
    and "fstream_run K s' st = Some (es2, st2)" and p: "prefix_of_items pf S None (es @ es2) = Some \<pi>'"
    by (cases "fstream_run K s fstream_init"; cases "fstream_run K s' (snd (the (fstream_run K s fstream_init)))")
      (auto simp: stream_prefix_def fstream_run_append)
  from prefix_of_items_append_Some[OF p] obtain \<pi> where "prefix_of_items pf S None es = Some \<pi>" "\<pi> \<le> \<pi>'" .
  then show thesis
    by (intro that[of \<pi>]) (simp_all add: stream_prefix_def r)
qed

lemma stream_prefix_mono:
  assumes "stream_prefix K pf S s = Some \<pi>" and "stream_prefix K pf S (s @ s') = Some \<pi>'"
  shows "\<pi> \<le> \<pi>'"
  using stream_prefix_append_Some[OF assms(2)] assms(1) by auto

lemma less_eq_prefix_Rep: "\<pi> \<le> \<pi>' \<Longrightarrow> \<exists>xs. Rep_prefix \<pi>' = Rep_prefix \<pi> @ xs"
  by transfer auto

lemma stream_prefix_filter:
  assumes "stream_prefix (\<lambda>_. True) pf S s = Some \<pi>"
  shows "stream_prefix K pf S s = Some (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. K (Rep_string8 (fst e))}) \<pi>)"
proof -
  from assms obtain es st where r: "stream_run s stream_init = Some (es, st)"
    and p: "prefix_of_items pf S None es = Some \<pi>"
    by (cases "stream_run s stream_init") (auto simp: stream_prefix_def fstream_run_init)
  show ?thesis
    using prefix_of_items_filter[OF p, of K] by (cases st) (auto simp: stream_prefix_def fstream_run_init r)
qed

lemma log_prefix_filter:
  assumes "log_prefix (\<lambda>_. True) pf S fin s = Some \<pi>"
  shows "log_prefix K pf S fin s = Some (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. K (Rep_string8 (fst e))}) \<pi>)"
proof -
  from assms obtain items where "parse_log s = Some items" and p: "prefix_of_items pf S fin items = Some \<pi>"
    by (cases "parse_log s") (auto simp: log_prefix_def)
  then show ?thesis
    by (simp add: log_prefix_def prefix_of_items_filter[OF p])
qed

lemma stream_prefix_items: "stream_prefix K pf S s = Some \<pi> \<Longrightarrow> \<exists>es. prefix_of_items pf S None es = Some \<pi>"
  by (cases "fstream_run K s fstream_init") (auto simp: stream_prefix_def)

lemma log_prefix_items: "log_prefix K pf S fin s = Some \<pi> \<Longrightarrow> \<exists>es. prefix_of_items pf S fin es = Some \<pi>"
  by (cases "parse_log s") (auto simp: log_prefix_def)

lemma log_prefix_fparse_log: "log_prefix K pf S fin s = Option.bind (fparse_log K s) (prefix_of_items pf S fin)"
  by (cases "parse_log s") (simp_all add: log_prefix_def fparse_log_correct)

lemma log_prefix_stream_prefix:
  assumes "log_prefix K pf S fin s = Some \<pi>'"
  obtains \<pi> where "stream_prefix K pf S s = Some \<pi>" and "\<pi> \<le> \<pi>'"
proof -
  from assms obtain es st es2 where r: "fstream_run K s fstream_init = Some (es, st)"
    and p: "prefix_of_items pf S fin (es @ es2) = Some \<pi>'"
    by (auto simp: log_prefix_fparse_log fparse_log_def bind_eq_Some_conv split: option.splits)
  from prefix_of_items_append_Some[OF p] obtain \<pi> where "prefix_of_items pf S None es = Some \<pi>" "\<pi> \<le> \<pi>'" .
  then show thesis
    by (intro that[of \<pi>]) (simp_all add: stream_prefix_def r)
qed

subsection \<open>Invariant of the state\<close>

context verimon_log
begin

context
  fixes bt :: bool and ix :: ipolicy and mw :: bool
begin

text \<open>A monitor state is good after a prefix if it simulates a valid kernel state for the prepared
  formula after the prefix (@{const emgood}): then the verdicts it outputs do not depend on how the
  time points were grouped into steps.\<close>

definition egood :: "Formula.prefix \<Rightarrow> emstate \<Rightarrow> bool" where
  "egood \<pi> ust \<longleftrightarrow> emgood (lsig_lookup S) (convert_tysym o check_subst o TAny) (eprep (\<psi>_mw mw))
     (Formula.nfv (eprep (\<psi>_mw mw))) (ecols (Formula.fv_list (eprep (\<psi>_mw mw)))) \<pi> ust"

text \<open>The parser state of @{text z} is the streaming parser's after the bytes @{text s}, and its
  monitor state is good after the prefix @{text \<pi>} of the kept events.\<close>

definition wf_vstate :: "bool \<Rightarrow> (bytes \<Rightarrow> double option) \<Rightarrow> vconf \<Rightarrow> string \<Rightarrow> Formula.prefix \<Rightarrow> vstate \<Rightarrow> bool" where
  "wf_vstate filt pf cf s \<pi> z \<longleftrightarrow> (\<exists>ust0 b l ps sp ust es.
     vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0)) \<and>
     z = ((b, l, Some ps, sp), (ust, last_ts \<pi>)) \<and> wf0 l \<and>
     fstream_run (keep_spec filt \<phi> S) s fstream_init = Some (es, abs_l0 l, map_fpstate Rep_bytes ps) \<and>
     prefix_of_items (sf pf) S None es = Some \<pi> \<and>
     egood \<pi> ust)"

lemma emonitor_verdict_spec:
  assumes init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0))"
    and p: "prefix_of_items (sf pf) S fin es = Some \<rho>"
  shows "flatten_verdicts (emonitor ust0 \<rho>) = verdict_spec S typed_\<phi> \<rho>"
proof -
  note w = prefix_of_items_wty[OF p]
  have "wty_prefix (map_sig (convert_tysym o check_subst) (lsig_tsig S)) \<rho>"
    using w(1) by (simp add: map_sig_lsig)
  then show ?thesis
    unfolding verdict_spec_Mt by (rule eminit_verimon_mverdicts[OF vinit_Inr_state(4,5)[OF init] w(2)])
qed

lemma verdict_spec_mono_items:
  assumes init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0))"
    and p: "prefix_of_items (sf pf) S fin es = Some \<pi>" and p': "prefix_of_items (sf pf) S fin' es' = Some \<pi>'"
    and le: "\<pi> \<le> \<pi>'"
  shows "verdict_spec S typed_\<phi> \<pi> \<subseteq> verdict_spec S typed_\<phi> \<pi>'"
proof -
  obtain xs where R: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ xs"
    using less_eq_prefix_Rep[OF le] ..
  show ?thesis
    unfolding emonitor_verdict_spec[OF init p, symmetric] emonitor_verdict_spec[OF init p', symmetric]
    by (auto simp: emonitor_Rep R emsteps0_stateless_append)
qed

lemma egood_init:
  assumes "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0))"
  shows "egood pnil ust0"
  using eminit_verimon_emgood[OF vinit_Inr_state(4,5)[OF assms]] by (simp add: egood_def map_sig_lsig)

lemma egood_ubatch:
  assumes g: "egood \<pi> ust" and R: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ map (apfst set) (tpa @ tpb)"
    and wty: "wty_prefix (lsig_lookup S) \<pi>'" and fin: "pfinite \<pi>'"
  shows "fst (ubatch tpa ust) @ emsteps0_stateless (map (apfst set) tpb) (snd (ubatch tpa ust)) =
      emsteps0_stateless (map (apfst set) (tpa @ tpb)) ust"
    and "egood \<pi>' (emsteps0_state (map (apfst set) tpb) (snd (ubatch tpa ust)))"
proof -
  have db: "build_dbs (map fst tpa) = mk_dbs (map fst (map (apfst set) tpa))"
    by (simp add: build_dbs_mk_dbs comp_def)
  have "fst (ubatch tpa ust) @ emsteps0_stateless (map (apfst set) tpb) (snd (ubatch tpa ust)) =
      emsteps0_stateless (map (apfst set) (tpa @ tpb)) ust \<and>
    egood \<pi>' (emsteps0_state (map (apfst set) tpb) (snd (ubatch tpa ust)))"
  proof (cases "tpa = []")
    case True
    have R': "Rep_prefix \<pi>' = Rep_prefix \<pi> @ map (apfst set) tpb"
      using R True by simp
    show ?thesis
      using emgood_emsteps0[OF g[unfolded egood_def] R' wty fin] True by (simp add: ubatch_def egood_def)
  next
    case False
    note S = emgood_split[OF g[unfolded egood_def], of \<pi>' "map (apfst set) tpa" "map (apfst set) tpb"]
    show ?thesis
      using S R wty fin False by (simp add: ubatch_def egood_def db)
  qed
  then show "fst (ubatch tpa ust) @ emsteps0_stateless (map (apfst set) tpb) (snd (ubatch tpa ust)) =
      emsteps0_stateless (map (apfst set) (tpa @ tpb)) ust"
    and "egood \<pi>' (emsteps0_state (map (apfst set) tpb) (snd (ubatch tpa ust)))"
    by simp_all
qed

lemma egood_vrunb:
  assumes g: "egood \<pi> ust" and R: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ map (apfst set) (tpa @ tpb)"
    and wty: "wty_prefix (lsig_lookup S) \<pi>'" and fin: "pfinite \<pi>'"
  shows "fst (vrunb cf tpa ust) @ emsteps0_stateless (map (apfst set) tpb) (snd (vrunb cf tpa ust)) =
      emsteps0_stateless (map (apfst set) (tpa @ tpb)) ust"
    and "egood \<pi>' (emsteps0_state (map (apfst set) tpb) (snd (vrunb cf tpa ust)))"
proof -
  have "fst (vrunb cf tpa ust) @ emsteps0_stateless (map (apfst set) tpb) (snd (vrunb cf tpa ust)) =
      emsteps0_stateless (map (apfst set) (tpa @ tpb)) ust \<and>
    egood \<pi>' (emsteps0_state (map (apfst set) tpb) (snd (vrunb cf tpa ust)))"
  proof (cases "vc_batch cf")
    case True
    then show ?thesis
      using egood_ubatch[OF g R wty fin] by (simp add: vrunb_def)
  next
    case False
    have a: "fst (vrunb cf tpa ust) @ emsteps0_stateless (map (apfst set) tpb) (snd (vrunb cf tpa ust)) =
        emsteps0_stateless (map (apfst set) (tpa @ tpb)) ust"
      using False by (simp add: vrunb_def usteps_dmsteps0 usteps_state emsteps0_stateless_append)
    have b: "egood \<pi>' (emsteps0_state (map (apfst set) tpb) (snd (vrunb cf tpa ust)))"
      using False emgood_emsteps0[OF g[unfolded egood_def] R wty fin]
      by (simp add: vrunb_def usteps_state emsteps0_state_append egood_def)
    show ?thesis
      using a b ..
  qed
  then show "fst (vrunb cf tpa ust) @ emsteps0_stateless (map (apfst set) tpb) (snd (vrunb cf tpa ust)) =
      emsteps0_stateless (map (apfst set) (tpa @ tpb)) ust"
    and "egood \<pi>' (emsteps0_state (map (apfst set) tpb) (snd (vrunb cf tpa ust)))"
    by simp_all
qed

lemma usteps_mverdicts:
  assumes init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0))"
    and p: "prefix_of_items (sf pf) S None es = Some \<pi>"
    and p': "prefix_of_items (sf pf) S fin es' = Some \<pi>'"
    and R: "Rep_prefix \<pi>' = Rep_prefix \<pi> @ map (apfst set) tps"
    and g: "egood \<pi> ust"
  shows "flatten_verdicts (emsteps0_stateless (map (apfst set) tps) ust) =
    verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
proof -
  note M = emonitor_verdict_spec[OF init]
  note w = prefix_of_items_wty[OF p] and w' = prefix_of_items_wty[OF p']
  have R0: "Rep_prefix \<pi> = Rep_prefix pnil @ Rep_prefix \<pi>"
    by (simp add: pnil.rep_eq)
  have g0: "egood \<pi> (emsteps0_state (Rep_prefix \<pi>) ust0)"
    using emgood_emsteps0[OF egood_init[OF init, unfolded egood_def] R0 w] by (simp add: egood_def)
  have E: "emsteps0_stateless (map (apfst set) tps) ust =
      emsteps0_stateless (map (apfst set) tps) (emsteps0_state (Rep_prefix \<pi>) ust0)"
    by (rule emgood_emsteps0_eq[OF g[unfolded egood_def] g0[unfolded egood_def] R w'])
  have A: "flatten_verdicts (emsteps0_stateless (Rep_prefix \<pi>) ust0) = verdict_spec S typed_\<phi> \<pi>"
    using M[OF p] by (simp only: emonitor_Rep)
  have B: "flatten_verdicts (emsteps0_stateless (Rep_prefix \<pi> @ map (apfst set) tps) ust0) =
    verdict_spec S typed_\<phi> \<pi>'"
    using M[OF p'] by (simp only: emonitor_Rep R)
  show ?thesis
    unfolding E flatten_verdicts_dmsteps0_append A B ..
qed

subsection \<open>Preservation of the invariant\<close>

theorem wf_vstate_vinit:
  assumes init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, z)"
  shows "wf_vstate filt pf cf [] pnil z"
proof -
  obtain e ust n where z: "z = (e, ust, n)"
    by (metis prod_cases3)
  have init': "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust, 0))"
    using init vinit_Inr_state(2,3)[OF init[unfolded z]] by (simp add: z)
  have Z: "z = ((0, E_INIT, Some F_INIT, 0), (ust, last_ts pnil))"
    using vinit_Inr_state(2,3)[OF init[unfolded z]] by (simp add: z einit_def last_ts.rep_eq pnil.rep_eq)
  show ?thesis
    unfolding wf_vstate_def
    by (rule exI[of _ ust], rule exI[of _ 0], rule exI[of _ E_INIT], rule exI[of _ F_INIT], rule exI[of _ 0],
        rule exI[of _ ust], rule exI[of _ "[]"])
      (simp add: init' Z fstream_init_def abs_l0_def prefix_of_items_Nil egood_init[OF init'])
qed

text \<open>A chunk reports an error once the bytes read denote no prefix; otherwise it preserves the
  invariant and outputs exactly the verdicts the longer prefix adds.\<close>

theorem vfeed_chunk_online:
  assumes wf: "wf_vstate filt pf cf s \<pi> z" and step: "vfeed_chunk cf c z = (outs, z')"
  shows "stream_prefix (keep_spec filt \<phi> S) (sf pf) S (s @ Rep_bytes c) = None \<Longrightarrow> has_verror outs"
    and "stream_prefix (keep_spec filt \<phi> S) (sf pf) S (s @ Rep_bytes c) = Some \<pi>' \<Longrightarrow>
      \<not> has_verror outs \<and> \<pi> \<le> \<pi>' \<and> wf_vstate filt pf cf (s @ Rep_bytes c) \<pi>' z' \<and>
      flatten_verdicts (vverdicts outs) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
proof -
  obtain ust0 b l ps sp ust es where init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0))"
    and z: "z = ((b, l, Some ps, sp), (ust, last_ts \<pi>))" and w0: "wf0 l"
    and R: "fstream_run (keep_spec filt \<phi> S) s fstream_init = Some (es, abs_l0 l, map_fpstate Rep_bytes ps)"
    and p: "prefix_of_items (sf pf) S None es = Some \<pi>"
    and D: "egood \<pi> ust"
    using wf unfolding wf_vstate_def by blast
  note cf = vinit_Inr_state(1)[OF init]
  let ?K = "keep_spec filt \<phi> S" and ?k = "vkeep cf"
  have K: "sk ?k = ?K"
    by (simp add: cf sk_vkeep)
  have lk: "vc_lookup cf = lsig_lookup (vc_lsig cf)"
    by (simp add: cf)
  have pcf: "vc_pf cf = pf" "vc_lsig cf = S"
    by (simp_all add: cf)
  have p': "prefix_of_items (sf (vc_pf cf)) (vc_lsig cf) None es = Some \<pi>"
    using p by (simp add: pcf)
  obtain xs est where e: "efeed_chunk ?k c (b, l, Some ps, sp) = (xs, est)"
    by (cases "efeed_chunk ?k c (b, l, Some ps, sp)")
  obtain vs mst where v: "vitems cf xs (ust, last_ts \<pi>) = (vs, mst)"
    by (cases "vitems cf xs (ust, last_ts \<pi>)")
  have outs: "outs = vs" and z': "z' = (est, mst)"
    using step by (simp_all add: vfeed_chunk_def z e v)
  note C = efeed_chunk_correct[OF w0, where k = ?k and s = c and ps = ps and b = b and sp = sp, unfolded K e]
  have SP: "stream_prefix ?K (sf pf) S (s @ Rep_bytes c) =
    (case fstream_run ?K (Rep_bytes c) (abs_l0 l, map_fpstate Rep_bytes ps) of
      None \<Rightarrow> None
    | Some (es2, _) \<Rightarrow> prefix_of_items (sf pf) S None (es @ es2))"
    by (simp add: stream_prefix_def fstream_run_append R split: option.splits prod.splits)
  have main: "case stream_prefix ?K (sf pf) S (s @ Rep_bytes c) of
      None \<Rightarrow> has_verror outs
    | Some \<pi>' \<Rightarrow> \<not> has_verror outs \<and> \<pi> \<le> \<pi>' \<and> wf_vstate filt pf cf (s @ Rep_bytes c) \<pi>' z' \<and>
        flatten_verdicts (vverdicts outs) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
  proof (cases "fstream_run ?K (Rep_bytes c) (abs_l0 l, map_fpstate Rep_bytes ps)")
    case None
    with C have "has_err xs"
      by simp
    then show ?thesis
      using vitems_has_err[of xs cf "(ust, last_ts \<pi>)"] by (simp add: SP None outs v)
  next
    case (Some r)
    obtain es2 L' P' where r: "r = (es2, L', P')"
      by (cases r)
    with C Some obtain es2' l' ps' sp' where est: "est = (b + bytes_length c, l', Some ps', sp')"
      and oks: "oks xs = Some es2'" and a: "abs_items es2' = es2" and "abs_l0 l' = L'" and w0': "wf0 l'"
      and "map_fpstate Rep_bytes ps' = P'"
      by auto
    then have R': "fstream_run ?K (s @ Rep_bytes c) fstream_init =
      Some (es @ abs_items es2', abs_l0 l', map_fpstate Rep_bytes ps')"
      by (simp add: fstream_run_append R Some r)
    have SP': "stream_prefix ?K (sf pf) S (s @ Rep_bytes c) = prefix_of_items (sf pf) S None (es @ abs_items es2')"
      by (simp add: SP Some r a)
    note PA = prefix_of_items_append[OF lk p', of None es2', unfolded pcf]
    show ?thesis
    proof (cases "those (map (conv_item cf) es2')")
      case None
      then show ?thesis
        using vitems_from(1)[OF oks v] PA by (simp add: SP' outs)
    next
      case (Some tps)
      have fin: "tps @ fin_tps None = tps"
        by (simp add: fin_tps_def)
      show ?thesis
      proof (cases "sorted (last_ts \<pi> # map snd tps)")
        case False
        then have F: "\<not> sorted (last_ts \<pi> # map snd (map (apfst set) tps))"
          by simp
        have "prefix_of_items (sf pf) S None (es @ abs_items es2') = None"
          using PA by (simp only: Some option.case Let_def fin F if_False)
        then show ?thesis
          using vitems_from(2)[OF oks v Some] False by (auto simp: SP' outs)
      next
        case True
        let ?\<pi>' = "prefix_of_list (Rep_prefix \<pi> @ map (apfst set) tps)"
        have T: "sorted (last_ts \<pi> # map snd (map (apfst set) tps))"
          using True by simp
        have P': "prefix_of_items (sf pf) S None (es @ abs_items es2') = Some ?\<pi>'"
          using PA by (simp only: Some option.case Let_def T if_True fin)
        have Rep': "Rep_prefix ?\<pi>' = Rep_prefix \<pi> @ map (apfst set) tps"
          using True sorted_append_last_ts[of \<pi> "map (apfst set) tps"] sorted_Rep_prefix[of \<pi>]
          by (simp add: Rep_prefix_of_list)
        have ok: "\<not> has_verror vs"
          using vitems_from(2)[OF oks v Some] True by simp
        have vv: "vverdicts vs = fst (vrunb cf tps ust)"
          and mst: "mst = (snd (vrunb cf tps ust), last (last_ts \<pi> # map snd tps))"
          using vitems_from(3)[OF oks v Some ok] by auto
        note w' = prefix_of_items_wty[OF P']
        note U = egood_vrunb[where cf = cf and tpa = tps and tpb = "[]", OF D _ w', simplified, OF Rep']
        have D': "egood ?\<pi>' (snd (vrunb cf tps ust))"
          using U(2) by simp
        have mst': "mst = (snd (vrunb cf tps ust), last_ts ?\<pi>')"
          using mst last_ts_append[OF Rep'] by simp
        have wf': "wf_vstate filt pf cf (s @ Rep_bytes c) ?\<pi>' z'"
          unfolding wf_vstate_def
          by (rule exI[of _ ust0], rule exI[of _ "b + bytes_length c"], rule exI[of _ l'], rule exI[of _ ps'],
              rule exI[of _ sp'], rule exI[of _ "snd (vrunb cf tps ust)"], rule exI[of _ "es @ abs_items es2'"])
            (simp add: init z' est mst' w0' R' P' D')
        have V: "flatten_verdicts (vverdicts vs) = verdict_spec S typed_\<phi> ?\<pi>' - verdict_spec S typed_\<phi> \<pi>"
          using usteps_mverdicts[OF init p P' Rep' D] U(1) by (simp add: vv)
        show ?thesis
          using ok wf' V less_eq_prefix_append[OF Rep'] by (simp add: SP' P' outs)
      qed
    qed
  qed
  show "stream_prefix ?K (sf pf) S (s @ Rep_bytes c) = None \<Longrightarrow> has_verror outs"
    using main by simp
  show "stream_prefix ?K (sf pf) S (s @ Rep_bytes c) = Some \<pi>' \<Longrightarrow>
      \<not> has_verror outs \<and> \<pi> \<le> \<pi>' \<and> wf_vstate filt pf cf (s @ Rep_bytes c) \<pi>' z' \<and>
      flatten_verdicts (vverdicts outs) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
    using main by simp
qed

text \<open>The end of the input adds a last time point with no events at @{text t} if @{text "fin = Some t"}.\<close>

theorem vfinish_online:
  assumes wf: "wf_vstate filt pf cf s \<pi> z"
  shows "log_prefix (keep_spec filt \<phi> S) (sf pf) S fin s = None \<Longrightarrow> has_verror (vfinish cf fin z)"
    and "log_prefix (keep_spec filt \<phi> S) (sf pf) S fin s = Some \<pi>' \<Longrightarrow>
      \<not> has_verror (vfinish cf fin z) \<and> \<pi> \<le> \<pi>' \<and>
      flatten_verdicts (vverdicts (vfinish cf fin z)) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
proof -
  obtain ust0 b l ps sp ust es where init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0))"
    and z: "z = ((b, l, Some ps, sp), (ust, last_ts \<pi>))" and w0: "wf0 l"
    and R: "fstream_run (keep_spec filt \<phi> S) s fstream_init = Some (es, abs_l0 l, map_fpstate Rep_bytes ps)"
    and p: "prefix_of_items (sf pf) S None es = Some \<pi>"
    and D: "egood \<pi> ust"
    using wf unfolding wf_vstate_def by blast
  note cf = vinit_Inr_state(1)[OF init]
  let ?K = "keep_spec filt \<phi> S" and ?k = "vkeep cf"
  let ?xs = "efinish ?k (b, l, Some ps, sp)"
  have K: "sk ?k = ?K"
    by (simp add: cf sk_vkeep)
  have lk: "vc_lookup cf = lsig_lookup (vc_lsig cf)"
    by (simp add: cf)
  have pcf: "vc_pf cf = pf" "vc_lsig cf = S"
    by (simp_all add: cf)
  have p': "prefix_of_items (sf (vc_pf cf)) (vc_lsig cf) None es = Some \<pi>"
    using p by (simp add: pcf)
  obtain vs mst where v: "vitems cf ?xs (ust, last_ts \<pi>) = (vs, mst)"
    by (cases "vitems cf ?xs (ust, last_ts \<pi>)")
  define V where "V = vs @ (case fin of None \<Rightarrow> [] | Some t \<Rightarrow> [fst (vtp b [] t mst)])"
  have fz: "vfinish cf fin z = V"
    by (simp add: vfinish_def z v V_def split: option.splits)
  note C = efinish_correct[OF w0, where k = ?k and ps = ps and b = b and sp = sp, unfolded K]
  have LP: "log_prefix ?K (sf pf) S fin s =
    (case fstream_finish ?K (abs_l0 l, map_fpstate Rep_bytes ps) of
      None \<Rightarrow> None
    | Some es2 \<Rightarrow> prefix_of_items (sf pf) S fin (es @ es2))"
    by (simp add: log_prefix_fparse_log fparse_log_def R split: option.splits)
  have main: "case log_prefix ?K (sf pf) S fin s of
      None \<Rightarrow> has_verror V
    | Some \<pi>' \<Rightarrow> \<not> has_verror V \<and> \<pi> \<le> \<pi>' \<and>
        flatten_verdicts (vverdicts V) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
  proof (cases "fstream_finish ?K (abs_l0 l, map_fpstate Rep_bytes ps)")
    case None
    with C have "has_err ?xs"
      by simp
    then show ?thesis
      using vitems_has_err[of ?xs cf "(ust, last_ts \<pi>)"] by (simp add: LP None v V_def)
  next
    case (Some es2)
    with C obtain es2' where oks: "oks ?xs = Some es2'" and a: "abs_items es2' = es2"
      by auto
    have LP': "log_prefix ?K (sf pf) S fin s = prefix_of_items (sf pf) S fin (es @ abs_items es2')"
      by (simp add: LP Some a)
    note PA = prefix_of_items_append[OF lk p', of fin es2', unfolded pcf]
    note VF = vitems_fin[OF oks v, where fin = fin and pos = b, folded V_def]
    show ?thesis
    proof (cases "those (map (conv_item cf) es2')")
      case None
      then show ?thesis
        using VF(1) PA by (simp add: LP')
    next
      case (Some tps)
      let ?\<delta> = "map (apfst set) (tps @ fin_tps fin)"
      show ?thesis
      proof (cases "sorted (last_ts \<pi> # map snd ?\<delta>)")
        case False
        have "prefix_of_items (sf pf) S fin (es @ abs_items es2') = None"
          using PA by (simp only: Some option.case Let_def False if_False)
        then show ?thesis
          using VF(2)[OF Some] False by (auto simp: LP')
      next
        case True
        let ?\<pi>' = "prefix_of_list (Rep_prefix \<pi> @ ?\<delta>)"
        have P': "prefix_of_items (sf pf) S fin (es @ abs_items es2') = Some ?\<pi>'"
          using PA by (simp only: Some option.case Let_def True if_True)
        have Rep': "Rep_prefix ?\<pi>' = Rep_prefix \<pi> @ ?\<delta>"
          using True sorted_append_last_ts[of \<pi> ?\<delta>] sorted_Rep_prefix[of \<pi>]
          by (simp add: Rep_prefix_of_list)
        have ok: "\<not> has_verror V"
          using VF(2)[OF Some] True by simp
        note w' = prefix_of_items_wty[OF P']
        note U = egood_vrunb[where cf = cf and tpa = tps and tpb = "fin_tps fin", OF D Rep' w']
        have F1: "emsteps0_stateless (map (apfst set) (fin_tps fin)) (snd (vrunb cf tps ust)) =
            (case fin of None \<Rightarrow> [] | Some t \<Rightarrow> fst (emstep (build_db [], t) (snd (vrunb cf tps ust))))"
          by (simp add: fin_tps_def build_db_mk_db split: option.splits prod.splits)
        have vv: "vverdicts V = emsteps0_stateless (map (apfst set) (tps @ fin_tps fin)) ust"
          using VF(3)[OF Some ok] U(1) F1 by simp
        have "flatten_verdicts (vverdicts V) = verdict_spec S typed_\<phi> ?\<pi>' - verdict_spec S typed_\<phi> \<pi>"
          using usteps_mverdicts[OF init p P' Rep' D] by (simp add: vv)
        then show ?thesis
          using ok less_eq_prefix_append[OF Rep'] by (simp add: LP' P')
      qed
    qed
  qed
  show "log_prefix ?K (sf pf) S fin s = None \<Longrightarrow> has_verror (vfinish cf fin z)"
    using main by (simp add: fz)
  show "log_prefix ?K (sf pf) S fin s = Some \<pi>' \<Longrightarrow>
      \<not> has_verror (vfinish cf fin z) \<and> \<pi> \<le> \<pi>' \<and>
      flatten_verdicts (vverdicts (vfinish cf fin z)) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
    using main by (simp add: fz)
qed

subsection \<open>Several chunks\<close>

lemma wf_vstate_stream_prefix:
  "wf_vstate filt pf cf s \<pi> z \<Longrightarrow> stream_prefix (keep_spec filt \<phi> S) (sf pf) S s = Some \<pi>"
  by (auto simp: wf_vstate_def stream_prefix_def)

lemma wf_vstate_verdict_spec_mono:
  assumes "wf_vstate filt pf cf s \<pi> z" and "wf_vstate filt pf cf s' \<pi>' z'" and "\<pi> \<le> \<pi>'"
  shows "verdict_spec S typed_\<phi> \<pi> \<subseteq> verdict_spec S typed_\<phi> \<pi>'"
proof -
  from assms(1) obtain ust0 es where init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0))"
    and p: "prefix_of_items (sf pf) S None es = Some \<pi>"
    unfolding wf_vstate_def by blast
  from assms(2) obtain ust0' es' where init': "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0', 0))"
    and p': "prefix_of_items (sf pf) S None es' = Some \<pi>'"
    unfolding wf_vstate_def by blast
  from init init' have "ust0' = ust0"
    by simp
  with verdict_spec_mono_items[OF init p _ assms(3)] p' show ?thesis
    by blast
qed

theorem vfeed_chunks_online_step:
  assumes "wf_vstate filt pf cf s \<pi> z" and "vfeed_chunks cf cs z = (outs, z')"
    and "stream_prefix (keep_spec filt \<phi> S) (sf pf) S (s @ concat (map Rep_bytes cs)) = Some \<pi>'"
  shows "\<not> has_verror outs \<and> \<pi> \<le> \<pi>' \<and> wf_vstate filt pf cf (s @ concat (map Rep_bytes cs)) \<pi>' z' \<and>
    flatten_verdicts (vverdicts outs) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
  using assms
proof (induction cs arbitrary: s \<pi> z outs)
  case Nil
  then have "\<pi>' = \<pi>" and "outs = []" and "z' = z"
    using wf_vstate_stream_prefix[OF Nil.prems(1)] by simp_all
  with Nil.prems(1) show ?case
    by (simp add: flatten_verdicts_def)
next
  case (Cons c cs)
  obtain outs1 z1 where s1: "vfeed_chunk cf c z = (outs1, z1)"
    by (cases "vfeed_chunk cf c z")
  obtain outs2 where s2: "vfeed_chunks cf cs z1 = (outs2, z')" and outs: "outs = outs1 @ outs2"
    using Cons.prems(2) s1 by (auto split: prod.splits)
  have "stream_prefix (keep_spec filt \<phi> S) (sf pf) S ((s @ Rep_bytes c) @ concat (map Rep_bytes cs)) = Some \<pi>'"
    using Cons.prems(3) by simp
  then obtain \<pi>1 where sp1: "stream_prefix (keep_spec filt \<phi> S) (sf pf) S (s @ Rep_bytes c) = Some \<pi>1"
    using stream_prefix_append_Some by blast
  note O1 = vfeed_chunk_online(2)[OF Cons.prems(1) s1 sp1]
  have O2: "\<not> has_verror outs2 \<and> \<pi>1 \<le> \<pi>' \<and> wf_vstate filt pf cf ((s @ Rep_bytes c) @ concat (map Rep_bytes cs)) \<pi>' z' \<and>
    flatten_verdicts (vverdicts outs2) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>1"
    by (rule Cons.IH) (use O1 s2 Cons.prems(3) in simp_all)
  have m1: "verdict_spec S typed_\<phi> \<pi> \<subseteq> verdict_spec S typed_\<phi> \<pi>1"
    using wf_vstate_verdict_spec_mono[OF Cons.prems(1)] O1 by blast
  have m2: "verdict_spec S typed_\<phi> \<pi>1 \<subseteq> verdict_spec S typed_\<phi> \<pi>'"
    using wf_vstate_verdict_spec_mono O1 O2 by blast
  have V: "flatten_verdicts (vverdicts outs) =
    flatten_verdicts (vverdicts outs1) \<union> flatten_verdicts (vverdicts outs2)"
    by (simp add: outs)
  have F1: "flatten_verdicts (vverdicts outs1) = verdict_spec S typed_\<phi> \<pi>1 - verdict_spec S typed_\<phi> \<pi>"
    using O1 by blast
  have F2: "flatten_verdicts (vverdicts outs2) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>1"
    using O2 by blast
  have "\<not> has_verror outs"
    using O1 O2 by (simp add: outs)
  moreover have "\<pi> \<le> \<pi>'"
    using O1 O2 by (blast intro: order.trans)
  moreover have "wf_vstate filt pf cf (s @ concat (map Rep_bytes (c # cs))) \<pi>' z'"
    using O2 by simp
  moreover have "flatten_verdicts (vverdicts outs) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
    unfolding V F1 F2 using m1 m2 by blast
  ultimately show ?case
    by blast
qed

theorem vfeed_chunks_online_error:
  assumes "wf_vstate filt pf cf s \<pi> z" and "vfeed_chunks cf cs z = (outs, z')"
    and "stream_prefix (keep_spec filt \<phi> S) (sf pf) S (s @ concat (map Rep_bytes cs)) = None"
  shows "has_verror outs"
  using assms
proof (induction cs arbitrary: s \<pi> z outs)
  case Nil
  then show ?case
    using wf_vstate_stream_prefix[OF Nil.prems(1)] by simp
next
  case (Cons c cs)
  obtain outs1 z1 where s1: "vfeed_chunk cf c z = (outs1, z1)"
    by (cases "vfeed_chunk cf c z")
  obtain outs2 where s2: "vfeed_chunks cf cs z1 = (outs2, z')" and outs: "outs = outs1 @ outs2"
    using Cons.prems(2) s1 by (auto split: prod.splits)
  show ?case
  proof (cases "stream_prefix (keep_spec filt \<phi> S) (sf pf) S (s @ Rep_bytes c)")
    case None
    then show ?thesis
      using vfeed_chunk_online(1)[OF Cons.prems(1) s1] by (simp add: outs)
  next
    case (Some \<pi>1)
    note O1 = vfeed_chunk_online(2)[OF Cons.prems(1) s1 Some]
    have "has_verror outs2"
      by (rule Cons.IH[where s = "s @ Rep_bytes c" and \<pi> = \<pi>1]) (use O1 s2 Cons.prems(3) in simp_all)
    then show ?thesis
      by (simp add: outs)
  qed
qed

subsection \<open>Events skipped by the parser\<close>

text \<open>If @{text filt}, the parser skips the events of declared predicates that do not occur in the
  formula; the verdicts do not depend on them.\<close>

lemma verdict_spec_filter:
  assumes "prefix_of_items (sf pf) S fin es = Some \<rho>"
  shows "verdict_spec S typed_\<phi> (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<rho>) = verdict_spec S typed_\<phi> \<rho>"
proof -
  let ?E = "{e. keep_spec filt \<phi> S (Rep_string8 (fst e))}"
  have E: "Safety.matches v (Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>) e \<Longrightarrow> e \<in> ?E" for v e
    using matches_preds[of v "Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>" e]
    by (force simp: keep_spec_def Rep_string8_inverse)
  show ?thesis
    by (rule verdict_spec_restrict[OF prefix_of_items_wty(1)[OF assms] E])
qed

lemma online_log_transfer:
  assumes wf: "wf_vstate filt pf cf s \<pi>0 z"
    and p: "stream_prefix (\<lambda>_. True) (sf pf) S s = Some \<pi>"
    and p': "prefix_of_items (sf pf) S fin es' = Some \<pi>'"
  shows "\<pi>0 = pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<pi>"
    and "verdict_spec S typed_\<phi> (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<pi>') - verdict_spec S typed_\<phi> \<pi>0 = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
proof -
  have f: "stream_prefix (keep_spec filt \<phi> S) (sf pf) S s = Some (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<pi>)"
    by (rule stream_prefix_filter[OF p])
  show \<pi>0: "\<pi>0 = pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<pi>"
    using wf_vstate_stream_prefix[OF wf] f by simp
  obtain es where e: "prefix_of_items (sf pf) S None es = Some \<pi>"
    using stream_prefix_items[OF p] by blast
  show "verdict_spec S typed_\<phi> (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<pi>') - verdict_spec S typed_\<phi> \<pi>0 = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
    unfolding \<pi>0 verdict_spec_filter[OF e] verdict_spec_filter[OF p'] ..
qed

theorem vfeed_chunk_online_log:
  assumes wf: "wf_vstate filt pf cf s \<pi>0 z" and step: "vfeed_chunk cf c z = (outs, z')"
    and p: "stream_prefix (\<lambda>_. True) (sf pf) S s = Some \<pi>"
    and p': "stream_prefix (\<lambda>_. True) (sf pf) S (s @ Rep_bytes c) = Some \<pi>'"
  shows "\<not> has_verror outs" and "\<pi> \<le> \<pi>'"
    and "wf_vstate filt pf cf (s @ Rep_bytes c) (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<pi>') z'"
    and "flatten_verdicts (vverdicts outs) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
proof -
  note O = vfeed_chunk_online(2)[OF wf step stream_prefix_filter[OF p']]
  obtain es' where "prefix_of_items (sf pf) S None es' = Some \<pi>'"
    using stream_prefix_items[OF p'] by blast
  note T = online_log_transfer(2)[OF wf p this]
  show "\<not> has_verror outs" and "wf_vstate filt pf cf (s @ Rep_bytes c) (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<pi>') z'"
    and "flatten_verdicts (vverdicts outs) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
    using O unfolding T by blast+
  show "\<pi> \<le> \<pi>'"
    by (rule stream_prefix_mono[OF p p'])
qed

theorem vfinish_online_log:
  assumes wf: "wf_vstate filt pf cf s \<pi>0 z"
    and p: "stream_prefix (\<lambda>_. True) (sf pf) S s = Some \<pi>"
    and p': "log_prefix (\<lambda>_. True) (sf pf) S fin s = Some \<pi>'"
  shows "\<not> has_verror (vfinish cf fin z)"
    and "flatten_verdicts (vverdicts (vfinish cf fin z)) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
proof -
  note O = vfinish_online(2)[OF wf log_prefix_filter[OF p']]
  obtain es' where "prefix_of_items (sf pf) S fin es' = Some \<pi>'"
    using log_prefix_items[OF p'] by blast
  note T = online_log_transfer(2)[OF wf p this]
  show "\<not> has_verror (vfinish cf fin z)"
    and "flatten_verdicts (vverdicts (vfinish cf fin z)) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
    using O unfolding T by blast+
qed

theorem vfeed_chunks_online_log:
  assumes wf: "wf_vstate filt pf cf s \<pi>0 z" and steps: "vfeed_chunks cf cs z = (outs, z')"
    and p: "stream_prefix (\<lambda>_. True) (sf pf) S s = Some \<pi>"
    and p': "stream_prefix (\<lambda>_. True) (sf pf) S (s @ concat (map Rep_bytes cs)) = Some \<pi>'"
  shows "\<not> has_verror outs" and "\<pi> \<le> \<pi>'"
    and "wf_vstate filt pf cf (s @ concat (map Rep_bytes cs)) (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<pi>') z'"
    and "flatten_verdicts (vverdicts outs) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
proof -
  note O = vfeed_chunks_online_step[OF wf steps stream_prefix_filter[OF p']]
  obtain es' where "prefix_of_items (sf pf) S None es' = Some \<pi>'"
    using stream_prefix_items[OF p'] by blast
  note T = online_log_transfer(2)[OF wf p this]
  show "\<not> has_verror outs" and "wf_vstate filt pf cf (s @ concat (map Rep_bytes cs)) (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<pi>') z'"
    and "flatten_verdicts (vverdicts outs) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>"
    using O unfolding T by blast+
  show "\<pi> \<le> \<pi>'"
    by (rule stream_prefix_mono[OF p p'])
qed

subsection \<open>Whole input from the initial state\<close>

lemma verdict_spec_pnil:
  assumes "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0))"
  shows "verdict_spec S typed_\<phi> pnil = {}"
  using emonitor_verdict_spec[OF assms prefix_of_items_Nil] by (simp add: emonitor_Rep pnil.rep_eq flatten_verdicts_def)

theorem vfeed_chunks_online:
  fixes ss
  assumes init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, z)"
  defines "L \<equiv> Option.bind (fstream_run (keep_spec filt \<phi> S) (concat (map Rep_bytes ss)) fstream_init)
      (\<lambda>(es, _). prefix_of_items (sf pf) S None es)"
  shows "\<not> has_verror (fst (vfeed_chunks cf ss z)) \<longleftrightarrow> L \<noteq> None"
    and "L = Some \<pi> \<Longrightarrow> flatten_verdicts (vverdicts (fst (vfeed_chunks cf ss z))) = verdict_spec S typed_\<phi> \<pi>"
proof -
  note wf = wf_vstate_vinit[OF init]
  then obtain ust0 where init': "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0))"
    unfolding wf_vstate_def by blast
  obtain outs z' where v: "vfeed_chunks cf ss z = (outs, z')"
    by (cases "vfeed_chunks cf ss z")
  have L: "L = stream_prefix (keep_spec filt \<phi> S) (sf pf) S ([] @ concat (map Rep_bytes ss))"
    by (simp add: L_def stream_prefix_def)
  show "\<not> has_verror (fst (vfeed_chunks cf ss z)) \<longleftrightarrow> L \<noteq> None"
    using vfeed_chunks_online_step[OF wf v] vfeed_chunks_online_error[OF wf v] by (cases L) (auto simp: L v)
  show "L = Some \<pi> \<Longrightarrow> flatten_verdicts (vverdicts (fst (vfeed_chunks cf ss z))) = verdict_spec S typed_\<phi> \<pi>"
    using vfeed_chunks_online_step[OF wf v] unfolding verdict_spec_pnil[OF init'] by (simp add: L v)
qed

text \<open>The monitor reports no error exactly on a log whose kept events denote a prefix, and then
  outputs the verdicts the specification prescribes for that prefix.\<close>

theorem vrun_filtered:
  fixes fin ss
  assumes init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, z)"
  defines "L \<equiv> log_prefix (keep_spec filt \<phi> S) (sf pf) S fin (concat (map Rep_bytes ss))"
  shows "\<not> has_verror (vrun cf fin z ss) \<longleftrightarrow> L \<noteq> None"
    and "L = Some \<pi> \<Longrightarrow> flatten_verdicts (vverdicts (vrun cf fin z ss)) = verdict_spec S typed_\<phi> \<pi>"
proof -
  let ?s = "concat (map Rep_bytes ss)" and ?K = "keep_spec filt \<phi> S"
  note wf = wf_vstate_vinit[OF init]
  then obtain ust0 where init': "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, (einit, ust0, 0))"
    unfolding wf_vstate_def by blast
  obtain outs z' where v: "vfeed_chunks cf ss z = (outs, z')"
    by (cases "vfeed_chunks cf ss z")
  have r: "vrun cf fin z ss = outs @ vfinish cf fin z'"
    by (simp add: vrun_def v)
  have V: "flatten_verdicts (vverdicts (vrun cf fin z ss)) =
    flatten_verdicts (vverdicts outs) \<union> flatten_verdicts (vverdicts (vfinish cf fin z'))"
    by (simp add: r)
  have main: "(\<not> has_verror (vrun cf fin z ss) \<longleftrightarrow> L \<noteq> None) \<and>
    (L = Some \<pi> \<longrightarrow> flatten_verdicts (vverdicts (vrun cf fin z ss)) = verdict_spec S typed_\<phi> \<pi>)"
  proof (cases "stream_prefix ?K (sf pf) S ([] @ ?s)")
    case None
    then have "L = None"
      using log_prefix_stream_prefix[of ?K "sf pf" S fin ?s] by (cases L) (auto simp: L_def)
    then show ?thesis
      using vfeed_chunks_online_error[OF wf v None] by (simp add: r)
  next
    case (Some \<pi>1)
    note O = vfeed_chunks_online_step[OF wf v Some]
    show ?thesis
    proof (cases L)
      case None
      then show ?thesis
        using vfinish_online(1)[of filt pf cf ?s \<pi>1 z' fin] O by (simp add: r L_def)
    next
      case (Some \<pi>')
      note F = vfinish_online(2)[of filt pf cf ?s \<pi>1 z' fin \<pi>'] 
      have F': "\<not> has_verror (vfinish cf fin z') \<and> \<pi>1 \<le> \<pi>' \<and>
          flatten_verdicts (vverdicts (vfinish cf fin z')) = verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>1"
        using F O Some by (simp add: L_def)
      obtain es1 where e1: "prefix_of_items (sf pf) S None es1 = Some \<pi>1"
        using stream_prefix_items[of ?K "sf pf" S ?s \<pi>1] \<open>stream_prefix ?K (sf pf) S ([] @ ?s) = Some \<pi>1\<close> by auto
      obtain es' where e': "prefix_of_items (sf pf) S fin es' = Some \<pi>'"
        using log_prefix_items[of ?K "sf pf" S fin ?s \<pi>'] Some by (auto simp: L_def)
      have m: "verdict_spec S typed_\<phi> \<pi>1 \<subseteq> verdict_spec S typed_\<phi> \<pi>'"
        using verdict_spec_mono_items[OF init' e1 e'] F' by blast
      show ?thesis
        using O F' m Some unfolding V verdict_spec_pnil[OF init'] by (auto simp: r)
    qed
  qed
  then show "\<not> has_verror (vrun cf fin z ss) \<longleftrightarrow> L \<noteq> None"
    and "L = Some \<pi> \<Longrightarrow> flatten_verdicts (vverdicts (vrun cf fin z ss)) = verdict_spec S typed_\<phi> \<pi>"
    by blast+
qed

theorem vrun_log:
  assumes init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, z)"
    and log: "log_prefix (\<lambda>_. True) (sf pf) S fin (concat (map Rep_bytes ss)) = Some \<pi>"
  shows "\<not> has_verror (vrun cf fin z ss)"
    and "flatten_verdicts (vverdicts (vrun cf fin z ss)) = verdict_spec S typed_\<phi> \<pi>"
proof -
  note L = log_prefix_filter[OF log]
  then show "\<not> has_verror (vrun cf fin z ss)"
    using vrun_filtered(1)[OF init] by simp
  obtain es where e: "prefix_of_items (sf pf) S fin es = Some \<pi>"
    using log_prefix_items[OF log] by blast
  show "flatten_verdicts (vverdicts (vrun cf fin z ss)) = verdict_spec S typed_\<phi> \<pi>"
    using vrun_filtered(2)[OF init L] unfolding verdict_spec_filter[OF e] .
qed

corollary vfeed_chunks_log:
  assumes init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, z)"
    and log: "log_lang (concat (map Rep_bytes ss) @ s') es'"
    and ok: "\<not> has_verror (fst (vfeed_chunks cf ss z))"
  obtains es es'' \<pi> where "es' = es @ es''"
    and "prefix_of_items (sf pf) S None (map (filter_item (keep_spec filt \<phi> S)) es) = Some \<pi>"
    and "flatten_verdicts (vverdicts (fst (vfeed_chunks cf ss z))) = verdict_spec S typed_\<phi> \<pi>"
proof -
  let ?s = "concat (map Rep_bytes ss)" and ?K = "keep_spec filt \<phi> S"
  have "Option.bind (fstream_run ?K ?s fstream_init) (\<lambda>(es, _). prefix_of_items (sf pf) S None es) \<noteq> None"
    using vfeed_chunks_online(1)[OF init, of ss] ok by simp
  then obtain es1 l1 p1 \<pi> where f: "fstream_run ?K ?s fstream_init = Some (es1, l1, p1)"
    and p: "prefix_of_items (sf pf) S None es1 = Some \<pi>"
    by (cases "fstream_run ?K ?s fstream_init") auto
  from f obtain es st where r: "stream_run ?s stream_init = Some (es, st)"
    and es1: "es1 = map (filter_item ?K) es"
    unfolding fstream_run_init by (cases "stream_run ?s stream_init") (auto split: prod.splits)
  obtain es'' where "es' = es @ es''"
    using stream_run_prefix[OF r log] .
  moreover have "flatten_verdicts (vverdicts (fst (vfeed_chunks cf ss z))) = verdict_spec S typed_\<phi> \<pi>"
    using vfeed_chunks_online(2)[OF init, of ss \<pi>] f p by simp
  ultimately show ?thesis
    using that p es1 by blast
qed

text \<open>The verdicts of a log's entries are output as soon as the next item begins.\<close>

corollary vfeed_chunks_prompt:
  assumes init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, z)"
    and "Glex s ts" "G_parser ts es" "c = CHR ''@'' \<or> c = CHR ''>''"
    and "concat (map Rep_bytes ss) = s @ [c]"
    and p: "prefix_of_items (sf pf) S None es = Some \<pi>"
  shows "\<not> has_verror (fst (vfeed_chunks cf ss z))"
    and "flatten_verdicts (vverdicts (fst (vfeed_chunks cf ss z))) = verdict_spec S typed_\<phi> \<pi>"
proof -
  obtain P where "fstream_run (keep_spec filt \<phi> S) (s @ [c]) fstream_init =
    Some (map (filter_item (keep_spec filt \<phi> S)) es, L_INIT, P)"
    using fstream_run_prompt[OF assms(2-4)] .
  then have L: "Option.bind (fstream_run (keep_spec filt \<phi> S) (concat (map Rep_bytes ss)) fstream_init)
      (\<lambda>(es, _). prefix_of_items (sf pf) S None es) = Some (pmap_\<Gamma> (\<lambda>D. D \<inter> {e. keep_spec filt \<phi> S (Rep_string8 (fst e))}) \<pi>)"
    by (simp add: assms(5) prefix_of_items_filter[OF p])
  then show "\<not> has_verror (fst (vfeed_chunks cf ss z))"
    using vfeed_chunks_online(1)[OF init] by simp
  show "flatten_verdicts (vverdicts (fst (vfeed_chunks cf ss z))) = verdict_spec S typed_\<phi> \<pi>"
    using vfeed_chunks_online(2)[OF init L] unfolding verdict_spec_filter[OF p] .
qed

end

end

subsection \<open>Order of the verdicts\<close>

text \<open>Whatever the input, the time points of the verdicts output strictly increase: each time point
  is output at most once, in order.  The outputs between two states lie between the states' next
  time points.\<close>

definition vordered :: "nat \<Rightarrow> vout list \<Rightarrow> nat \<Rightarrow> bool" where
  "vordered a outs b \<longleftrightarrow> a \<le> b \<and> sorted_wrt (<) (map fst (vverdicts outs)) \<and>
     (\<forall>k \<in> fst ` set (vverdicts outs). a \<le> k \<and> k < b)"

lemma vordered_Nil[simp]: "vordered a [] a"
  by (simp add: vordered_def)

lemma vordered_error[simp]: "vordered a [VO_ERROR pos e] a"
  by (simp add: vordered_def)

lemma vordered_append: "vordered a xs b \<Longrightarrow> vordered b ys c \<Longrightarrow> vordered a (xs @ ys) c"
  by (fastforce simp: vordered_def sorted_wrt_append)

lemma emstepn_ordered:
  assumes "emstepn dbts ds = (vs, ds')"
  shows "vordered (emstate_i ds) [VO_VERDICTS vs] (emstate_i ds')"
proof -
  obtain xs m where d: "ieval [] (emstate_j ds + length (snd dbts)) (snd dbts) (demb (fst dbts)) (emstate_m ds) = (xs, m)"
    by fastforce
  obtain i' tq vs' where a: "eannotate (emstate_i ds) (emstate_t ds @@ snd dbts) (map iset xs) [] = (i', tq, vs')"
    by (metis prod.exhaust)
  have "fst (emstepn dbts ds) = vs'" "emstate_i (snd (emstepn dbts ds)) = i'"
    using d a by (simp_all add: emstepn_def)
  then have vs: "vs = vs'" and i': "emstate_i ds' = i'"
    by (simp_all add: assms)
  show ?thesis
    using eannotate_eq[OF a] by (auto simp: vordered_def vs i' List.in_set_indexed_from_eq)
qed

lemma emstep_ordered:
  assumes "emstep tdb ds = (vs, ds')"
  shows "vordered (emstate_i ds) [VO_VERDICTS vs] (emstate_i ds')"
  using emstepn_ordered assms by (simp add: emstep_emstepn)

lemma vtp_ordered: "vtp sp xs t z = (out, z') \<Longrightarrow> vordered (emstate_i (fst z)) [out] (emstate_i (fst z'))"
  by (auto simp: vtp_def emstep_ordered split: if_splits prod.splits)

lemma vflush_ordered: "vflush tps z = (os, z') \<Longrightarrow> vordered (emstate_i (fst z)) os (emstate_i (fst z'))"
  by (auto simp: vflush_def emstepn_ordered split: if_splits prod.splits)

lemma vitemsb_ordered: "vitemsb cf xs z pend [] = (outs, z') \<Longrightarrow> vordered (emstate_i (fst z)) outs (emstate_i (fst z'))"
proof (induction xs arbitrary: z pend outs z')
  case Nil
  then show ?case
    by (auto split: prod.splits dest: vflush_ordered)
next
  case (Cons x xs)
  show ?case
  proof (cases "vconv cf x (snd z)")
    case (Inl v)
    obtain os z1 where f: "vflush (rev pend) z = (os, z1)" by (rule prod.exhaust)
    obtain outs2 where r: "vitemsb cf xs z1 [] [] = (outs2, z')" and outs: "outs = os @ [v] @ outs2"
      using Cons.prems vitemsb_acc[of cf xs z1 "[]" "v # rev os"] by (auto simp: Inl f split: prod.splits)
    obtain pos e where ve: "v = VO_ERROR pos e"
      using vconv_Inl[OF Inl] by blast
    show ?thesis
      unfolding outs
      by (rule vordered_append[OF vflush_ordered[OF f] vordered_append[OF _ Cons.IH[OF r]]]) (simp add: ve)
  next
    case (Inr tp)
    show ?thesis
    proof (cases "vc_batch cf")
      case True
      then show ?thesis
        using Cons.IH[of "(fst z, snd tp)" "tp # pend" outs z'] Cons.prems Inr by simp
    next
      case False
      obtain os z1 where f: "vflush (rev pend @ [tp]) (fst z, snd tp) = (os, z1)" by (rule prod.exhaust)
      obtain outs2 where r: "vitemsb cf xs z1 [] [] = (outs2, z')" and outs: "outs = os @ outs2"
        using Cons.prems vitemsb_acc[of cf xs z1 "[]" "rev os"] False by (auto simp: Inr f split: prod.splits)
      show ?thesis
        unfolding outs using vordered_append[OF vflush_ordered[OF f] Cons.IH[OF r]] by simp
    qed
  qed
qed

lemma vitems_ordered: "vitems cf xs z = (outs, z') \<Longrightarrow> vordered (emstate_i (fst z)) outs (emstate_i (fst z'))"
  unfolding vitems_def by (rule vitemsb_ordered)

lemma vfeed_chunk_ordered:
  "vfeed_chunk cf s z = (outs, z') \<Longrightarrow> vordered (emstate_i (fst (snd z))) outs (emstate_i (fst (snd z')))"
  by (auto simp: vfeed_chunk_def split: prod.splits dest: vitems_ordered)

lemma vfeed_chunks_ordered:
  "vfeed_chunks cf ss z = (outs, z') \<Longrightarrow> vordered (emstate_i (fst (snd z))) outs (emstate_i (fst (snd z')))"
proof (induction cf ss z arbitrary: outs z' rule: vfeed_chunks.induct)
  case (2 cf s ss z)
  obtain vs1 z1 where s1: "vfeed_chunk cf s z = (vs1, z1)"
    by (metis prod.exhaust)
  obtain vs2 where s2: "vfeed_chunks cf ss z1 = (vs2, z')" and outs: "outs = vs1 @ vs2"
    using "2.prems" s1 by (auto split: prod.splits)
  show ?case
    unfolding outs by (rule vordered_append[OF vfeed_chunk_ordered[OF s1] "2.IH"[OF s1[symmetric] s2]])
qed simp

lemma vfinish_ordered: "\<exists>b. vordered (emstate_i (fst (snd z))) (vfinish cf fin z) b"
proof -
  obtain vs mst where v: "vitems cf (efinish (vkeep cf) (fst z)) (snd z) = (vs, mst)"
    by (metis prod.exhaust)
  note o = vitems_ordered[OF v]
  show ?thesis
  proof (cases fin)
    case None
    with o show ?thesis
      by (auto simp: vfinish_def v)
  next
    case (Some t)
    obtain out z' where t: "vtp (fst (fst z)) [] t mst = (out, z')"
      by (metis prod.exhaust)
    show ?thesis
      using vordered_append[OF o vtp_ordered[OF t]] by (auto simp: vfinish_def v Some t)
  qed
qed

theorem vrun_increasing: "sorted_wrt (<) (map fst (vverdicts (vrun cf fin z ss)))"
proof -
  obtain outs z' where v: "vfeed_chunks cf ss z = (outs, z')"
    by (metis prod.exhaust)
  obtain b where "vordered (emstate_i (fst (snd z'))) (vfinish cf fin z') b"
    using vfinish_ordered by blast
  from vordered_append[OF vfeed_chunks_ordered[OF v] this] show ?thesis
    by (simp add: vrun_def v vordered_def)
qed

corollary vfeed_chunks_increasing: "sorted_wrt (<) (map fst (vverdicts (fst (vfeed_chunks cf ss z))))"
  using vfeed_chunks_ordered[of cf ss z] by (cases "vfeed_chunks cf ss z") (simp add: vordered_def)

(*<*)
end
(*>*)
