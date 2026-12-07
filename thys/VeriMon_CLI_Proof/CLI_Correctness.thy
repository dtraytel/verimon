(*<*)
theory CLI_Correctness
  imports "VeriMon_CLI.CLI" "Monitor_Exec_Proof.Log_Monitor_Online"
begin
(*>*)

section \<open>Correctness of the command-line monitor\<close>

subsection \<open>Starting the monitor\<close>

text \<open>The step that the program reaches once the driver has read the two files it asks for: the
  formula file, then the signature file.\<close>

definition cli_start :: "bytes \<Rightarrow> bytes list \<Rightarrow> (bytes \<Rightarrow> double option) \<Rightarrow> bytes \<Rightarrow> bytes \<Rightarrow> step" where
  "cli_start prog args pf ftext stext = (case cli_main prog args pf of
     NeedFile fn k1 \<Rightarrow> (case k1 ftext of NeedFile sn k2 \<Rightarrow> k2 stext | st \<Rightarrow> st)
   | st \<Rightarrow> st)"

text \<open>The signature and the formula that the two files denote: the parsed formula (negated with
  @{text "-negate"}), converted, with the types that the type checker infers.\<close>

definition monitored :: "config \<Rightarrow> (bytes \<Rightarrow> double option) \<Rightarrow> bytes \<Rightarrow> bytes \<Rightarrow>
    (lsig \<times> ty Formula.formula) option" where
  "monitored conf pf ftext stext = do {
     \<psi> \<leftarrow> parse_formula (Rep_bytes ftext);
     S \<leftarrow> opt_of_sum (read_sig (Rep_bytes stext));
     \<phi> \<leftarrow> opt_of_sum (conv_formula pf (c_rw conf) (input_formula conf \<psi>));
     L \<leftarrow> opt_of_sum (lsig_of S \<phi>);
     f \<leftarrow> opt_of_sum (check (lsig_tsig L) TAny \<phi>);
     Some (L, Formula.formula.map_formula (convert_tysym \<circ> f) \<phi>)
   }"

lemma opt_of_sum_eq_Some[simp]: "opt_of_sum x = Some y \<longleftrightarrow> x = Inr y"
  by (cases x) simp_all

text \<open>By the grammars: the formula file is lexed into tokens that the grammar of formulas derives,
  and the signature file into tokens that the grammar of signatures derives.\<close>

lemma monitored_Some_iff:
  "monitored conf pf ftext stext = Some (L, \<phi>') \<longleftrightarrow> (\<exists>w \<psi> \<psi>0 ds S \<phi> f.
     lex (Rep_bytes ftext) = Some w \<and> mfodl_Formula w \<psi> \<and> postprocess \<psi> = Some \<psi>0 \<and>
     sig_lang (Rep_bytes stext) ds \<and> decls_schema ds base_schema = Inr S \<and>
     conv_formula pf (c_rw conf) (input_formula conf \<psi>0) = Inr \<phi> \<and> lsig_of S \<phi> = Inr L \<and>
     check (lsig_tsig L) TAny \<phi> = Inr f \<and> \<phi>' = Formula.formula.map_formula (convert_tysym \<circ> f) \<phi>)"
  unfolding monitored_def bind_eq_Some_conv opt_of_sum_eq_Some parse_formula_Some_iff read_sig_correct
  by (auto 0 4)

lemma cli_start_Run:
  assumes "cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
  obtains \<psi> S \<phi> f where "parse_formula (Rep_bytes ftext) = Some \<psi>"
    and "read_sig (Rep_bytes stext) = Inr S"
    and "conv_formula pf (c_rw conf) (input_formula conf \<psi>) = Inr \<phi>"
    and "lsig_of S \<phi> = Inr L"
    and "check (lsig_tsig L) TAny \<phi> = Inr f"
    and "vinit (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi> = Inr (cf, z)"
  using assms unfolding cli_start_def cli_main_def start_monitor_def Let_def
  by (auto split: command.splits if_splits option.splits sum.splits vinit_error.splits prod.splits
      step.splits)

text \<open>A started monitor is the log monitor on what the files denote, and satisfies the assumptions
  of @{locale verimon_log}.\<close>

lemma cli_start_vinit:
  assumes "cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
  obtains \<phi>0 \<phi> where "monitored conf pf ftext stext = Some (L, \<phi>)"
    and "verimon_log (c_rw conf) L \<phi>0"
    and "vinit (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and "\<phi> = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
proof -
  obtain \<psi> S \<phi>0 f where P: "parse_formula (Rep_bytes ftext) = Some \<psi>"
    and R: "read_sig (Rep_bytes stext) = Inr S"
    and C: "conv_formula pf (c_rw conf) (input_formula conf \<psi>) = Inr \<phi>0"
    and Ls: "lsig_of S \<phi>0 = Inr L"
    and ch: "check (lsig_tsig L) TAny \<phi>0 = Inr f"
    and init: "vinit (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    using cli_start_Run[OF assms] .
  interpret verimon_log "c_rw conf" L \<phi>0
    using vinit_verimon_log[OF init] .
  have "check_subst = f"
    using check_check_subst ch by simp
  then show thesis
    using that[OF _ verimon_log_axioms init refl] by (simp add: monitored_def P R C Ls ch)
qed

subsection \<open>Specification of the verdicts\<close>

text \<open>The verdicts prescribed for a prefix @{text \<pi>}: up to the progress, the tuples under which
  @{text \<phi>} holds on every well-typed extension of @{text \<pi>}.\<close>

definition verdict_spec :: "lsig \<Rightarrow> ty Formula.formula \<Rightarrow> Formula.prefix \<Rightarrow>
    (nat \<times> nat \<times> event_data tuple) set" where
  "verdict_spec L \<phi> \<pi> = {(i, pts \<pi> ! i, v) | i v. i < pprogress \<phi> \<pi> \<and> wf_tuple (Formula.fv_list \<phi>) v \<and>
     (\<forall>\<sigma>. wty_trace (lsig_lookup L) \<sigma> \<longrightarrow> prefix_of \<pi> \<sigma> \<longrightarrow>
       Formula.sat \<sigma> Map.empty (val (Formula.nfv \<phi>) (Formula.fv_list \<phi>) v) i \<phi>)}"

text \<open>What the outputs say: nothing if they contain an error, and otherwise their verdicts.\<close>

definition vresult :: "'t Formula.formula \<Rightarrow> vout list \<Rightarrow> (nat \<times> nat \<times> event_data tuple) set option" where
  "vresult \<phi> outs = (if has_verror outs then None else Some (flatten_verdicts (vwiden \<phi> (vverdicts outs))))"

lemma vwiden_map_formula[simp]: "vwiden (Formula.formula.map_formula g \<phi>) = vwiden \<phi>"
  by (simp add: vwiden_def)

lemma keep_spec_map_formula[simp]: "keep_spec filt (Formula.formula.map_formula g \<phi>) = keep_spec filt \<phi>"
  by (simp add: keep_spec_def fun_eq_iff)

subsection \<open>The log monitor meets the specification\<close>

context verimon_log
begin

interpretation monitor_\<phi>: future_bounded_mfodl "Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>"
  "map_sig (convert_tysym o check_subst) (lsig_tsig S)" "convert_tysym o check_subst o TAny"
  using future_bounded_\<phi> by (auto simp: future_bounded_mfodl_def future_bounded_mfodl_axioms_def wty_mfodl_def)

abbreviation typed_\<phi> :: "ty Formula.formula" where
  "typed_\<phi> \<equiv> Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>"

lemma Mt_verdict_spec: "monitor_\<phi>.Mt \<pi> = verdict_spec S typed_\<phi> \<pi>"
  unfolding monitor_\<phi>.Mt_def monitor_\<phi>.M_def monitor_\<phi>.traces_def map_sig_lsig
  by (auto simp: verdict_spec_def)

context
  fixes ix :: ipolicy and mw :: bool and filt :: bool and pf :: "bytes \<Rightarrow> double option"
    and cf :: vconf and z :: vstate
  assumes init: "vinit ix mw rw filt S pf \<phi> = Inr (cf, z)"
begin

lemma vrun_result:
  "vresult typed_\<phi> (vrun cf fin z ss) = map_option (verdict_spec S typed_\<phi>)
     (log_prefix (keep_spec filt typed_\<phi> S) (sf pf) S fin (concat (map Rep_bytes ss)))"
  using vrun_filtered[OF init, where fin = fin and ss = ss]
  by (cases "log_prefix (keep_spec filt \<phi> S) (sf pf) S fin (concat (map Rep_bytes ss))")
    (auto simp: vresult_def Mt_verdict_spec)

lemma vfeed_chunks_result:
  "vresult typed_\<phi> (fst (vfeed_chunks cf ss z)) = map_option (verdict_spec S typed_\<phi>)
     (stream_prefix (keep_spec filt typed_\<phi> S) (sf pf) S (concat (map Rep_bytes ss)))"
  using vfeed_chunks_online[OF init, where ss = ss, folded stream_prefix_def]
  by (cases "stream_prefix (keep_spec filt \<phi> S) (sf pf) S (concat (map Rep_bytes ss))")
    (auto simp: vresult_def Mt_verdict_spec)

text \<open>The verdicts do not depend on the events that the parser skips.\<close>

lemma vrun_result_log:
  assumes "log_prefix (\<lambda>_. True) (sf pf) S fin (concat (map Rep_bytes ss)) = Some \<pi>"
  shows "vresult typed_\<phi> (vrun cf fin z ss) = Some (verdict_spec S typed_\<phi> \<pi>)"
  using vrun_log[OF init assms] by (simp add: vresult_def Mt_verdict_spec)

text \<open>The outputs of a chunk and of the end of the log, after the chunks @{text ss}.\<close>

lemma vfeed_chunk_result:
  assumes p: "stream_prefix (keep_spec filt typed_\<phi> S) (sf pf) S (concat (map Rep_bytes ss)) = Some \<pi>"
    and p': "stream_prefix (keep_spec filt typed_\<phi> S) (sf pf) S (concat (map Rep_bytes (ss @ [c]))) = Some \<pi>'"
  shows "vresult typed_\<phi> (fst (vfeed_chunk cf c (snd (vfeed_chunks cf ss z)))) =
    Some (verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>)"
proof -
  obtain outs z' where v: "vfeed_chunks cf ss z = (outs, z')"
    by (cases "vfeed_chunks cf ss z")
  obtain outs1 z1 where s: "vfeed_chunk cf c z' = (outs1, z1)"
    by (cases "vfeed_chunk cf c z'")
  have p0: "stream_prefix (keep_spec filt \<phi> S) (sf pf) S ([] @ concat (map Rep_bytes ss)) = Some \<pi>"
    using p by simp
  have p1: "stream_prefix (keep_spec filt \<phi> S) (sf pf) S (concat (map Rep_bytes ss) @ Rep_bytes c) = Some \<pi>'"
    using p' by simp
  note wf = vfeed_chunks_online_step[OF wf_vstate_vinit[OF init] v p0, THEN conjunct2, THEN conjunct2,
    THEN conjunct1, simplified]
  show ?thesis
    using vfeed_chunk_online(2)[OF wf s p1] by (simp add: v s vresult_def Mt_verdict_spec)
qed

lemma vfinish_result:
  assumes p: "stream_prefix (keep_spec filt typed_\<phi> S) (sf pf) S (concat (map Rep_bytes ss)) = Some \<pi>"
    and p': "log_prefix (keep_spec filt typed_\<phi> S) (sf pf) S fin (concat (map Rep_bytes ss)) = Some \<pi>'"
  shows "vresult typed_\<phi> (vfinish cf fin (snd (vfeed_chunks cf ss z))) =
    Some (verdict_spec S typed_\<phi> \<pi>' - verdict_spec S typed_\<phi> \<pi>)"
proof -
  obtain outs z' where v: "vfeed_chunks cf ss z = (outs, z')"
    by (cases "vfeed_chunks cf ss z")
  have p0: "stream_prefix (keep_spec filt \<phi> S) (sf pf) S ([] @ concat (map Rep_bytes ss)) = Some \<pi>"
    using p by simp
  have p1: "log_prefix (keep_spec filt \<phi> S) (sf pf) S fin (concat (map Rep_bytes ss)) = Some \<pi>'"
    using p' by simp
  note wf = vfeed_chunks_online_step[OF wf_vstate_vinit[OF init] v p0, THEN conjunct2, THEN conjunct2,
    THEN conjunct1, simplified]
  show ?thesis
    using vfinish_online(2)[OF wf p1] by (simp add: v vresult_def Mt_verdict_spec)
qed

end

end

subsection \<open>End-to-end correctness\<close>

text \<open>If the program starts the monitor, the two files denote a signature and a formula, and the
  outputs on a log are those that the formula prescribes for the prefix that the log denotes: an
  error iff the log denotes no prefix, and otherwise exactly the verdicts of @{const verdict_spec}.
  The log is read without the events that the monitor skips (@{const keep_spec}).\<close>

theorem verimon_correct:
  assumes "cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
  obtains \<phi> where "monitored conf pf ftext stext = Some (L, \<phi>)"
    and "\<And>ss. vresult \<phi> (vrun cf fin z ss) = map_option (verdict_spec L \<phi>)
      (log_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L fin (concat (map Rep_bytes ss)))"
proof -
  obtain \<phi>0 \<phi> where mon: "monitored conf pf ftext stext = Some (L, \<phi>)"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and \<phi>: "\<phi> = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    using cli_start_vinit[OF assms] .
  show thesis
    using that[OF mon] verimon_log.vrun_result[OF vl init, folded \<phi>] by blast
qed

text \<open>The skipped events do not matter: if the whole log denotes a prefix, the verdicts are those
  of that prefix.\<close>

corollary verimon_correct_log:
  assumes "cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
    and "monitored conf pf ftext stext = Some (L, \<phi>)"
    and "log_prefix (\<lambda>_. True) (sf pf) L fin (concat (map Rep_bytes ss)) = Some \<pi>"
  shows "vresult \<phi> (vrun cf fin z ss) = Some (verdict_spec L \<phi> \<pi>)"
proof -
  obtain \<phi>0 \<phi>' where mon: "monitored conf pf ftext stext = Some (L, \<phi>')"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and \<phi>': "\<phi>' = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    using cli_start_vinit[OF assms(1)] .
  show ?thesis
    using verimon_log.vrun_result_log[OF vl init assms(3), folded \<phi>'] mon assms(2) by simp
qed

subsection \<open>Online correctness\<close>

text \<open>The same after each chunk, for the prefix that the bytes read so far denote.\<close>

theorem verimon_correct_online:
  assumes "cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
  obtains \<phi> where "monitored conf pf ftext stext = Some (L, \<phi>)"
    and "\<And>ss. vresult \<phi> (fst (vfeed_chunks cf ss z)) = map_option (verdict_spec L \<phi>)
      (stream_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L (concat (map Rep_bytes ss)))"
proof -
  obtain \<phi>0 \<phi> where mon: "monitored conf pf ftext stext = Some (L, \<phi>)"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and \<phi>: "\<phi> = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    using cli_start_vinit[OF assms] .
  show thesis
    using that[OF mon] verimon_log.vfeed_chunks_result[OF vl init, folded \<phi>] by blast
qed

text \<open>Each verdict is output once, as soon as the bytes that determine it have been read: a chunk
  outputs the verdicts that it adds to those of the prefix read before, and so does the end of the
  log.\<close>

corollary verimon_correct_chunk:
  assumes "cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
    and "monitored conf pf ftext stext = Some (L, \<phi>)"
    and "stream_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L (concat (map Rep_bytes ss)) = Some \<pi>"
    and "stream_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L (concat (map Rep_bytes (ss @ [c]))) = Some \<pi>'"
  shows "vresult \<phi> (fst (vfeed_chunk cf c (snd (vfeed_chunks cf ss z)))) =
    Some (verdict_spec L \<phi> \<pi>' - verdict_spec L \<phi> \<pi>)"
proof -
  obtain \<phi>0 \<phi>' where mon: "monitored conf pf ftext stext = Some (L, \<phi>')"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and \<phi>': "\<phi>' = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    using cli_start_vinit[OF assms(1)] .
  show ?thesis
    using verimon_log.vfeed_chunk_result[OF vl init, folded \<phi>'] mon assms(2-4) by simp
qed

corollary verimon_correct_end:
  assumes "cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
    and "monitored conf pf ftext stext = Some (L, \<phi>)"
    and "stream_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L (concat (map Rep_bytes ss)) = Some \<pi>"
    and "log_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L fin (concat (map Rep_bytes ss)) = Some \<pi>'"
  shows "vresult \<phi> (vfinish cf fin (snd (vfeed_chunks cf ss z))) =
    Some (verdict_spec L \<phi> \<pi>' - verdict_spec L \<phi> \<pi>)"
proof -
  obtain \<phi>0 \<phi>' where mon: "monitored conf pf ftext stext = Some (L, \<phi>')"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and \<phi>': "\<phi>' = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    using cli_start_vinit[OF assms(1)] .
  show ?thesis
    using verimon_log.vfinish_result[OF vl init, folded \<phi>'] mon assms(2-4) by simp
qed

(*<*)
end
(*>*)
