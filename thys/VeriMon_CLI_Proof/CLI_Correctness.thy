(*<*)
theory CLI_Correctness
  imports "VeriMon_CLI.CLI" "Monitor_Exec_Proof.Log_Monitor_Online" "Monitor_Exec_Proof.Exec_Compiler_Total"
begin
(*>*)

section \<open>Correctness of the command-line monitor\<close>

subsection \<open>Starting the monitor\<close>

text \<open>The step that the program reaches once the driver has read the two files it asks for: the
  formula file, then the signature file.\<close>

definition cli_start :: "bytes \<Rightarrow> bytes list \<Rightarrow> (bytes \<Rightarrow> double option) \<Rightarrow> bytes \<Rightarrow> bytes \<Rightarrow> step" where
  "cli_start prog args pf ftext stext = (case cli_main prog args pf of
     NeedFile fn k1 \<Rightarrow> (case k1 ftext of NeedFile sn k2 \<Rightarrow> k2 stext | r \<Rightarrow> r)
   | r \<Rightarrow> r)"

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

text \<open>The timestamp of the time point without events that is added at the end of the log: the maximal
  one if the formula has a future operator, and none otherwise or with @{text "-nonewlastts"}.\<close>

definition last_ts :: "config \<Rightarrow> bytes \<Rightarrow> nat option" where
  "last_ts conf ftext = do {
     \<psi> \<leftarrow> parse_formula (Rep_bytes ftext);
     if c_newlastts conf \<and> is_future (input_formula conf \<psi>) then Some ts_max else None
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
  by (auto; blast)

text \<open>A started monitor is the log monitor on what the files denote, and satisfies the assumptions
  of @{locale verimon_log}.\<close>

lemma cli_start_vinit:
  assumes "cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
  obtains \<phi>0 \<phi> where "monitored conf pf ftext stext = Some (L, \<phi>)" and "fin = last_ts conf ftext"
    and "verimon_log (c_rw conf) L \<phi>0"
    and "vinit (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and "\<phi> = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
proof -
  obtain \<psi> S \<phi>0 f where P: "parse_formula (Rep_bytes ftext) = Some \<psi>"
    and R: "read_sig (Rep_bytes stext) = Inr S"
    and C: "conv_formula pf (c_rw conf) (input_formula conf \<psi>) = Inr \<phi>0"
    and Ls: "lsig_of S \<phi>0 = Inr L"
    and ch: "check (lsig_tsig L) TAny \<phi>0 = Inr f"
    and init: "vinit (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and fin: "fin = (if c_newlastts conf \<and> is_future (input_formula conf \<psi>) then Some ts_max else None)"
    using assms unfolding cli_start_def cli_main_def start_monitor_def Let_def
    by (auto split: command.splits if_splits option.splits sum.splits vinit_error.splits prod.splits
        step.splits)
  interpret verimon_log "c_rw conf" L \<phi>0
    using vinit_verimon_log[OF init] .
  have "check_subst = f"
    using check_check_subst ch by simp
  then show thesis
    using that[OF _ _ verimon_log_axioms init refl] by (simp add: monitored_def last_ts_def P R C Ls ch fin)
qed

subsection \<open>The log monitor meets the specification\<close>

text \<open>What the outputs say: nothing if they contain an error, and otherwise their verdicts, which
  @{const verdict_spec} prescribes for a prefix.\<close>

definition vresult :: "vout list \<Rightarrow> (nat \<times> nat \<times> event_data tuple) set option" where
  "vresult outs = (if has_verror outs then None else Some (flatten_verdicts (vverdicts outs)))"

lemma keep_spec_map_formula[simp]: "keep_spec filt (Formula.formula.map_formula g \<phi>) = keep_spec filt \<phi>"
  by (simp add: keep_spec_def fun_eq_iff)

context verimon_log
begin

context
  fixes bt :: bool and ix :: ipolicy and mw :: bool and filt :: bool and pf :: "bytes \<Rightarrow> double option"
    and cf :: vconf and z :: vstate
  assumes init: "vinit bt ix mw rw filt S pf \<phi> = Inr (cf, z)"
begin

lemma vrun_result:
  "vresult (vrun cf fin z ss) = map_option (verdict_spec S typed_\<phi>)
     (log_prefix (keep_spec filt typed_\<phi> S) (sf pf) S fin (concat (map Rep_bytes ss)))"
  using vrun_filtered[OF init, where fin = fin and ss = ss]
  by (cases "log_prefix (keep_spec filt \<phi> S) (sf pf) S fin (concat (map Rep_bytes ss))")
    (auto simp: vresult_def)

lemma vfeed_chunks_result:
  "vresult (fst (vfeed_chunks cf ss z)) = map_option (verdict_spec S typed_\<phi>)
     (stream_prefix (keep_spec filt typed_\<phi> S) (sf pf) S (concat (map Rep_bytes ss)))"
  using vfeed_chunks_online[OF init, where ss = ss, folded stream_prefix_def]
  by (cases "stream_prefix (keep_spec filt \<phi> S) (sf pf) S (concat (map Rep_bytes ss))")
    (auto simp: vresult_def)

text \<open>The verdicts do not depend on the events that the parser skips.\<close>

lemma vrun_result_log:
  assumes "log_prefix (\<lambda>_. True) (sf pf) S fin (concat (map Rep_bytes ss)) = Some \<pi>"
  shows "vresult (vrun cf fin z ss) = Some (verdict_spec S typed_\<phi> \<pi>)"
  using vrun_log[OF init assms] by (simp add: vresult_def)

text \<open>The outputs of a chunk and of the end of the log, after the chunks @{text ss}.\<close>

lemma vfeed_chunk_result:
  assumes p: "stream_prefix (keep_spec filt typed_\<phi> S) (sf pf) S (concat (map Rep_bytes ss)) = Some \<pi>"
    and p': "stream_prefix (keep_spec filt typed_\<phi> S) (sf pf) S (concat (map Rep_bytes (ss @ [c]))) = Some \<pi>'"
  shows "vresult (fst (vfeed_chunk cf c (snd (vfeed_chunks cf ss z)))) =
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
    using vfeed_chunk_online(2)[OF wf s p1] by (simp add: v s vresult_def)
qed

lemma vfinish_result:
  assumes p: "stream_prefix (keep_spec filt typed_\<phi> S) (sf pf) S (concat (map Rep_bytes ss)) = Some \<pi>"
    and p': "log_prefix (keep_spec filt typed_\<phi> S) (sf pf) S fin (concat (map Rep_bytes ss)) = Some \<pi>'"
  shows "vresult (vfinish cf fin (snd (vfeed_chunks cf ss z))) =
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
    using vfinish_online(2)[OF wf p1] by (simp add: v vresult_def)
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
    and "\<And>ss. vresult (vrun cf fin z ss) = map_option (verdict_spec L \<phi>)
      (log_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L fin (concat (map Rep_bytes ss)))"
proof -
  obtain \<phi>0 \<phi> where mon: "monitored conf pf ftext stext = Some (L, \<phi>)"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and \<phi>: "\<phi> = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    using cli_start_vinit[OF assms] .
  show thesis
    using that[OF mon] verimon_log.vrun_result[OF vl init, folded \<phi>] by blast
qed

text \<open>Whatever the log, the time points of the verdicts output strictly increase: each time point
  is output at most once, in order.\<close>

theorem verimon_increasing: "sorted_wrt (<) (map fst (vverdicts (vrun cf fin z ss)))"
  by (rule vrun_increasing)

text \<open>The skipped events do not matter: if the whole log denotes a prefix, the verdicts are those
  of that prefix.\<close>

corollary verimon_correct_log:
  assumes "cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
    and "monitored conf pf ftext stext = Some (L, \<phi>)"
    and "log_prefix (\<lambda>_. True) (sf pf) L fin (concat (map Rep_bytes ss)) = Some \<pi>"
  shows "vresult (vrun cf fin z ss) = Some (verdict_spec L \<phi> \<pi>)"
proof -
  obtain \<phi>0 \<phi>' where mon: "monitored conf pf ftext stext = Some (L, \<phi>')"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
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
    and "\<And>ss. vresult (fst (vfeed_chunks cf ss z)) = map_option (verdict_spec L \<phi>)
      (stream_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L (concat (map Rep_bytes ss)))"
proof -
  obtain \<phi>0 \<phi> where mon: "monitored conf pf ftext stext = Some (L, \<phi>)"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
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
  shows "vresult (fst (vfeed_chunk cf c (snd (vfeed_chunks cf ss z)))) =
    Some (verdict_spec L \<phi> \<pi>' - verdict_spec L \<phi> \<pi>)"
proof -
  obtain \<phi>0 \<phi>' where mon: "monitored conf pf ftext stext = Some (L, \<phi>')"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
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
  shows "vresult (vfinish cf fin (snd (vfeed_chunks cf ss z))) =
    Some (verdict_spec L \<phi> \<pi>' - verdict_spec L \<phi> \<pi>)"
proof -
  obtain \<phi>0 \<phi>' where mon: "monitored conf pf ftext stext = Some (L, \<phi>')"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and \<phi>': "\<phi>' = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    using cli_start_vinit[OF assms(1)] .
  show ?thesis
    using verimon_log.vfinish_result[OF vl init, folded \<phi>'] mon assms(2-4) by simp
qed

section \<open>Main results\<close>

text \<open>As for the kernel, the statements are about the specification of the verdicts,
  @{const verdict_spec}, and about the program that implements it.  They are listed at the end; those
  about @{const verdict_spec} are proved where it is defined.\<close>

subsection \<open>Prefix denoted by the bytes\<close>

text \<open>The prefix that the bytes read so far denote, and the prefix that a whole log denotes, to which
  a last time point without events is added if @{text fin} is its timestamp: none if the bytes
  are not (the beginning of) a log of the signature with nondecreasing timestamps.  Events that the
  monitor skips (@{const keep_spec}) are left out, also if they are malformed.\<close>

definition read_prefix :: "config \<Rightarrow> (bytes \<Rightarrow> double option) \<Rightarrow> lsig \<Rightarrow> ty Formula.formula \<Rightarrow>
    string \<Rightarrow> Formula.prefix option" where
  "read_prefix conf pf L \<phi> = stream_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L"

definition whole_prefix :: "config \<Rightarrow> (bytes \<Rightarrow> double option) \<Rightarrow> lsig \<Rightarrow> ty Formula.formula \<Rightarrow>
    nat option \<Rightarrow> string \<Rightarrow> Formula.prefix option" where
  "whole_prefix conf pf L \<phi> = log_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L"

text \<open>These prefixes begin well-typed traces, so that being a verdict is never vacuous.\<close>

theorem read_prefix_extends:
  assumes "read_prefix conf pf L \<phi> s = Some \<pi> \<or> whole_prefix conf pf L \<phi> fin s = Some \<pi>"
  shows "\<exists>\<sigma>. wty_trace (lsig_lookup L) \<sigma> \<and> prefix_of \<pi> \<sigma>"
proof -
  obtain fin' es where "prefix_of_items (sf pf) L fin' es = Some \<pi>"
    using assms stream_prefix_items log_prefix_items unfolding read_prefix_def whole_prefix_def by blast
  then show ?thesis
    using ex_prefix_of_wty[OF prefix_of_items_wty(1)] by blast
qed

text \<open>The bytes of a log denote growing prefixes.\<close>

theorem whole_prefix_read:
  assumes "whole_prefix conf pf L \<phi> fin (s @ s') = Some \<pi>'"
  shows "\<exists>\<pi>. read_prefix conf pf L \<phi> s = Some \<pi> \<and> \<pi> \<le> \<pi>'"
proof -
  obtain \<pi>1 where "read_prefix conf pf L \<phi> (s @ s') = Some \<pi>1" "\<pi>1 \<le> \<pi>'"
    using log_prefix_stream_prefix[OF assms[unfolded whole_prefix_def]] unfolding read_prefix_def .
  moreover from this(1) obtain \<pi> where "read_prefix conf pf L \<phi> s = Some \<pi>" "\<pi> \<le> \<pi>1"
    using stream_prefix_append_Some[of _ _ _ s s'] unfolding read_prefix_def by blast
  ultimately show ?thesis
    by (blast intro: order.trans)
qed

text \<open>Reading is prompt: the entries of a log are read once a further line begins with an entry.\<close>

lemma munch_white: "munch s1 s2 \<Longrightarrow> isWhiteString w \<Longrightarrow> munch s1 (s2 @ w)"
  by (cases s2; cases w rule: isWhiteString.cases)
    (auto simp: munch_def isSimpleChar_def isWhiteSpace_def)

lemma Glex_white: "Glex s ts \<Longrightarrow> isWhiteString w \<Longrightarrow> Glex (s @ w) ts"
proof (induction rule: Glex.induct)
  case (Glex_Token w' s1 t s2 ts)
  then show ?case
    using Glex.Glex_Token[of w' s1 t "s2 @ w" ts] by (simp add: munch_white)
qed (simp add: Glex.Glex_WS isWhiteString_append)

lemma lexes_newline:
  assumes "lexes s ts"
  shows "Glex (s @ [CHR 0x0A]) ts"
proof -
  have "isWhiteString (CHR ''#'' # c @ [CHR 0x0A])" if "list_all (Not \<circ> isLineCommentEnd) c" for c
    using isWS_Comment[OF that _ isWS_Nil] by (simp add: isLineCommentEnd_def)
  moreover have "isWhiteString [CHR 0x0A]"
    by (simp add: isWS_Space isWS_Nil isWhiteSpace_def)
  ultimately show ?thesis
    using assms Glex_white by (fastforce simp: lexes_def)
qed

theorem read_prefix_prompt:
  assumes "whole_prefix conf pf L \<phi> None s = Some \<pi>"
  shows "read_prefix conf pf L \<phi> (s @ [CHR 0x0A, CHR ''@'']) = Some \<pi>"
proof -
  let ?K = "keep_spec (c_filter conf) \<phi> L"
  from assms obtain es where "parse_log s = Some es"
    and p: "prefix_of_items (sf pf) L None (map (filter_item ?K) es) = Some \<pi>"
    by (auto simp: whole_prefix_def log_prefix_def bind_eq_Some_conv)
  then obtain ts where l: "Glex (s @ [CHR 0x0A]) ts" and g: "G_parser ts es"
    unfolding parse_log_correct log_lang_def using lexes_newline by blast
  obtain P where "fstream_run ?K ((s @ [CHR 0x0A]) @ [CHR ''@'']) fstream_init = Some (map (filter_item ?K) es, L_INIT, P)"
    by (rule fstream_run_prompt[OF l g]) auto
  with p show ?thesis
    by (simp add: read_prefix_def stream_prefix_def)
qed

subsection \<open>Runs of the program\<close>

text \<open>The state @{text z} of a monitor started on @{text L} and @{text \<phi>} with the configuration
  @{text cf} represents the bytes @{text s}, which denote the prefix @{text \<pi>}.\<close>

definition represents :: "config \<Rightarrow> (bytes \<Rightarrow> double option) \<Rightarrow> lsig \<Rightarrow> ty Formula.formula \<Rightarrow> vconf \<Rightarrow>
    vstate \<Rightarrow> string \<Rightarrow> Formula.prefix \<Rightarrow> bool" where
  "represents conf pf L \<phi> cf z s \<pi> \<longleftrightarrow> (\<exists>\<phi>0. verimon_log (c_rw conf) L \<phi>0 \<and>
     \<phi> = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0 \<and>
     verimon_log.wf_vstate (c_rw conf) L \<phi>0 (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_filter conf)
       pf cf s \<pi> z)"

theorem represents_read_prefix:
  assumes "represents conf pf L \<phi> cf z s \<pi>"
  shows "read_prefix conf pf L \<phi> s = Some \<pi>"
  using assms verimon_log.wf_vstate_stream_prefix unfolding represents_def read_prefix_def by fastforce

text \<open>If the program starts the monitor, the files denote a well-typed formula with bounded future
  operators, and the state represents the empty log.\<close>

theorem verimon_start:
  assumes "cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
  shows "\<exists>\<phi>. monitored conf pf ftext stext = Some (L, \<phi>) \<and> (\<exists>E. lsig_lookup L, E \<turnstile> \<phi>) \<and>
    Safety.future_bounded \<phi> \<and> represents conf pf L \<phi> cf z [] pnil \<and> fin = last_ts conf ftext"
proof -
  obtain \<phi>0 \<phi> where mon: "monitored conf pf ftext stext = Some (L, \<phi>)" and fin: "fin = last_ts conf ftext"
    and vl: "verimon_log (c_rw conf) L \<phi>0"
    and init: "vinit (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_rw conf) (c_filter conf) L pf \<phi>0 = Inr (cf, z)"
    and \<phi>: "\<phi> = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    using cli_start_vinit[OF assms] .
  interpret verimon_log "c_rw conf" L \<phi>0
    by (rule vl)
  interpret \<phi>: future_bounded_mfodl typed_\<phi> "lsig_lookup L" "convert_tysym \<circ> check_subst \<circ> TAny"
    using future_bounded_\<phi> unfolding map_sig_lsig .
  show ?thesis
    using mon fin vl wf_vstate_vinit[OF init] \<phi>.well_typed \<phi>.future_bounded
    unfolding represents_def \<phi> by blast
qed

text \<open>Conversely, every formula that converts, type checks and is monitorable, already before any
  rewriting, is started: the compiler covers it.  The remaining assumptions say that the command
  line asks for monitoring, that MonPoly's checks of the input pass, and that the signature fits the
  formula.\<close>

theorem verimon_starts:
  assumes "parse_command (string_of_bytes prog) (map string_of_bytes args) = CRun conf"
    and "\<not> c_version conf" "\<not> c_check conf" "\<not> c_sigout conf" "c_formula conf \<noteq> []" "c_sig conf \<noteq> []"
    and "parse_formula (Rep_bytes ftext) = Some \<psi>" and "read_sig (Rep_bytes stext) = Inr S"
    and "input_error S (input_formula conf \<psi>) = None"
    and "conv_formula pf (c_rw conf) (input_formula conf \<psi>) = Inr \<phi>0" and "lsig_of S \<phi>0 = Inr L"
    and ty: "type_check (lsig_tsig L) \<phi>0 = Inr \<phi>" and mon: "mmonitorable \<phi>"
  shows "\<exists>msg cf z fin n. cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
    and "monitored conf pf ftext stext = Some (L, \<phi>)"
proof -
  from ty obtain f where f: "check (lsig_tsig L) TAny \<phi>0 = Inr f"
    and \<phi>: "\<phi> = Formula.formula.map_formula (convert_tysym \<circ> f) \<phi>0"
    by (auto simp: type_check_def bind_def split: sum.splits if_splits)
  have wf: "wf_formula \<phi>0"
    using safe_wf_formula[of \<phi>] mon by (simp add: \<phi> mmonitorable_def)
  have "prepare_verimon (c_rw conf) (lsig_tsig L) \<phi>0 = Inr \<phi>"
    by (simp add: prepare_verimon_def ty mon)
  then obtain ust where ust: "eminit_verimon (c_index conf) (c_mw conf) (c_rw conf) (lsig_tsig L) \<phi>0 = Inr ust"
    by (simp add: eminit_verimon_def)
  with eminit_verimon_nofail[OF wf ust] wf
  show "\<exists>msg cf z fin n. cli_start prog args pf ftext stext = Run msg conf cf z fin n L"
    using assms(1-11) f by (simp add: cli_start_def cli_main_def start_monitor_def vinit_def einit_def Let_def)
  show "monitored conf pf ftext stext = Some (L, \<phi>)"
    using assms(7-11) f by (simp add: monitored_def \<phi>)
qed

text \<open>In a state that represents the bytes @{text s}, a further chunk @{text c} outputs exactly the
  verdicts that it adds, and leads to a state that represents the longer input; it outputs an error if
  the input is then no longer the beginning of a log.\<close>

theorem verimon_chunk:
  assumes "represents conf pf L \<phi> cf z s \<pi>" and "vfeed_chunk cf c z = (outs, z')"
  shows "vresult outs = map_option (\<lambda>\<pi>'. verdict_spec L \<phi> \<pi>' - verdict_spec L \<phi> \<pi>)
      (read_prefix conf pf L \<phi> (s @ Rep_bytes c))"
    and "read_prefix conf pf L \<phi> (s @ Rep_bytes c) = Some \<pi>' \<Longrightarrow>
      \<pi> \<le> \<pi>' \<and> represents conf pf L \<phi> cf z' (s @ Rep_bytes c) \<pi>'"
proof -
  from assms(1) obtain \<phi>0 where vl: "verimon_log (c_rw conf) L \<phi>0"
    and \<phi>: "\<phi> = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    and wf: "verimon_log.wf_vstate (c_rw conf) L \<phi>0 (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_filter conf)
       pf cf s \<pi> z"
    by (auto simp: represents_def)
  note step = verimon_log.vfeed_chunk_online[OF vl wf assms(2), folded \<phi>]
  have k: "keep_spec (c_filter conf) \<phi>0 L = keep_spec (c_filter conf) \<phi> L"
    by (simp add: \<phi>)
  show "vresult outs = map_option (\<lambda>\<pi>'. verdict_spec L \<phi> \<pi>' - verdict_spec L \<phi> \<pi>)
      (read_prefix conf pf L \<phi> (s @ Rep_bytes c))"
    using step unfolding k read_prefix_def vresult_def
    by (cases "stream_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L (s @ Rep_bytes c)") auto
  show "\<pi> \<le> \<pi>' \<and> represents conf pf L \<phi> cf z' (s @ Rep_bytes c) \<pi>'"
    if "read_prefix conf pf L \<phi> (s @ Rep_bytes c) = Some \<pi>'"
    using step(2)[unfolded k, OF that[unfolded read_prefix_def]] vl \<phi> unfolding represents_def by blast
qed

text \<open>The end of the log outputs the verdicts that are still missing from those of the whole log.\<close>

theorem verimon_end:
  assumes "represents conf pf L \<phi> cf z s \<pi>"
  shows "vresult (vfinish cf fin z) = map_option (\<lambda>\<pi>'. verdict_spec L \<phi> \<pi>' - verdict_spec L \<phi> \<pi>)
      (whole_prefix conf pf L \<phi> fin s)"
proof -
  from assms(1) obtain \<phi>0 where vl: "verimon_log (c_rw conf) L \<phi>0"
    and \<phi>: "\<phi> = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    and wf: "verimon_log.wf_vstate (c_rw conf) L \<phi>0 (\<not> c_verbose conf) (c_index conf) (c_mw conf) (c_filter conf)
       pf cf s \<pi> z"
    by (auto simp: represents_def)
  have k: "keep_spec (c_filter conf) \<phi>0 L = keep_spec (c_filter conf) \<phi> L"
    by (simp add: \<phi>)
  show ?thesis
    using verimon_log.vfinish_online[OF vl wf, folded \<phi>, unfolded k] unfolding whole_prefix_def vresult_def
    by (cases "log_prefix (keep_spec (c_filter conf) \<phi> L) (sf pf) L fin s") auto
qed

text \<open>So all outputs together are the verdicts of the log, however it is split into chunks.\<close>

lemma vresult_append:
  "vresult (xs @ ys) = Option.bind (vresult xs) (\<lambda>X. map_option ((\<union>) X) (vresult ys))"
  by (simp add: vresult_def)

theorem verimon_run:
  assumes "represents conf pf L \<phi> cf z s \<pi>"
  shows "vresult (vrun cf fin z cs) = map_option (\<lambda>\<pi>'. verdict_spec L \<phi> \<pi>' - verdict_spec L \<phi> \<pi>)
      (whole_prefix conf pf L \<phi> fin (s @ concat (map Rep_bytes cs)))"
  using assms
proof (induction cs arbitrary: s \<pi> z)
  case Nil
  then show ?case
    by (simp add: vrun_def verimon_end)
next
  case (Cons c cs)
  let ?s = "s @ Rep_bytes c"
  obtain outs z' where c: "vfeed_chunk cf c z = (outs, z')"
    by (cases "vfeed_chunk cf c z")
  have run: "vrun cf fin z (c # cs) = outs @ vrun cf fin z' cs"
    by (simp add: vrun_def c split: prod.splits)
  note step = verimon_chunk[OF Cons.prems c]
  show ?case
  proof (cases "read_prefix conf pf L \<phi> ?s")
    case None
    then have "whole_prefix conf pf L \<phi> fin (?s @ concat (map Rep_bytes cs)) = None"
      using whole_prefix_read[of conf pf L \<phi> fin ?s] by (metis not_None_eq)
    with None step(1) show ?thesis
      by (simp add: run vresult_append)
  next
    case (Some \<pi>')
    note IH = Cons.IH[OF conjunct2[OF step(2)[OF Some]]]
    show ?thesis
    proof (cases "whole_prefix conf pf L \<phi> fin (?s @ concat (map Rep_bytes cs))")
      case None
      with IH Some step(1) show ?thesis
        by (simp add: run vresult_append)
    next
      case w: (Some \<pi>'')
      have "\<pi>' \<le> \<pi>''"
        using whole_prefix_read[OF w] Some by simp
      then have "verdict_spec L \<phi> \<pi> \<subseteq> verdict_spec L \<phi> \<pi>'" "verdict_spec L \<phi> \<pi>' \<subseteq> verdict_spec L \<phi> \<pi>''"
        using step(2)[OF Some] by (simp_all add: verdict_spec_mono)
      with w IH Some step(1) show ?thesis
        by (auto simp: run vresult_append)
    qed
  qed
qed

corollary verimon_whole_log:
  assumes "represents conf pf L \<phi> cf z [] pnil"
  shows "vresult (vrun cf fin z cs) = map_option (verdict_spec L \<phi>)
      (whole_prefix conf pf L \<phi> fin (concat (map Rep_bytes cs)))"
  using verimon_run[OF assms] by (simp add: verdict_spec_pnil)

text \<open>The skipped events do not matter: if the whole log denotes a prefix, the verdicts are those
  of that prefix.\<close>

theorem whole_prefix_verdicts:
  assumes "represents conf pf L \<phi> cf z s0 \<pi>0" and p: "log_prefix (\<lambda>_. True) (sf pf) L fin s = Some \<pi>"
  shows "map_option (verdict_spec L \<phi>) (whole_prefix conf pf L \<phi> fin s) = Some (verdict_spec L \<phi> \<pi>)"
proof -
  from assms(1) obtain \<phi>0 where vl: "verimon_log (c_rw conf) L \<phi>0"
    and \<phi>: "\<phi> = Formula.formula.map_formula (convert_tysym \<circ> verimon_prepare.check_subst (lsig_tsig L) \<phi>0) \<phi>0"
    by (auto simp: represents_def)
  obtain es where "prefix_of_items (sf pf) L fin es = Some \<pi>"
    using log_prefix_items[OF p] by blast
  from verimon_log.verdict_spec_filter[OF vl this, of "c_filter conf", folded \<phi>] show ?thesis
    using log_prefix_filter[OF p, of "keep_spec (c_filter conf) \<phi> L"]
    by (simp add: whole_prefix_def keep_spec_def \<phi>)
qed

subsection \<open>Overview\<close>

text \<open>
\begin{enumerate}
\item The specification @{const verdict_spec} of the verdicts, where @{const satisfactions} are the
  tuples of values that satisfy the formula at the time points of a trace:
\begin{itemize}
\item It is monotone: @{thm verdict_spec_mono[no_vars]}
\item It is sound: @{thm verdict_spec_sound[no_vars]}
\item It is eventually complete: @{thm verdict_spec_complete[no_vars]}
\item Prefixes read from a log begin well-typed traces: @{thm read_prefix_extends[no_vars]}
\end{itemize}
\item The program:
\begin{itemize}
\item It starts in a state that represents the empty log: @{thm verimon_start[no_vars]}
\item A state represents bytes together with the prefix that they denote:
  @{thm represents_read_prefix[no_vars]}
\item It starts on every formula that passes the checks and is monitorable before any rewriting:
  @{thm verimon_starts[no_vars]}
\item A chunk outputs the verdicts that it adds: @{thm verimon_chunk[no_vars]}
\item The end of the log outputs the rest: @{thm verimon_end[no_vars]}
\item Together, these are the verdicts of the log: @{thm verimon_whole_log[no_vars]}
\item Each time point is output at most once, in order: @{thm verimon_increasing[no_vars]}
\end{itemize}
\end{enumerate}
\<close>

(*<*)
end
(*>*)
