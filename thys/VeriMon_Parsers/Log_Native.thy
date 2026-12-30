(*<*)
theory Log_Native
  imports "Log_Parser.Log_OCaml" "Native_Word.Uint"
begin
(*>*)

section \<open>Machine-word indices for the log lexer\<close>

text \<open>The loops that scan a chunk of the log run with indices of the type @{typ uint} of machine
  words (AFP entry Native_Word), which are OCaml's integers, instead of @{typ integer}, which
  are Zarith's.  They compute the same as the loops with indices of type @{typ integer}, which
  they replace when the chunk's length fits into a machine word.\<close>

subsection \<open>OCaml setup of machine words\<close>

text \<open>Native_Word prints the operations on @{typ uint} with OCaml's module @{text Pervasives},
  which OCaml 5 no longer has; @{text Stdlib} has the same operations.\<close>

code_printing
  constant "plus :: uint \<Rightarrow> _" \<rightharpoonup> (OCaml) "Stdlib.(+)"
| constant "uminus :: uint \<Rightarrow> _" \<rightharpoonup> (OCaml) "Stdlib.(~-)"
| constant "minus :: uint \<Rightarrow> _" \<rightharpoonup> (OCaml) "Stdlib.(-)"
| constant "times :: uint \<Rightarrow> _ \<Rightarrow> _" \<rightharpoonup> (OCaml) "Stdlib.( * )"
| constant "HOL.equal :: uint \<Rightarrow> _ \<Rightarrow> bool" \<rightharpoonup> (OCaml) "(Stdlib.(=):Uint.t -> Uint.t -> bool)"
| constant "Bit_Operations.not :: uint \<Rightarrow> _" \<rightharpoonup> (OCaml) "Stdlib.lnot"
| constant "Bit_Operations.and :: uint \<Rightarrow> _" \<rightharpoonup> (OCaml) "Stdlib.(land)"
| constant "Bit_Operations.or :: uint \<Rightarrow> _" \<rightharpoonup> (OCaml) "Stdlib.(lor)"
| constant "Bit_Operations.xor :: uint \<Rightarrow> _" \<rightharpoonup> (OCaml) "Stdlib.(lxor)"
| constant uint_sdiv \<rightharpoonup> (OCaml) "Stdlib.('/)"

subsection \<open>Indices\<close>

abbreviation (input) I :: "uint \<Rightarrow> integer" where
  "I \<equiv> integer_of_uint"

lemma I_less_iff: "I i < I n \<longleftrightarrow> i < n"
  including integer.lifting by transfer (simp add: word_less_def)

lemma I_succ: "i < n \<Longrightarrow> I (i + 1) = I i + 1"
  including integer.lifting by transfer
    (metis add.commute less_is_non_zero_p1 lt1_neq0 uint_plus_simple_iff unsigned_1)

lemma I_minus: "m \<le> n \<Longrightarrow> I (n - m) = I n - I m"
  including integer.lifting by transfer (simp add: uint_minus_simple_alt)

lemma I_pow: "k < dflt_size \<Longrightarrow> I (2 ^ k) = 2 ^ k"
  unfolding integer_eq_iff integer_of_uint.rep_eq uint.word_of_power
  including integer.lifting by (simp add: uint_2p_alt, transfer, simp)

lemma I_Uint: "0 \<le> x \<Longrightarrow> x < 2 ^ dflt_size \<Longrightarrow> I (Uint x) = x"
  including integer.lifting by transfer (simp add: word_of_int_inverse)

lemma I_nonneg: "0 \<le> I i"
  including integer.lifting by transfer simp

lemma I_bound: "I i < 2 ^ dflt_size"
  including integer.lifting by transfer (simp add: uint_bounded)

lemma I_zero: "I 0 = 0"
  including integer.lifting by transfer simp

lemma I_one: "I 1 = 1"
  including integer.lifting by transfer simp

lemma I_le_iff: "I i \<le> I n \<longleftrightarrow> i \<le> n"
  including integer.lifting by transfer (simp add: word_le_def)

lemma I_add: "I a + I b < 2 ^ dflt_size \<Longrightarrow> I (a + b) = I a + I b"
  including integer.lifting by transfer (simp add: uint_add_lem)

lemma I_mult: "I a * I b < 2 ^ dflt_size \<Longrightarrow> I (a * b) = I a * I b"
  including integer.lifting by transfer (simp add: uint_mult_lem)

lemma I_numeral: "numeral k < (2 :: integer) ^ dflt_size \<Longrightarrow> I (numeral k) = numeral k"
  unfolding integer_eq_iff integer_of_uint.rep_eq uint.word_of_numeral integer_less_iff
  apply simp
  by (metis int_of_integer_of_int le0 of_int_eq_numeral_power_cancel_iff
    of_nat_eq_0_iff of_nat_le_numeral_iff take_bit_int_eq_self_iff)

text \<open>The value of a machine word as an integer, as Native_Word provides it for 64-bit words: a
  word below half the words' range is OCaml's integer of the same value.\<close>

definition uint_half :: uint where
  "uint_half = 2 ^ wivs_index"

definition integer_of_uint_signed :: "uint \<Rightarrow> integer" where
  "integer_of_uint_signed n = (if n < uint_half then I n else undefined I n)"

code_printing constant integer_of_uint_signed \<rightharpoonup> (OCaml) "Z.of'_int"

lemma I_uint_half: "I uint_half = 2 ^ wivs_index"
  unfolding uint_half_def wivs_index_def by (rule I_pow) simp

lemma integer_of_uint_code[code]: "integer_of_uint n = (if n < uint_half then integer_of_uint_signed n
    else integer_of_uint_signed (n - uint_half) + 2 ^ wivs_index)"
proof (cases "n < uint_half")
  case False
  then have le: "uint_half \<le> n"
    by simp
  have p: "(2 :: integer) ^ dflt_size = 2 * 2 ^ wivs_index"
    unfolding wivs_index_def by (cases dflt_size) simp_all
  have "I (n - uint_half) < I uint_half"
    using I_bound[of n] unfolding I_minus[OF le] I_uint_half p by simp
  then have lt: "n - uint_half < uint_half"
    by (simp only: I_less_iff)
  show ?thesis
    using False lt I_minus[OF le] by (simp add: integer_of_uint_signed_def I_uint_half)
qed (simp add: integer_of_uint_signed_def)

subsection \<open>Bytes\<close>

definition bytes_at_u :: "bytes \<Rightarrow> uint \<Rightarrow> char" where
  "bytes_at_u s i = bytes_at s (integer_of_uint i)"

text \<open>The printing agrees with the definition within the string and, like that of @{const bytes_at},
  raises an exception beyond it, where @{const bytes_at} is unspecified: a word at or above half the
  words' range is a negative OCaml integer, which @{text String.get} rejects.\<close>

code_printing constant bytes_at_u \<rightharpoonup> (OCaml) "String.get"

text \<open>The length of a byte string as a machine word, which it is for every OCaml string.\<close>

definition bytes_length_u :: "bytes \<Rightarrow> uint" where
  "bytes_length_u s = Uint (bytes_length s)"

code_printing constant bytes_length_u \<rightharpoonup> (OCaml) "String.length"

text \<open>A substring between machine-word indices, clamped as @{const bytes_sub} is.  A word at or
  above half the words' range is a negative OCaml integer and lies beyond every string.\<close>

definition bytes_sub_u :: "bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> bytes" where
  "bytes_sub_u s i j = bytes_sub s (integer_of_uint i) (integer_of_uint j)"

code_printing constant bytes_sub_u \<rightharpoonup> (OCaml)
  "(fun s i j -> let n = String.length s in
    if i < 0 || i >= n then \"\"
    else let e = if j < 0 || j > n then n else j in
      if e <= i then \"\" else String.sub s i (e - i))"

subsection \<open>Scanning lexemes\<close>

partial_function (tailrec) skip_white_u :: "bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> uint" where
  "skip_white_u s n i = (if i < n \<and>
     (let c = bytes_at_u s i in c = CHR '' '' \<or> c = CHR 0x09 \<or> c = CHR 0x0A \<or> c = CHR 0x0D)
     then skip_white_u s n (i + 1) else i)"

partial_function (tailrec) skip_simple_u :: "bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> uint" where
  "skip_simple_u s n i = (if i < n \<and>
     (let c = bytes_at_u s i in
       CHR ''0'' \<le> c \<and> c \<le> CHR ''9'' \<or> CHR ''a'' \<le> c \<and> c \<le> CHR ''z'' \<or> CHR ''A'' \<le> c \<and> c \<le> CHR ''Z'' \<or>
       c = CHR ''_'' \<or> c = CHR ''['' \<or> c = CHR '']'' \<or> c = CHR ''/'' \<or> c = CHR '':'' \<or> c = CHR ''-'' \<or>
       c = CHR ''.'' \<or> c = CHR ''!'')
     then skip_simple_u s n (i + 1) else i)"

partial_function (tailrec) skip_quoted_u :: "bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> uint" where
  "skip_quoted_u s n i = (if i < n \<and> (let c = bytes_at_u s i in c \<noteq> CHR 0x22 \<and> c \<noteq> CHR 0x5C)
     then skip_quoted_u s n (i + 1) else i)"

partial_function (tailrec) skip_comment_u :: "bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> uint" where
  "skip_comment_u s n i = (if i < n \<and> (let c = bytes_at_u s i in c \<noteq> CHR 0x0A \<and> c \<noteq> CHR 0x0D)
     then skip_comment_u s n (i + 1) else i)"

declare skip_white_u.simps[code] skip_simple_u.simps[code] skip_quoted_u.simps[code]
  skip_comment_u.simps[code]

definition eskip_u :: "elstate \<Rightarrow> bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> uint" where
  "eskip_u l s n i = (case l of
     E_INIT \<Rightarrow> skip_white_u s n i
   | E_SIMPLE _ _ _ \<Rightarrow> skip_simple_u s n i
   | E_QUOTED _ _ _ \<Rightarrow> skip_quoted_u s n i
   | E_ESCAPE _ _ _ \<Rightarrow> i
   | E_COMMENT \<Rightarrow> skip_comment_u s n i)"

lemma measure_I_succ: "i < n \<Longrightarrow> nat_of_integer (I n - I (i + 1)) < nat_of_integer (I n - I i)"
  by (simp add: I_succ integer_simps I_less_iff[symmetric])

lemma skip_white_u: "I (skip_white_u s n i) = skip_white s (I n) (I i)"
proof (induction "nat_of_integer (I n - I i)" arbitrary: i rule: less_induct)
  case less
  show ?case
    by (subst skip_white_u.simps, subst skip_white.simps)
      (auto simp: Let_def idx_less_def idx_succ_def I_less_iff bytes_at_u_def I_succ[symmetric]
        less measure_I_succ)
qed

lemma skip_simple_u: "I (skip_simple_u s n i) = skip_simple s (I n) (I i)"
proof (induction "nat_of_integer (I n - I i)" arbitrary: i rule: less_induct)
  case less
  show ?case
    by (subst skip_simple_u.simps, subst skip_simple.simps)
      (auto simp: Let_def idx_less_def idx_succ_def I_less_iff bytes_at_u_def I_succ[symmetric]
        less measure_I_succ)
qed

lemma skip_quoted_u: "I (skip_quoted_u s n i) = skip_quoted s (I n) (I i)"
proof (induction "nat_of_integer (I n - I i)" arbitrary: i rule: less_induct)
  case less
  show ?case
    by (subst skip_quoted_u.simps, subst skip_quoted.simps)
      (auto simp: Let_def idx_less_def idx_succ_def I_less_iff bytes_at_u_def I_succ[symmetric]
        less measure_I_succ)
qed

lemma skip_comment_u: "I (skip_comment_u s n i) = skip_comment s (I n) (I i)"
proof (induction "nat_of_integer (I n - I i)" arbitrary: i rule: less_induct)
  case less
  show ?case
    by (subst skip_comment_u.simps, subst skip_comment.simps)
      (auto simp: Let_def idx_less_def idx_succ_def I_less_iff bytes_at_u_def I_succ[symmetric]
        less measure_I_succ)
qed

lemmas skip_u = skip_white_u skip_simple_u skip_quoted_u skip_comment_u

lemma eskip_u: "I (eskip_u l s n i) = eskip l s (I n) (I i)"
  by (cases l) (simp_all add: eskip_u_def eskip_code skip_u)

subsection \<open>Scanning events\<close>

text \<open>Between the name of an event's predicate and the end of its tuples, the text consists of
  parentheses, commas and mostly unquoted fields.  @{text fscan_u} scans it, and the events that
  follow, without building tokens.  It stops before anything else, such as a quoted field, the next
  time-stamp or the end of the chunk, which the loop then lexes as usual.  The events of a predicate
  that is not recorded are scanned likewise, but their fields are dropped.\<close>

text \<open>The states of the parser in an event that is recorded (\<open>m\<close>) or skipped, which @{text ev_st}
  maps to the parser's.  The fields read so far are in reverse order.\<close>

datatype sq = SQ_TUPLES | SQ_F1 | SQ_AFTER | SQ_FN

fun ev_st :: "sq \<Rightarrow> bool \<Rightarrow> 's \<Rightarrow> ('s \<times> 's list) list \<Rightarrow> 's \<Rightarrow> 's list \<Rightarrow> 's fpstate" where
  "ev_st SQ_TUPLES m ts evs p fs = (if m then F_TUPLES ts evs p else F_SKIP ts evs)"
| "ev_st SQ_F1 m ts evs p fs = (if m then F_FIELD1 ts evs p else F_SFIELD1 ts evs)"
| "ev_st SQ_AFTER m ts evs p fs = (if m then F_AFTER ts evs p fs else F_SAFTER ts evs)"
| "ev_st SQ_FN m ts evs p fs = (if m then F_FIELDN ts evs p fs else F_SFIELDN ts evs)"

definition add_field :: "bool \<Rightarrow> bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> bytes list \<Rightarrow> bytes list" where
  "add_field m s i j fs = (if m then bytes_sub_u s i j # fs else fs)"

definition add_tuple :: "bool \<Rightarrow> 's \<Rightarrow> 's list \<Rightarrow> ('s \<times> 's list) list \<Rightarrow> ('s \<times> 's list) list" where
  "add_tuple m p fs evs = (if m then (p, rev fs) # evs else evs)"

lemma eloop_white: "eloop k s (I n) b (I i) E_INIT p sp acc = eloop k s (I n) b (I (skip_white_u s n i)) E_INIT p sp acc"
  by (subst eloop_eskip) (simp add: eskip_code skip_u)

lemma skip_white_u_ge: "I i \<le> I (skip_white_u s n i)"
  using eskip_ge[of "I i" E_INIT s "I n"] by (simp add: eskip_code skip_u)

lemma skip_simple_u_ge: "I i \<le> I (skip_simple_u s n i)"
  using eskip_ge[of "I i" "E_SIMPLE [] 0 0" s "I n"] by (simp add: eskip_code skip_u)

lemma measure_scan_u:
  assumes "skip_white_u s n i < n"
  shows "nat_of_integer (I n - I (skip_white_u s n i + 1)) < nat_of_integer (I n - I i)"
    "skip_simple_u s n (skip_white_u s n i + 1) < n \<Longrightarrow>
      nat_of_integer (I n - I (skip_simple_u s n (skip_white_u s n i + 1) + 1)) < nat_of_integer (I n - I i)"
proof -
  have x: "I i \<le> I (skip_white_u s n i)"
    by (rule skip_white_u_ge)
  show "nat_of_integer (I n - I (skip_white_u s n i + 1)) < nat_of_integer (I n - I i)"
    using measure_succ_less(1)[OF x] assms by (simp add: I_succ I_less_iff)
  assume j: "skip_simple_u s n (skip_white_u s n i + 1) < n"
  have "I i \<le> I (skip_simple_u s n (skip_white_u s n i + 1))"
    using x skip_simple_u_ge[of "skip_white_u s n i + 1" s n] I_succ[OF assms] by simp
  then show "nat_of_integer (I n - I (skip_simple_u s n (skip_white_u s n i + 1) + 1)) < nat_of_integer (I n - I i)"
    using measure_succ_less(1) j by (simp add: I_succ I_less_iff)
qed

function fscan_u :: "(bytes \<Rightarrow> bool) \<Rightarrow> bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> sq \<Rightarrow> bool \<Rightarrow> bytes \<Rightarrow>
    (bytes \<times> bytes list) list \<Rightarrow> bytes \<Rightarrow> bytes list \<Rightarrow> uint \<times> bytes fpstate" where
  "fscan_u k s n i q m ts evs p fs = (let i = skip_white_u s n i in if i < n then (let c = bytes_at_u s i in
     case q of
       SQ_TUPLES \<Rightarrow> (if c = CHR ''('' then fscan_u k s n (i + 1) SQ_F1 m ts evs p []
         else if simple_c c then (let j = skip_simple_u s n (i + 1) in
           if j < n \<and> bytes_at_u s j = CHR ''('' then (let r = bytes_sub_u s i j in
             fscan_u k s n (j + 1) SQ_F1 (m \<and> r = p \<or> k r) ts evs r [])
           else (i, ev_st q m ts evs p fs))
         else (i, ev_st q m ts evs p fs))
     | SQ_AFTER \<Rightarrow> (if c = CHR '','' then fscan_u k s n (i + 1) SQ_FN m ts evs p fs
         else if c = CHR '')'' then fscan_u k s n (i + 1) SQ_TUPLES m ts (add_tuple m p fs evs) p []
         else (i, ev_st q m ts evs p fs))
     | _ \<Rightarrow> (if c = CHR '')'' \<and> q = SQ_F1 then fscan_u k s n (i + 1) SQ_TUPLES m ts (add_tuple m p [] evs) p []
         else if simple_c c then (let j = skip_simple_u s n (i + 1) in
           if j < n then (let d = bytes_at_u s j in
             if d = CHR '','' then fscan_u k s n (j + 1) SQ_FN m ts evs p (add_field m s i j fs)
             else if d = CHR '')'' then
               fscan_u k s n (j + 1) SQ_TUPLES m ts (add_tuple m p (add_field m s i j fs) evs) p []
             else if d = CHR '' '' \<or> d = CHR 0x09 \<or> d = CHR 0x0A \<or> d = CHR 0x0D then
               fscan_u k s n (j + 1) SQ_AFTER m ts evs p (add_field m s i j fs)
             else (i, ev_st q m ts evs p fs))
           else (i, ev_st q m ts evs p fs))
         else (i, ev_st q m ts evs p fs)))
   else (i, ev_st q m ts evs p fs))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(k, s, n, i, q, m, ts, evs, p, fs). nat_of_integer (I n - I i))")
    (simp_all add: measure_scan_u)

declare fscan_u.simps[simp del]

lemma eloop_tok:
  assumes "I x < I n" "elex_step s b (I x) (bytes_at s (I x)) E_INIT = R_TOK t pos E_INIT"
    "efeed k t pos p sp acc = (acc, p')" "start pos p' sp = sp"
  shows "eloop k s (I n) b (I x) E_INIT p sp acc = eloop k s (I n) b (I x + 1) E_INIT p' sp acc"
  using assms by (subst eloop.simps) simp

text \<open>An unquoted string, followed by white space or by a token of one character.\<close>

lemma eloop_str:
  assumes xn: "x < n" and c: "simple_c (bytes_at s (I x))" and j: "j = skip_simple_u s n (x + 1)" "j < n"
    and f1: "efeed k (T_STR (bytes_sub_u s x j)) (b + I x) P sp acc = (acc, P1)" "\<And>pos. start pos P1 sp = sp"
    and d: "isWhiteSpace (bytes_at s (I j)) \<and> P2 = P1 \<or>
      elex_init (b + I j) (I j) (bytes_at s (I j)) = R_TOK t (b + I j) E_INIT \<and>
      efeed k t (b + I j) P1 sp acc = (acc, P2) \<and> start (b + I j) P2 sp = sp"
  shows "eloop k s (I n) b (I x) E_INIT P sp acc = eloop k s (I n) b (I j + 1) E_INIT P2 sp acc"
proof -
  have Ix1: "I (x + 1) = I x + 1"
    using xn by (rule I_succ)
  have jn: "I j < I n"
    using j(2) by (simp add: I_less_iff)
  have sc: "isSimpleChar (bytes_at s (I x))"
    using c simple_c_isSimpleChar by blast
  have nw: "\<not> isWhiteSpace (bytes_at s (I x))"
    using c by (auto simp: isWhiteSpace_def)
  have step1: "eloop k s (I n) b (I x) E_INIT P sp acc =
      eloop k s (I n) b (I x + 1) (E_SIMPLE [] (I x) (b + I x)) P sp acc"
    using xn sc nw by (subst eloop.simps) (simp add: I_less_iff elex_step_def elex_init_simple)
  have step2: "eloop k s (I n) b (I x + 1) (E_SIMPLE [] (I x) (b + I x)) P sp acc =
      eloop k s (I n) b (I j) (E_SIMPLE [] (I x) (b + I x)) P sp acc"
    by (subst eloop_eskip) (simp add: eskip_code j skip_u Ix1)
  let ?d = "bytes_at s (I j)"
  let ?m = "T_STR (mk_str [] s (I x) (I j))"
  have nsd: "\<not> isSimpleChar ?d" "?d \<noteq> CHR 0x22"
    using d by (auto simp: isSimpleChar_def isWhiteSpace_def elex_init_def split: if_splits)
  have E: "elex_step s b (I j) ?d (E_SIMPLE [] (I x) (b + I x)) = close_tok ?m (b + I x) (elex_init (b + I j) (I j) ?d)"
    using nsd by (simp add: elex_step_def)
  have m: "?m = T_STR (bytes_sub_u s x j)"
    by (simp add: mk_str_def bytes_sub_u_def)
  have "eloop k s (I n) b (I j) (E_SIMPLE [] (I x) (b + I x)) P sp acc = eloop k s (I n) b (I j + 1) E_INIT P2 sp acc"
  proof (cases "isWhiteSpace ?d")
    case True
    then have "elex_init (b + I j) (I j) ?d = R_NEXT E_INIT"
      by (simp add: elex_init_def)
    moreover have "P2 = P1"
      using d True by (auto simp: elex_init_def)
    ultimately show ?thesis
      using jn f1 by (subst eloop.simps) (simp add: E close_tok_def m)
  next
    case False
    then show ?thesis
      using d jn f1 by (subst eloop.simps) (simp add: E close_tok_def m)
  qed
  then show ?thesis
    using step1 step2 by simp
qed

lemma start_ev_st[simp]: "start pos (Some (ev_st q m ts evs p fs)) sp = sp"
  by (cases q) (simp_all add: start_def)

lemma fscan_eloop: "(q = SQ_F1 \<longrightarrow> fs = []) \<Longrightarrow>
  eloop k s (I n) b (I i) E_INIT (Some (ev_st q m ts evs p fs)) sp acc =
  (case fscan_u k s n i q m ts evs p fs of (j, P) \<Rightarrow> eloop k s (I n) b (I j) E_INIT (Some P) sp acc)"
proof (induction "nat_of_integer (I n - I i)" arbitrary: i q m evs p fs rule: less_induct)
  case less
  define x where "x = skip_white_u s n i"
  define j where "j = skip_simple_u s n (x + 1)"
  have W: "eloop k s (I n) b (I i) E_INIT P sp acc = eloop k s (I n) b (I x) E_INIT P sp acc" for P
    unfolding x_def by (rule eloop_white)
  have ge: "I i \<le> I x"
    unfolding x_def by (rule skip_white_u_ge)
  have IH: "eloop k s (I n) b (I y + 1) E_INIT (Some (ev_st q' m' ts evs' p' fs')) sp acc =
      (case fscan_u k s n (y + 1) q' m' ts evs' p' fs' of (j, P) \<Rightarrow> eloop k s (I n) b (I j) E_INIT (Some P) sp acc)"
    if "I i \<le> I y" "y < n" "q' = SQ_F1 \<longrightarrow> fs' = []" for y q' m' evs' p' fs'
    using less(1)[of "y + 1" q' fs'] measure_succ_less(1)[OF that(1)] that(2,3) by (simp add: I_succ I_less_iff)
  let ?c = "bytes_at s (I x)" and ?d = "bytes_at s (I j)" and ?r = "bytes_sub_u s x j"
  let ?E = "\<lambda>i q m evs p fs. eloop k s (I n) b (I i) E_INIT (Some (ev_st q m ts evs p fs)) sp acc"
  let ?F = "\<lambda>i q m evs p fs. case fscan_u k s n i q m ts evs p fs of (j, P) \<Rightarrow>
    eloop k s (I n) b (I j) E_INIT (Some P) sp acc"
  show ?case
  proof (cases "x < n")
    case False
    then show ?thesis
      by (simp add: fscan_u.simps[of k s n i q] Let_def W x_def[symmetric])
  next
    case xn: True
    then have xn': "I x < I n"
      by (simp add: I_less_iff)
    have ij: "I i \<le> I j"
      using skip_simple_u_ge[of "x + 1" s n] ge I_succ[OF xn] unfolding j_def by simp
    have tok: "?E i q m evs p fs = ?F (x + 1) q' m evs' p fs'"
      if "elex_init (b + I x) (I x) ?c = R_TOK t (b + I x) E_INIT"
        "fstep k t (ev_st q m ts evs p fs) = Some ([], ev_st q' m ts evs' p fs')" "q' = SQ_F1 \<longrightarrow> fs' = []"
      for t q' evs' fs'
    proof -
      have "\<not> isWhiteSpace ?c"
        using that(1) by (auto simp: elex_init_def)
      then have "eloop k s (I n) b (I x) E_INIT (Some (ev_st q m ts evs p fs)) sp acc =
          eloop k s (I n) b (I x + 1) E_INIT (Some (ev_st q' m ts evs' p fs')) sp acc"
        using that(1,2) by (intro eloop_tok[OF xn', where t = t]) (simp_all add: efeed_def elex_step_def)
      then show ?thesis
        unfolding W using IH[OF ge xn that(3)] by simp
    qed
    have str: "?E i q m evs p fs = ?F (j + 1) q' m' evs' p' fs'"
      if "simple_c ?c" "j < n" "fstep k (T_STR ?r) (ev_st q m ts evs p fs) = Some ([], P1)"
        "\<And>pos. start pos (Some P1) sp = sp"
        "isWhiteSpace ?d \<and> ev_st q' m' ts evs' p' fs' = P1 \<or>
         elex_init (b + I j) (I j) ?d = R_TOK t (b + I j) E_INIT \<and>
         fstep k t P1 = Some ([], ev_st q' m' ts evs' p' fs')" "q' = SQ_F1 \<longrightarrow> fs' = []"
      for t P1 q' m' evs' p' fs'
      unfolding W using that IH[OF ij that(2,6)]
      by (subst eloop_str[OF xn that(1) j_def that(2), where t = t and ?P1.0 = "Some P1" and
            ?P2.0 = "Some (ev_st q' m' ts evs' p' fs')"]) (auto simp: efeed_def)
    define sc where "sc = simple_c ?c"
    note F = fscan_u.simps[of k s n i q m ts evs p fs, unfolded Let_def x_def[symmetric] j_def[symmetric]
      bytes_at_u_def, folded sc_def]
    have stay: "?E i q m evs p fs = eloop k s (I n) b (I x) E_INIT (Some (ev_st q m ts evs p fs)) sp acc"
      by (rule W)
    note elex = elex_init_def isWhiteSpace_def
    have field: ?thesis if q: "q = SQ_F1 \<and> fs = [] \<or> q = SQ_FN" and nr: "\<not> (?c = CHR '')'' \<and> q = SQ_F1)"
    proof -
      let ?P1 = "ev_st SQ_AFTER m ts evs p (add_field m s x j fs)"
      have s1: "fstep k (T_STR ?r) (ev_st q m ts evs p fs) = Some ([], ?P1)"
        using q by (auto simp: add_field_def)
      consider (comma) "sc" "j < n" "?d = CHR '',''" | (rp) "sc" "j < n" "?d = CHR '')''"
        | (ws) "sc" "j < n" "isWhiteSpace ?d"
        | (other) "\<not> (sc \<and> j < n \<and> (?d = CHR '','' \<or> ?d = CHR '')'' \<or> isWhiteSpace ?d))"
        by blast
      then show ?thesis
      proof cases
        case comma
        have "fscan_u k s n i q m ts evs p fs = fscan_u k s n (j + 1) SQ_FN m ts evs p (add_field m s x j fs)"
          unfolding F using q nr comma xn by (elim disjE) simp_all
        moreover have "fstep k T_COMMA ?P1 = Some ([], ev_st SQ_FN m ts evs p (add_field m s x j fs))"
          by simp
        moreover have "elex_init (b + I j) (I j) ?d = R_TOK T_COMMA (b + I j) E_INIT"
          using comma(3) by (simp add: elex)
        ultimately show ?thesis
          using str[OF comma(1)[unfolded sc_def] comma(2) s1 start_ev_st, of SQ_FN m evs p "add_field m s x j fs"]
          by (metis sq.distinct(9))
      next
        case rp
        have "fscan_u k s n i q m ts evs p fs =
            fscan_u k s n (j + 1) SQ_TUPLES m ts (add_tuple m p (add_field m s x j fs) evs) p []"
          unfolding F using q nr rp xn by (elim disjE) simp_all
        moreover have "fstep k T_RPAREN ?P1 =
            Some ([], ev_st SQ_TUPLES m ts (add_tuple m p (add_field m s x j fs) evs) p [])"
          by (simp add: add_tuple_def)
        moreover have "elex_init (b + I j) (I j) ?d = R_TOK T_RPAREN (b + I j) E_INIT"
          using rp(3) by (simp add: elex)
        ultimately show ?thesis
          using str[OF rp(1)[unfolded sc_def] rp(2) s1 start_ev_st,
              of SQ_TUPLES m "add_tuple m p (add_field m s x j fs) evs" p "[]"]
          by metis
      next
        case ws
        have "?d \<noteq> CHR '',''" "?d \<noteq> CHR '')''"
          using ws(3) by (auto simp: isWhiteSpace_def)
        then have "fscan_u k s n i q m ts evs p fs = fscan_u k s n (j + 1) SQ_AFTER m ts evs p (add_field m s x j fs)"
          unfolding F using q nr ws xn by (elim disjE) (simp_all add: isWhiteSpace_def)
        then show ?thesis
          using str[OF ws(1)[unfolded sc_def] ws(2) s1 start_ev_st, of SQ_AFTER m evs p "add_field m s x j fs"] ws(3)
          by simp
      next
        case other
        then have "fscan_u k s n i q m ts evs p fs = (x, ev_st q m ts evs p fs)"
          unfolding F using q nr xn by (elim disjE) (simp_all add: isWhiteSpace_def)
        then show ?thesis
          using stay by simp
      qed
    qed
    show ?thesis
    proof (cases q)
      case SQ_TUPLES
      consider (lp) "?c = CHR ''(''" | (name) "?c \<noteq> CHR ''(''" "sc" "j < n" "?d = CHR ''(''"
        | (other) "?c \<noteq> CHR ''(''" "\<not> (sc \<and> j < n \<and> ?d = CHR ''('')"
        by blast
      then show ?thesis
      proof cases
        case lp
        then have "fscan_u k s n i q m ts evs p fs = fscan_u k s n (x + 1) SQ_F1 m ts evs p []"
          unfolding F using SQ_TUPLES xn by simp
        then show ?thesis
          using tok[of T_LPAREN SQ_F1 evs "[]"] SQ_TUPLES lp by (simp add: elex)
      next
        case name
        let ?m = "m \<and> ?r = p \<or> k ?r"
        let ?P1 = "if ?m then F_NAME ts evs ?r else F_SKIP ts evs"
        have eq: "fscan_u k s n i q m ts evs p fs = fscan_u k s n (j + 1) SQ_F1 ?m ts evs ?r []"
          unfolding F using SQ_TUPLES name xn by simp
        have s1: "fstep k (T_STR ?r) (ev_st q m ts evs p fs) = Some ([], ?P1)"
          using SQ_TUPLES by (simp add: fname_def)
        have s2: "fstep k T_LPAREN ?P1 = Some ([], ev_st SQ_F1 ?m ts evs ?r [])"
          by simp
        have e: "elex_init (b + I j) (I j) ?d = R_TOK T_LPAREN (b + I j) E_INIT"
          using name(4) by (simp add: elex)
        have st: "start pos (Some ?P1) sp = sp" for pos
          by (simp add: start_def)
        show ?thesis
          unfolding eq by (rule str[OF name(2)[unfolded sc_def] name(3) s1 st disjI2[OF conjI[OF e s2]]]) simp
      next
        case other
        then have "fscan_u k s n i q m ts evs p fs = (x, ev_st q m ts evs p fs)"
          unfolding F using SQ_TUPLES xn by auto
        then show ?thesis
          using stay by simp
      qed
    next
      case SQ_AFTER
      consider (comma) "?c = CHR '',''" | (rp) "?c = CHR '')''" | (other) "?c \<noteq> CHR '',''" "?c \<noteq> CHR '')''"
        by blast
      then show ?thesis
      proof cases
        case comma
        then show ?thesis
          using tok[of T_COMMA SQ_FN evs fs] SQ_AFTER xn unfolding F by (simp add: elex)
      next
        case rp
        then show ?thesis
          using tok[of T_RPAREN SQ_TUPLES "add_tuple m p fs evs" "[]"] SQ_AFTER xn
          unfolding F by (simp add: elex add_tuple_def)
      next
        case other
        then show ?thesis
          using stay SQ_AFTER xn unfolding F by simp
      qed
    next
      case SQ_F1
      then have fs: "fs = []"
        using less(2) by simp
      show ?thesis
      proof (cases "?c = CHR '')''")
        case True
        then show ?thesis
          using tok[of T_RPAREN SQ_TUPLES "add_tuple m p [] evs" "[]"] SQ_F1 xn
          unfolding F by (simp add: elex add_tuple_def)
      next
        case False
        then show ?thesis
          using field SQ_F1 fs by blast
      qed
    next
      case SQ_FN
      then show ?thesis
        using field by blast
    qed
  qed
qed

lemma fscan_u_ge: "I i \<le> I (fst (fscan_u k s n i q m ts evs p fs))"
proof (induction "nat_of_integer (I n - I i)" arbitrary: i q m evs p fs rule: less_induct)
  case less
  define x where "x = skip_white_u s n i"
  define j where "j = skip_simple_u s n (x + 1)"
  have ge: "I i \<le> I x"
    unfolding x_def by (rule skip_white_u_ge)
  have IH: "I i \<le> I (fst (fscan_u k s n (y + 1) q' m' ts evs' p' fs'))" if "I i \<le> I y" "y < n" for y q' m' evs' p' fs'
  proof -
    have "I y + 1 \<le> I (fst (fscan_u k s n (y + 1) q' m' ts evs' p' fs'))"
      using less[of "y + 1" q'] measure_succ_less(1)[OF that(1)] that(2) by (simp add: I_succ I_less_iff)
    then show ?thesis
      using that(1) by simp
  qed
  have gej: "I i \<le> I j" if "x < n"
    using skip_simple_u_ge[of "x + 1" s n] ge I_succ[OF that] unfolding j_def by simp
  show ?case
    by (subst fscan_u.simps) (cases q; auto simp: Let_def x_def[symmetric] j_def[symmetric] intro!: IH ge gej)
qed

definition scan_prefix :: "(bytes \<Rightarrow> bool) \<Rightarrow> bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> bytes fpstate option \<Rightarrow>
    uint \<times> bytes fpstate option" where
  "scan_prefix k s n i P = (let scan = (\<lambda>q m ts evs p fs. map_prod id Some (fscan_u k s n i q m ts evs p fs)) in
     case P of
       Some (F_TUPLES ts evs p) \<Rightarrow> scan SQ_TUPLES True ts evs p []
     | Some (F_FIELD1 ts evs p) \<Rightarrow> scan SQ_F1 True ts evs p []
     | Some (F_AFTER ts evs p fs) \<Rightarrow> scan SQ_AFTER True ts evs p fs
     | Some (F_FIELDN ts evs p fs) \<Rightarrow> scan SQ_FN True ts evs p fs
     | Some (F_SKIP ts evs) \<Rightarrow> scan SQ_TUPLES False ts evs ts []
     | Some (F_SFIELD1 ts evs) \<Rightarrow> scan SQ_F1 False ts evs ts []
     | Some (F_SAFTER ts evs) \<Rightarrow> scan SQ_AFTER False ts evs ts []
     | Some (F_SFIELDN ts evs) \<Rightarrow> scan SQ_FN False ts evs ts []
     | _ \<Rightarrow> (i, P))"

lemma scan_prefix_ge: "I i \<le> I (fst (scan_prefix k s n i P))"
  using fscan_u_ge[of i k s n] by (simp add: scan_prefix_def Let_def split: option.split fpstate.split)

lemma scan_prefix_eloop: "eloop k s (I n) b (I i) E_INIT P sp acc =
  (case scan_prefix k s n i P of (j, P') \<Rightarrow> eloop k s (I n) b (I j) E_INIT P' sp acc)"
proof -
  have *: "eloop k s (I n) b (I i) E_INIT (Some (ev_st q m ts evs p fs)) sp acc =
    (case map_prod id Some (fscan_u k s n i q m ts evs p fs) of (j, P') \<Rightarrow> eloop k s (I n) b (I j) E_INIT P' sp acc)"
    if "q = SQ_F1 \<longrightarrow> fs = []" for q m ts evs p fs
    using that by (subst fscan_eloop) (simp_all add: case_prod_beta)
  show ?thesis
    using *[of SQ_TUPLES _ True] *[of SQ_F1 "[]" True] *[of SQ_AFTER _ True] *[of SQ_FN _ True]
      *[of SQ_TUPLES "[]" False] *[of SQ_F1 "[]" False] *[of SQ_AFTER "[]" False] *[of SQ_FN "[]" False]
    by (simp add: scan_prefix_def Let_def split: option.split fpstate.split)
qed

lemma scan_prefix_ge_eq: "(x, y) = scan_prefix k s n i p \<Longrightarrow> I i \<le> I x"
  using scan_prefix_ge[of i k s n p] by (metis fst_conv)

subsection \<open>The loop over a chunk\<close>

text \<open>The loop of @{const floop} with machine-word indices; indices are converted to integers only
  where a token or a state records them.  Before lexing a token in state @{const E_INIT}, it skips
  what @{const scan_prefix} can scan.\<close>

lemma eskip_u_ge: "I i \<le> I (eskip_u l s n i)"
  unfolding eskip_u by (rule eskip_ge)

lemma measure_eskip_u:
  "I i \<le> I i0 \<Longrightarrow> eskip_u l s n i0 < n \<Longrightarrow>
    nat_of_integer (I n - I (eskip_u l s n i0 + 1)) < nat_of_integer (I n - I i)"
  "I i \<le> I i0 \<Longrightarrow> eskip_u l s n i0 < n \<Longrightarrow> eskip_u l' s n (eskip_u l s n i0 + 1) < n \<Longrightarrow>
    nat_of_integer (I n - I (eskip_u l' s n (eskip_u l s n i0 + 1) + 1)) < nat_of_integer (I n - I i)"
proof -
  show "nat_of_integer (I n - I (eskip_u l s n i0 + 1)) < nat_of_integer (I n - I i)"
    if "I i \<le> I i0" "eskip_u l s n i0 < n"
    using measure_succ_less(1)[OF order_trans[OF that(1) eskip_u_ge[of i0 l s n]]] that(2)
    by (simp add: I_succ I_less_iff)
  show "nat_of_integer (I n - I (eskip_u l' s n (eskip_u l s n i0 + 1) + 1)) < nat_of_integer (I n - I i)"
    if "I i \<le> I i0" and x: "eskip_u l s n i0 < n" and j: "eskip_u l' s n (eskip_u l s n i0 + 1) < n"
    using measure_succ_less(2)[OF order_trans[OF that(1) eskip_u_ge[of i0 l s n]],
        of "I (eskip_u l' s n (eskip_u l s n i0 + 1))" "I n"]
      eskip_u_ge[of "eskip_u l s n i0 + 1" l' s n] j x
    by (simp add: I_succ I_less_iff)
qed

function floop_u :: "(bytes \<Rightarrow> bool) \<Rightarrow> bytes \<Rightarrow> uint \<Rightarrow> integer \<Rightarrow> uint \<Rightarrow> elstate \<Rightarrow>
  bytes fpstate option \<Rightarrow> integer \<Rightarrow> out list \<Rightarrow> out list \<times> elstate \<times> bytes fpstate option \<times> integer" where
  "floop_u k s n b i l p sp acc = (case l of
     E_INIT \<Rightarrow> (case scan_prefix k s n i p of (i, p) \<Rightarrow> let i = eskip_u E_INIT s n i in
       if i < n then (let c = bytes_at_u s i; ii = I i in
         if simple_c c then (let tp = idx_add b ii; j = eskip_u (E_SIMPLE [] ii tp) s n (i + 1); jj = I j in
           if j < n then (let c' = bytes_at_u s j in
             if c' = CHR 0x22 \<and> is_r [] s ii jj then floop_u k s n b (j + 1) (E_QUOTED [] (idx_succ jj) tp) p sp acc
             else (let t = T_STR (bytes_sub_u s i j) in case elex_init (idx_add b jj) jj c' of
                 R_NEXT l' \<Rightarrow> (case efeed k t tp p sp acc of (acc', p') \<Rightarrow>
                   floop_u k s n b (j + 1) l' p' (start tp p' sp) acc')
               | R_TOK t' tp' l' \<Rightarrow> (case efeed k t tp p sp acc of (acc', p') \<Rightarrow>
                   case efeed k t' tp' p' (start tp p' sp) acc' of (acc'', p'') \<Rightarrow>
                     floop_u k s n b (j + 1) l' p'' (start tp' p'' (start tp p' sp)) acc'')
               | _ \<Rightarrow> (case efeed k t tp p sp acc of (acc', p') \<Rightarrow>
                   floop_u k s n b (j + 1) E_INIT None sp (echar_err (idx_add b jj) c' p' acc'))))
           else (acc, E_SIMPLE [] ii tp, p, sp))
         else (case elex_init (idx_add b ii) ii c of
             R_NEXT l' \<Rightarrow> floop_u k s n b (i + 1) l' p sp acc
           | R_TOK t tp l' \<Rightarrow> (case efeed k t tp p sp acc of (acc', p') \<Rightarrow>
               floop_u k s n b (i + 1) l' p' (start tp p' sp) acc')
           | _ \<Rightarrow> floop_u k s n b (i + 1) E_INIT None sp (echar_err (idx_add b ii) c p acc)))
       else (acc, E_INIT, p, sp))
   | _ \<Rightarrow> (let i = eskip_u l s n i in if i < n then (let ii = I i; c = bytes_at_u s i in case elex_step s b ii c l of
       R_SAME \<Rightarrow> floop_u k s n b (i + 1) l p sp acc
     | R_NEXT l' \<Rightarrow> floop_u k s n b (i + 1) l' p sp acc
     | R_TOK t tp l' \<Rightarrow> (case efeed k t tp p sp acc of (acc', p') \<Rightarrow> floop_u k s n b (i + 1) l' p' (start tp p' sp) acc')
     | R_TOK2 t tp t' tp' l' \<Rightarrow> (case efeed k t tp p sp acc of (acc', p') \<Rightarrow>
         case efeed k t' tp' p' (start tp p' sp) acc' of (acc'', p'') \<Rightarrow>
           floop_u k s n b (i + 1) l' p'' (start tp' p'' (start tp p' sp)) acc'')
     | R_TOK_ERR t tp \<Rightarrow> (case efeed k t tp p sp acc of (acc', p') \<Rightarrow>
         floop_u k s n b (i + 1) E_INIT None sp (echar_err (idx_add b ii) c p' acc'))
     | R_ERR \<Rightarrow> floop_u k s n b (i + 1) E_INIT None sp (echar_err (idx_add b ii) c p acc))
   else (acc, l, p, sp)))"
  by pat_completeness auto
termination
  apply (relation "measure (\<lambda>(k, s, n, b, i, l, p, sp, acc). nat_of_integer (I n - I i))")
  by (simp_all add: measure_eskip_u[OF order_refl] measure_eskip_u[OF scan_prefix_ge_eq])

declare floop_u.simps[simp del]


lemma floop_u: "floop_u k s n b i l p sp acc = floop k s (I n) b (I i) l p sp acc"
proof (induction "nat_of_integer (I n - I i)" arbitrary: i l p sp acc rule: less_induct)
  case less
  have IH: "floop_u k s n b (j + 1) l' p' sp' acc' = floop k s (I n) b (I j + 1) l' p' sp' acc'"
    if "I i \<le> I j" "I j < I n" for j l' p' sp' acc'
  proof -
    have "j < n"
      using that(2) by (simp only: I_less_iff)
    then show ?thesis
      using less[of "j + 1"] measure_succ_less(1)[OF that] by (simp add: I_succ)
  qed
  have other: "floop_u k s n b i l p sp acc = floop k s (I n) b (I i) l p sp acc" if "l \<noteq> E_INIT"
  proof (cases "eskip_u l s n i < n")
    case x: True
    show ?thesis
      apply (subst floop_u.simps, subst floop.simps)
      using that x
      by (cases l; simp only: elstate.case Let_def eskip_u[symmetric] idx_less_def I_less_iff
          bytes_at_u_def[symmetric] idx_succ_def; simp add: IH eskip_u_ge I_less_iff split: eres.splits prod.splits)
  next
    case False
    then show ?thesis
      apply (subst floop_u.simps, subst floop.simps)
      using that
      by (cases l; simp only: elstate.case Let_def eskip_u[symmetric] idx_less_def I_less_iff; simp)
  qed
  show ?case
  proof (cases "l = E_INIT")
    case l: True
    obtain i0 p0 where pre: "scan_prefix k s n i p = (i0, p0)"
      by (cases "scan_prefix k s n i p")
    have Ii0: "I i \<le> I i0"
      using scan_prefix_ge[of i k s n p] pre by simp
    have R: "floop k s (I n) b (I i) E_INIT p sp acc = floop k s (I n) b (I i0) E_INIT p0 sp acc"
      unfolding floop_eloop scan_prefix_eloop[of k s n b i p sp acc] pre by simp
    have "floop_u k s n b i E_INIT p sp acc = floop k s (I n) b (I i0) E_INIT p0 sp acc"
    proof (cases "eskip_u E_INIT s n i0 < n")
      case False
      then show ?thesis
        by (subst floop_u.simps, subst floop.simps)
          (simp only: elstate.case pre prod.case Let_def eskip_u[symmetric] idx_less_def I_less_iff; simp)
    next
      case x: True
      define xx where "xx = eskip_u E_INIT s n i0"
      have Ix: "I i \<le> I xx"
        unfolding xx_def using Ii0 eskip_u_ge by (rule order_trans)
      have succ: "idx_succ (I xx) = I (xx + 1)"
        using x I_succ by (simp add: xx_def idx_succ_def)
      define j where "j = eskip_u (E_SIMPLE [] (I xx) (idx_add b (I xx))) s n (xx + 1)"
      have Ij: "I i \<le> I j"
        using eskip_u_ge[of "xx + 1" "E_SIMPLE [] (I xx) (idx_add b (I xx))" s n] Ix succ
        unfolding j_def idx_succ_def by simp
      have E: "eskip E_INIT s (I n) (I i0) = I xx" "eskip (E_SIMPLE [] (I xx) (idx_add b (I xx))) s (I n)
          (idx_succ (I xx)) = I j"
        unfolding succ by (simp_all add: xx_def j_def eskip_u)
      show ?thesis
        apply (subst floop_u.simps, subst floop.simps)
        apply (simp only: elstate.case pre prod.case Let_def E xx_def[symmetric] j_def[symmetric] idx_less_def
            I_less_iff bytes_at_u_def[symmetric] bytes_sub_u_def)
        using x Ix Ij unfolding xx_def[symmetric]
        by (cases "j < n") (simp_all add: IH idx_succ_def I_less_iff split: eres.splits prod.splits)
    qed
    then show ?thesis
      unfolding l R .
  qed (rule other)
qed

text \<open>A chunk is scanned with machine-word indices if its length fits into a machine word, which
  it does in practice; otherwise with integer indices.\<close>

definition uint_bound :: integer where
  "uint_bound = 2 ^ dflt_size"

declare [[code drop: eloop]]

lemma eloop_native[code]: "eloop k s n b i l p sp acc = (if 0 \<le> i \<and> i \<le> n \<and> n < uint_bound
    then floop_u k s (Uint n) b (Uint i) l p sp acc else floop k s n b i l p sp acc)"
  by (auto simp: floop_u I_Uint uint_bound_def floop_eloop)

subsection \<open>Integer fields\<close>

text \<open>Decimal digits with machine-word indices; the value is an integer.\<close>

partial_function (tailrec) ddigits_u :: "bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> integer \<Rightarrow> integer" where
  "ddigits_u s n i acc = (if i < n then (let c = bytes_at_u s i in
     if CHR ''0'' \<le> c \<and> c \<le> CHR ''9'' then ddigits_u s n (i + 1) (acc * 10 + (integer_of_char c - 48))
     else if c = CHR ''_'' then ddigits_u s n (i + 1) acc
     else -1)
   else acc)"

declare ddigits_u.simps[code]

lemma ddigits_u: "ddigits_u s n i acc = ddigits s (I n) (I i) acc"
proof (induction "nat_of_integer (I n - I i)" arbitrary: i acc rule: less_induct)
  case less
  show ?case
    by (subst ddigits_u.simps, subst ddigits.simps)
      (auto simp: Let_def I_less_iff bytes_at_u_def I_succ[symmetric] less measure_I_succ)
qed

text \<open>A numeral of at most 18 digits fits into a machine word of at least 61 bits, so that its digits
  are accumulated in a machine word.  The constants are evaluated once, when the code is loaded.\<close>

definition uint_of_char :: "char \<Rightarrow> uint" where
  "uint_of_char c = uint_of_nat (of_char c)"

code_printing constant uint_of_char \<rightharpoonup> (OCaml) "Char.code"

definition uint_10 :: uint where "uint_10 = 10"
definition uint_18 :: uint where "uint_18 = 18"
definition uint_48 :: uint where "uint_48 = 48"

definition wide_words :: bool where
  "wide_words \<longleftrightarrow> 61 \<le> dflt_size"

lemma I_uint_of_char: "8 \<le> dflt_size \<Longrightarrow> I (uint_of_char c) = integer_of_char c"
  unfolding uint_of_char_def integer_of_char_def including integer.lifting apply transfer
  by (metis (mono_tags, opaque_lifting) Word.of_nat_unat char_of_char
    char_of_eq_iff eq_ucast_ucast_eq le_refl le_unat_uoi of_nat_of_char
    take_bit_tightened_less_eq_nat unsigned_ucast_eq word_of_nat_eq_iff)

lemma char_digit: "CHR ''0'' \<le> c \<Longrightarrow> c \<le> CHR ''9'' \<Longrightarrow> 48 \<le> integer_of_char c \<and> integer_of_char c \<le> 57"
proof -
  have k: "integer_of_char c = of_nat (of_char c)"
    by (simp add: integer_of_char_def of_nat_of_char)
  assume "CHR ''0'' \<le> c" "c \<le> CHR ''9''"
  then show ?thesis
    unfolding k by (simp add: less_eq_char_def)
qed

partial_function (tailrec) ddigits_w :: "bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> uint option" where
  "ddigits_w s n i acc = (if i < n then (let c = bytes_at_u s i in
     if CHR ''0'' \<le> c \<and> c \<le> CHR ''9'' then ddigits_w s n (i + 1) (acc * uint_10 + (uint_of_char c - uint_48))
     else if c = CHR ''_'' then ddigits_w s n (i + 1) acc
     else None)
   else Some acc)"

declare ddigits_w.simps[code]

lemma ddigits_nonneg: "0 \<le> acc \<Longrightarrow> 0 \<le> ddigits s n i acc \<or> ddigits s n i acc = -1"
proof (induction s n i acc rule: ddigits.induct)
  case (1 s n i acc)
  show ?case
  proof (cases "i < n")
    case True
    show ?thesis
      using 1 True char_digit[of "bytes_at s i"] unfolding ddigits.simps[of s n i acc]
      by (auto simp: Let_def)
  qed (use 1 in \<open>simp add: ddigits.simps[of s n i acc]\<close>)
qed

lemma arith1: "(a + 1) * 10 * p \<le> W \<Longrightarrow> (1::integer) \<le> p \<Longrightarrow> 0 \<le> a \<Longrightarrow> a * 10 + 9 < W"
  including integer.lifting by transfer (smt (verit) mult_less_cancel_left2)

lemma arith2: "(a + 1) * 10 * p \<le> W \<Longrightarrow> 0 \<le> d \<Longrightarrow> d \<le> 9 \<Longrightarrow> (0::integer) \<le> p \<Longrightarrow> (a * 10 + d + 1) * p \<le> W"
proof -
  assume *: "(a + 1) * 10 * p \<le> W" "0 \<le> d" "d \<le> 9" "0 \<le> p"
  have "a * 10 + d + 1 \<le> (a + 1) * 10"
    using *(3) including integer.lifting by transfer simp
  then have "(a * 10 + d + 1) * p \<le> (a + 1) * 10 * p"
    using *(4) by (rule mult_right_mono)
  then show ?thesis
    using *(1) by (rule order_trans)
qed

lemma arith3: "(a + 1) * 10 * p \<le> W \<Longrightarrow> 0 \<le> a \<Longrightarrow> (0::integer) \<le> p \<Longrightarrow> (a + 1) * p \<le> W"
proof -
  assume *: "(a + 1) * 10 * p \<le> W" "0 \<le> a" "0 \<le> p"
  have "0 \<le> (a + 1) * p"
    using * by simp
  then have "(a + 1) * p \<le> (a + 1) * 10 * p"
    including integer.lifting by transfer (simp add: algebra_simps)
  then show ?thesis
    using *(1) by (rule order_trans)
qed

text \<open>The accumulator does not overflow as long as the accumulator, completed by the digits still to
  come, stays below the words' range.\<close>

lemma ddigits_w:
  assumes "61 \<le> dflt_size" "(I acc + 1) * 10 ^ nat_of_integer (I n - I i) \<le> 2 ^ dflt_size"
  shows "map_option I (ddigits_w s n i acc) = (let r = ddigits s (I n) (I i) (I acc) in if r < 0 then None else Some r)"
  using assms(2)
proof (induction "nat_of_integer (I n - I i)" arbitrary: i acc rule: less_induct)
  case less
  have w8: "8 \<le> dflt_size"
    using assms(1) by simp
  have w61: "(2 :: integer) ^ 61 \<le> 2 ^ dflt_size"
    using assms(1) by (rule power_increasing) simp
  have I10: "I uint_10 = 10" and I48: "I uint_48 = 48"
    using w61 unfolding uint_10_def uint_48_def by (simp_all add: I_numeral)
  show ?case
  proof (cases "i < n")
    case False
    then show ?thesis
      using I_nonneg[of acc] by (simp add: ddigits_w.simps[of s n i acc] ddigits.simps[of s "I n" "I i" "I acc"] I_less_iff)
  next
    case i: True
    define r' where "r' = nat_of_integer (I n - I (i + 1))"
    have Isucc: "I (i + 1) = I i + 1"
      using i by (rule I_succ)
    have rem: "nat_of_integer (I n - I i) = Suc r'"
      using i unfolding r'_def Isucc I_less_iff[symmetric] by (simp add: integer_simps)
    have inv: "(I acc + 1) * 10 * 10 ^ r' \<le> 2 ^ dflt_size"
      using less.prems unfolding rem by (simp add: algebra_simps)
    have p1: "(1 :: integer) \<le> 10 ^ r'"
      by simp
    have meas: "nat_of_integer (I n - I (i + 1)) < nat_of_integer (I n - I i)"
      unfolding rem r'_def[symmetric] by simp
    let ?c = "bytes_at_u s i"
    show ?thesis
    proof (cases "CHR ''0'' \<le> ?c \<and> ?c \<le> CHR ''9''")
      case d: True
      define dd where "dd = integer_of_char ?c - 48"
      have cd: "48 \<le> integer_of_char ?c" "integer_of_char ?c \<le> 57"
        using char_digit d by blast+
      have dr: "0 \<le> dd" "dd \<le> 9"
        using cd unfolding dd_def by (simp_all add: diff_le_eq)
      have Ic: "I (uint_of_char ?c) = integer_of_char ?c"
        using w8 by (rule I_uint_of_char)
      have sub: "I (uint_of_char ?c - uint_48) = dd"
        using cd by (subst I_minus) (simp_all add: I_le_iff[symmetric] Ic I48 dd_def)
      have lt1: "I acc * 10 + 9 < 2 ^ dflt_size"
        using arith1[OF inv p1 I_nonneg] .
      have mul: "I (acc * uint_10) = I acc * 10"
        using lt1 by (subst I_mult) (simp_all add: I10)
      have add: "I (acc * uint_10 + (uint_of_char ?c - uint_48)) = I acc * 10 + dd"
        using lt1 dr by (subst I_add) (simp_all add: mul sub)
      have inv': "(I (acc * uint_10 + (uint_of_char ?c - uint_48)) + 1) * 10 ^ nat_of_integer (I n - I (i + 1))
          \<le> 2 ^ dflt_size"
        unfolding add r'_def[symmetric] using arith2[OF inv dr] by simp
      show ?thesis
        using less(1)[OF meas inv'] i d
        by (simp add: ddigits_w.simps[of s n i acc] ddigits.simps[of s "I n" "I i" "I acc"] I_less_iff
            bytes_at_u_def[symmetric] Let_def Isucc add dd_def)
    next
      case nd: False
      show ?thesis
      proof (cases "?c = CHR ''_''")
        case u: True
        have inv': "(I acc + 1) * 10 ^ nat_of_integer (I n - I (i + 1)) \<le> 2 ^ dflt_size"
          unfolding r'_def[symmetric] using arith3[OF inv I_nonneg] by simp
        show ?thesis
          using less(1)[OF meas inv'] i nd u
          by (simp add: ddigits_w.simps[of s n i acc] ddigits.simps[of s "I n" "I i" "I acc"] I_less_iff
              bytes_at_u_def[symmetric] Let_def Isucc)
      next
        case nu: False
        show ?thesis
          using i nd nu by (auto simp: ddigits_w.simps[of s n i acc] ddigits.simps[of s "I n" "I i" "I acc"]
              I_less_iff bytes_at_u_def[symmetric] Let_def)
      qed
    qed
  qed
qed

text \<open>A field of at most 256 bytes, all of which a short decimal numeral may use.\<close>

definition iunsigned_u :: "bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> integer option" where
  "iunsigned_u s n i = (if i < n \<and> CHR ''1'' \<le> bytes_at_u s i \<and> bytes_at_u s i \<le> CHR ''9'' then
      (if wide_words \<and> n - i \<le> uint_18 then map_option integer_of_uint (ddigits_w s n i 0)
       else (let r = ddigits_u s n i 0 in if r < 0 then None else Some r))
    else (case ibbase_of s (I n) (I i) of (b, j) \<Rightarrow> inat_of_digits s (I n) b j))"

lemma iunsigned_u: "I n \<le> 256 \<Longrightarrow> iunsigned_u s n i = iunsigned s (I n) (I i)"
proof -
  assume n: "I n \<le> 256"
  have w: "map_option I (ddigits_w s n i 0) = (let r = ddigits s (I n) (I i) 0 in if r < 0 then None else Some r)"
    if "i < n" "wide_words" "n - i \<le> uint_18"
  proof -
    have d: "61 \<le> dflt_size"
      using that(2) by (simp add: wide_words_def)
    have w61: "(2 :: integer) ^ 61 \<le> 2 ^ dflt_size"
      using d by (rule power_increasing) simp
    have I18: "I uint_18 = 18"
      using w61 unfolding uint_18_def by (simp add: I_numeral)
    have le: "I n - I i \<le> 18"
      using that(1,3) I_minus[of i n] I_le_iff[of "n - i" uint_18] by (simp add: I18 less_imp_le)
    have "(10 :: integer) ^ nat_of_integer (I n - I i) \<le> 10 ^ 18"
      using le by (intro power_increasing) (simp_all add: integer_simps)
    also have "\<dots> \<le> 2 ^ 61"
      by simp
    finally have "(I 0 + 1) * 10 ^ nat_of_integer (I n - I i) \<le> 2 ^ dflt_size"
      using w61 by (simp add: I_zero)
    then show ?thesis
      using ddigits_w[OF d] by (simp add: I_zero)
  qed
  show ?thesis
    using n I_nonneg[of i] w by (auto simp: iunsigned_u_def iunsigned_code I_less_iff bytes_at_u_def ddigits_u Let_def)
qed

definition ibint_of_u :: "bytes \<Rightarrow> uint \<Rightarrow> integer option" where
  "ibint_of_u s n = (if 0 < n then
       (let c = bytes_at_u s 0 in
        if c = CHR ''-'' then map_option uminus (iunsigned_u s n 1)
        else if c = CHR ''+'' then iunsigned_u s n 1
        else iunsigned_u s n 0)
     else None)"

definition field_bound :: integer where
  "field_bound = min 257 uint_bound"

declare [[code drop: ibint_of]]

lemma ibint_of_native[code]: "ibint_of s = (let n = bytes_length s in
     if n < field_bound then ibint_of_u s (bytes_length_u s)
     else if 0 < n then
       (let c = bytes_at s 0 in
        if c = CHR ''-'' then map_option uminus (iunsigned s n 1)
        else if c = CHR ''+'' then iunsigned s n 1
        else iunsigned s n 0)
     else None)"
proof -
  have n: "0 \<le> bytes_length s"
    by (simp add: bytes_length_def integer_of_nat_eq_of_nat)
  have "ibint_of_u s (bytes_length_u s) = ibint_of s" if "bytes_length s < field_bound"
  proof -
    have u: "I (bytes_length_u s) = bytes_length s"
      using n that by (simp add: bytes_length_u_def I_Uint field_bound_def uint_bound_def)
    have le: "I (bytes_length_u s) \<le> 256"
      using that unfolding u field_bound_def by (simp add: integer_less_iff integer_less_eq_iff)
    have p: "0 < bytes_length_u s \<longleftrightarrow> 0 < bytes_length s"
      using I_less_iff[of 0 "bytes_length_u s"] u by (simp add: I_zero)
    show ?thesis
      unfolding ibint_of_u_def ibint_of_code iunsigned_u[OF le] u p bytes_at_u_def I_zero I_one
      by (simp add: Let_def)
  qed
  then show ?thesis
    by (simp add: ibint_of_code Let_def)
qed

hide_const (open) I

(*<*)
end
(*>*)
