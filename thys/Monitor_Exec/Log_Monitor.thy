(*<*)
theory Log_Monitor
  imports Exec_Preparation Monomorphic_Exec "Log_Parser.Log_Integers" "Log_Parser.Log_OCaml"
    "VeriMon_Parsers.Log_Native"
begin
(*>*)



section \<open>From logs to verdicts\<close>

subsection \<open>Strings\<close>

definition string8_of_bytes :: "bytes \<Rightarrow> string8" where
  "string8_of_bytes b = Abs_string8 (Rep_bytes b)"

lemma Rep_string8_of_bytes[simp]: "Rep_string8 (string8_of_bytes b) = Rep_bytes b"
  by (simp add: string8_of_bytes_def Abs_string8_inverse)

lemma string8_of_bytes_inject[simp]: "string8_of_bytes a = string8_of_bytes b \<longleftrightarrow> a = b"
  by (metis Rep_bytes_inject Rep_string8_of_bytes)

text \<open>Trusted: both types are OCaml strings of the characters' codes
  (@{theory Log_Parser.Log_OCaml}, @{theory MFOTL_Monitor_Devel.Event_Data}), so the conversion
  is the identity.\<close>

declare [[code drop: string8_of_bytes]]

code_printing
  constant string8_of_bytes \<rightharpoonup> (OCaml) "(fun x -> x)"

text \<open>Trusted: the equality of strings is that of OCaml's strings.\<close>

definition str8_eq :: "string8 \<Rightarrow> string8 \<Rightarrow> bool" where
  "str8_eq a b \<longleftrightarrow> a = b"

declare [[code drop: str8_eq]]

code_printing
  constant str8_eq \<rightharpoonup> (OCaml) "String.equal"

lemma hashcode_char_code: "hashcode (c :: char) = Uint32_signed (integer_of_char c)"
proof -
  have "0 \<le> (of_char c :: int) \<and> of_char c < (256 :: int)"
    using nat_of_char_less_256[of c] unfolding of_nat_of_char[where 'a=int, symmetric] by simp
  then have "\<not> (integer_of_char c < - 0x80000000 \<or> integer_of_char c \<ge> 0x80000000)"
    including integer.lifting unfolding integer_of_char_def by transfer simp
  then show ?thesis
    unfolding hashcode_char_def Uint32_signed_def integer_of_char_def
    including integer.lifting by (simp, transfer, simp)
qed

function hash_bytes :: "bytes \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> hashcode \<Rightarrow> hashcode" where
  "hash_bytes s n i h = (if i < n
    then hash_bytes s n (i + 1) (h * hc_mult + Uint32_signed (integer_of_char (bytes_at s i)))
    else h)"
  by pat_completeness auto
termination
  apply (relation "measure (\<lambda>(_, n, i, _). nat_of_integer (n - i))")
   apply simp
  apply simp
  including integer.lifting
  apply transfer
  apply simp
  done

lemma nat_of_integer_Suc: "0 \<le> i \<Longrightarrow> nat_of_integer (i + 1) = Suc (nat_of_integer i)"
  including integer.lifting by transfer (simp add: Suc_nat_eq_nat_zadd1)

lemma nat_of_integer_less: "0 \<le> i \<Longrightarrow> i < integer_of_nat m \<Longrightarrow> nat_of_integer i < m"
  including integer.lifting by transfer simp

lemma nat_of_integer_ge: "\<not> i < integer_of_nat m \<Longrightarrow> m \<le> nat_of_integer i"
  including integer.lifting by transfer simp

lemma hash_bytes_foldl:
  "0 \<le> i \<Longrightarrow> n = bytes_length s \<Longrightarrow>
   hash_bytes s n i h = foldl (\<lambda>h c. h * hc_mult + hashcode c) h (drop (nat_of_integer i) (Rep_bytes s))"
proof (induction s n i h rule: hash_bytes.induct)
  case (1 s n i h)
  show ?case
  proof (cases "i < n")
    case True
    have k: "nat_of_integer i < length (Rep_bytes s)"
      using True 1(2,3) by (simp add: bytes_length_def nat_of_integer_less)
    have "drop (nat_of_integer i) (Rep_bytes s) =
      Rep_bytes s ! nat_of_integer i # drop (nat_of_integer (i + 1)) (Rep_bytes s)"
      using Cons_nth_drop_Suc[OF k] 1(2) by (simp add: nat_of_integer_Suc)
    then show ?thesis
      using True 1 by (subst hash_bytes.simps)
        (simp add: bytes_at_def hashcode_char_code[unfolded hashcode_char_def] del: hash_bytes.simps)
  next
    case False
    then have "length (Rep_bytes s) \<le> nat_of_integer i"
      using 1(3) by (simp add: bytes_length_def nat_of_integer_ge)
    then show ?thesis
      using False by (subst hash_bytes.simps) simp
  qed
qed

lemma hashcode_string8_code[code]:
  "hashcode s = (let b = bytes_of_string8 s in hash_bytes b (bytes_length b) 0 hc_init)"
  unfolding hashcode_string8_def Let_def
  by (subst hash_bytes_foldl) (simp_all add: hashcode_list_def hc_mult_def hc_init_def)

subsection \<open>Signatures\<close>

type_synonym lsig = "(string8 \<times> ty list) list"

definition lsig_lookup :: "lsig \<Rightarrow> string8 \<times> nat \<Rightarrow> ty list option" where
  "lsig_lookup S pn = map_option snd (find (\<lambda>(p, tys). (p, length tys) = pn) S)"

definition lsig_tsig :: "lsig \<Rightarrow> tyssig" where
  "lsig_tsig S = map_sig TCst (lsig_lookup S)"

text \<open>The code compares the names first.\<close>

fun lsig_find :: "lsig \<Rightarrow> string8 \<Rightarrow> nat \<Rightarrow> ty list option" where
  "lsig_find [] q n = None"
| "lsig_find ((p, tys) # S) q n = (if str8_eq p q \<and> length tys = n then Some tys else lsig_find S q n)"

lemma lsig_lookup_code[code]: "lsig_lookup S (q, n) = lsig_find S q n"
  by (induction S q n rule: lsig_find.induct) (auto simp: lsig_lookup_def str8_eq_def)

definition ix_list :: "(Formula.name, (nat \<times> ty list) list) mapping \<Rightarrow> Formula.name \<Rightarrow> (nat \<times> ty list) list" where
  "ix_list m p = (case Mapping.lookup m p of None \<Rightarrow> [] | Some l \<Rightarrow> l)"

fun ix_add :: "Formula.name \<times> ty list \<Rightarrow> (Formula.name, (nat \<times> ty list) list) mapping \<Rightarrow>
    (Formula.name, (nat \<times> ty list) list) mapping" where
  "ix_add (p, tys) m = Mapping.update p ((length tys, tys) # ix_list m p) m"

definition lsig_index :: "lsig \<Rightarrow> (Formula.name, (nat \<times> ty list) list) mapping" where
  "lsig_index S = fold ix_add (rev S) Mapping.empty"

definition index_lookup :: "(Formula.name, (nat \<times> ty list) list) mapping \<Rightarrow> Formula.name \<times> nat \<Rightarrow> ty list option" where
  "index_lookup I pn = map_option snd (find (\<lambda>(n, _). n = snd pn) (ix_list I (fst pn)))"

text \<open>Small signatures are searched as lists, the others through a mapping from names.\<close>

definition lsig_lookup_fun :: "lsig \<Rightarrow> Formula.name \<times> nat \<Rightarrow> ty list option" where
  "lsig_lookup_fun S = (if length S < 32 then lsig_lookup S else (let I = lsig_index S in index_lookup I))"

subsection \<open>Converting events\<close>

text \<open>Floats are read by a parameter @{text pf}, the platform's reader, about which nothing is
  assumed.\<close>

definition conv_field :: "(bytes \<Rightarrow> double option) \<Rightarrow> ty \<Rightarrow> bytes \<Rightarrow> event_data option" where
  "conv_field pf t f = (case t of
     TInt \<Rightarrow> map_option (EInt \<circ> integer_of_int) (bint_of f)
   | TFloat \<Rightarrow> map_option EFloat (pf f)
   | TString \<Rightarrow> Some (EString (string8_of_bytes f)))"

lemma conv_field_code[code]: "conv_field pf t f = (case t of
     TInt \<Rightarrow> map_option EInt (ibint_of f)
   | TFloat \<Rightarrow> map_option EFloat (pf f)
   | TString \<Rightarrow> Some (EString (string8_of_bytes f)))"
  by (simp add: conv_field_def ibint_of_def option.map_comp comp_def split: ty.splits)

datatype verror = VE_PARSE perror | VE_TIMESTAMP bytes | VE_ORDER nat nat | VE_PREDICATE bytes nat
  | VE_FIELD bytes nat ty | VE_COMMAND bytes

fun conv_fields :: "(bytes \<Rightarrow> double option) \<Rightarrow> ty list \<Rightarrow> bytes list \<Rightarrow> nat \<Rightarrow> (nat \<times> ty) + event_data list" where
  "conv_fields pf (t # ts) (f # fs) i = (case conv_field pf t f of
     None \<Rightarrow> Inl (i, t)
   | Some x \<Rightarrow> map_sum id (Cons x) (conv_fields pf ts fs (Suc i)))"
| "conv_fields pf _ _ i = Inr []"

definition conv_event :: "(bytes \<Rightarrow> double option) \<Rightarrow> (Formula.name \<times> nat \<Rightarrow> ty list option) \<Rightarrow>
    bytes \<times> bytes list \<Rightarrow> verror + Formula.event" where
  "conv_event pf L e = (case e of (p, fs) \<Rightarrow> let q = string8_of_bytes p in
     (case L (q, length fs) of
       None \<Rightarrow> Inl (VE_PREDICATE p (length fs))
     | Some tys \<Rightarrow> map_sum (\<lambda>(i, t). VE_FIELD p i t) (Pair q) (conv_fields pf tys fs 0)))"

fun conv_events :: "(bytes \<Rightarrow> double option) \<Rightarrow> (Formula.name \<times> nat \<Rightarrow> ty list option) \<Rightarrow>
    (bytes \<times> bytes list) list \<Rightarrow> verror + Formula.event list" where
  "conv_events pf L [] = Inr []"
| "conv_events pf L (e # es) = (case conv_event pf L e of
     Inl err \<Rightarrow> Inl err
   | Inr x \<Rightarrow> map_sum id (Cons x) (conv_events pf L es))"

text \<open>The code uses an accumulator, so that the recursion depth does not grow with the events.\<close>

fun conv_events_acc :: "(bytes \<Rightarrow> double option) \<Rightarrow> (Formula.name \<times> nat \<Rightarrow> ty list option) \<Rightarrow>
    Formula.event list \<Rightarrow> (bytes \<times> bytes list) list \<Rightarrow> verror + Formula.event list" where
  "conv_events_acc pf L acc [] = Inr (rev acc)"
| "conv_events_acc pf L acc (e # es) = (case conv_event pf L e of
     Inl err \<Rightarrow> Inl err
   | Inr x \<Rightarrow> conv_events_acc pf L (x # acc) es)"

lemma conv_events_acc: "conv_events_acc pf L acc es = map_sum id ((@) (rev acc)) (conv_events pf L es)"
  by (induction pf L acc es rule: conv_events_acc.induct) (auto simp: map_sum_def split: sum.splits)

lemma conv_events_code: "conv_events pf L es = conv_events_acc pf L [] es"
  by (cases "conv_events pf L es") (simp_all add: conv_events_acc)

text \<open>Errors are reported in MonPoly's order: undeclared predicates, then the timestamps' order,
  then each event's arity and fields.\<close>

fun pred_error :: "lsig \<Rightarrow> (bytes \<times> bytes list) list \<Rightarrow> verror option" where
  "pred_error S [] = None"
| "pred_error S ((p, fs) # es) = (if list_ex (\<lambda>(q, _). str8_eq q (string8_of_bytes p)) S
     then pred_error S es else Some (VE_PREDICATE p (length fs)))"

text \<open>As in MonPoly, a wrong number of fields is reported only if the common fields convert.\<close>

fun conv_error :: "(bytes \<Rightarrow> double option) \<Rightarrow> (Formula.name \<times> nat \<Rightarrow> ty list option) \<Rightarrow> lsig \<Rightarrow>
    (bytes \<times> bytes list) list \<Rightarrow> verror option" where
  "conv_error pf L S [] = None"
| "conv_error pf L S ((p, fs) # es) = (let q = string8_of_bytes p in
     case L (q, length fs) of
       Some tys \<Rightarrow> (case conv_fields pf tys fs 0 of
         Inl (i, t) \<Rightarrow> Some (VE_FIELD p i t)
       | Inr _ \<Rightarrow> conv_error pf L S es)
     | None \<Rightarrow> (case find (\<lambda>(q', _). str8_eq q' q) S of
         None \<Rightarrow> Some (VE_PREDICATE p (length fs))
       | Some (_, tys) \<Rightarrow> (case conv_fields pf tys fs 0 of
           Inl (i, t) \<Rightarrow> Some (VE_FIELD p i t)
         | Inr _ \<Rightarrow> Some (VE_PREDICATE p (length fs)))))"

subsection \<open>Databases\<close>

fun add_ev :: "Formula.event \<Rightarrow> ((Formula.name \<times> nat) \<times> event_data list list) list \<Rightarrow>
    ((Formula.name \<times> nat) \<times> event_data list list) list" where
  "add_ev (p, vs) [] = [((p, length vs), [vs])]"
| "add_ev (p, vs) ((k, xs) # g) = (if k = (p, length vs) then (k, vs # xs) # g else (k, xs) # add_ev (p, vs) g)"

definition group_evs :: "Formula.event list \<Rightarrow> ((Formula.name \<times> nat) \<times> event_data list list) list" where
  "group_evs evs = fold add_ev evs []"

text \<open>The code computes the key of an event once.\<close>

fun add_evk :: "Formula.name \<times> nat \<Rightarrow> event_data list \<Rightarrow> ((Formula.name \<times> nat) \<times> event_data list list) list \<Rightarrow>
    ((Formula.name \<times> nat) \<times> event_data list list) list" where
  "add_evk k vs [] = [(k, [vs])]"
| "add_evk k vs ((k', xs) # g) = (if str8_eq (fst k') (fst k) \<and> snd k' = snd k then (k', vs # xs) # g
     else (k', xs) # add_evk k vs g)"

lemma add_ev_code: "add_ev (p, vs) g = add_evk (p, length vs) vs g"
  by (induction "(p, vs)" g rule: add_ev.induct) (auto simp: str8_eq_def prod_eq_iff)

definition build_db :: "Formula.event list \<Rightarrow> udatabase" where
  "build_db evs = fold (\<lambda>(k, xs) db. uinsert_table_into_db k (utable_of_list xs) db) (group_evs evs) uempty_db"

text \<open>The groups are reversed before sorting, so that tuples sorted in the log take linear time.\<close>

lemma build_db_code_sort[code]: "build_db evs =
  fold (\<lambda>(k, xs) db. uinsert_table_into_db k (utable_of_list (rev xs)) db) (group_evs evs) uempty_db"
  by (simp add: build_db_def utable_of_list_def)

subsection \<open>Faster conversion\<close>

text \<open>A tail-recursive loop computes a field's index only on failure; lengths are integers.\<close>

fun conv_fields_a :: "(bytes \<Rightarrow> double option) \<Rightarrow> ty list \<Rightarrow> bytes list \<Rightarrow> event_data list \<Rightarrow>
    (nat \<times> ty) + event_data list" where
  "conv_fields_a pf (t # ts) (f # fs) acc = (case conv_field pf t f of
     None \<Rightarrow> Inl (length acc, t)
   | Some x \<Rightarrow> conv_fields_a pf ts fs (x # acc))"
| "conv_fields_a pf _ _ acc = Inr (rev acc)"

lemma conv_fields_a: "conv_fields_a pf tys fs acc = map_sum id ((@) (rev acc)) (conv_fields pf tys fs (length acc))"
  by (induction pf tys fs acc rule: conv_fields_a.induct) (auto simp: sum.map_comp comp_def split: option.splits)

lemma conv_event_fast[code]: "conv_event pf L e = (case e of (p, fs) \<Rightarrow> let q = string8_of_bytes p; m = nat_of_integer (ilen 0 fs) in
     (case L (q, m) of
       None \<Rightarrow> Inl (VE_PREDICATE p m)
     | Some tys \<Rightarrow> map_sum (\<lambda>(i, t). VE_FIELD p i t) (Pair q) (conv_fields_a pf tys fs [])))"
proof -
  have A: "nat_of_integer (ilen 0 fs) = length fs" for fs :: "bytes list"
    by (simp add: ilen)
  have B: "conv_fields_a pf tys fs [] = conv_fields pf tys fs 0" for tys fs
    by (cases "conv_fields pf tys fs 0") (simp_all add: conv_fields_a)
  show ?thesis
    by (auto simp: conv_event_def A B Let_def split: prod.splits option.splits)
qed

lemma lsig_find_fast[code]: "lsig_find [] q n = None"
  "lsig_find ((p, tys) # S) q n = (if str8_eq p q \<and> ilen 0 tys = integer_of_nat n then Some tys else lsig_find S q n)"
  by (simp_all add: ilen integer_of_nat_eq_of_nat)

text \<open>The events of a predicate usually come one after another, so the conversion keeps the last
  lookup in the signature.\<close>

type_synonym lcache = "(Formula.name \<times> nat \<times> ty list option) option"

definition lcache_ok :: "(Formula.name \<times> nat \<Rightarrow> ty list option) \<Rightarrow> lcache \<Rightarrow> bool" where
  "lcache_ok L c \<longleftrightarrow> (\<forall>q n r. c = Some (q, n, r) \<longrightarrow> r = L (q, n))"

definition lsig_cached :: "(Formula.name \<times> nat \<Rightarrow> ty list option) \<Rightarrow> lcache \<Rightarrow> Formula.name \<Rightarrow> nat \<Rightarrow>
    ty list option \<times> lcache" where
  "lsig_cached L c q n = (case c of
     Some (q', n', r) \<Rightarrow> if str8_eq q' q \<and> n' = n then (r, c) else (let r = L (q, n) in (r, Some (q, n, r)))
   | None \<Rightarrow> (let r = L (q, n) in (r, Some (q, n, r))))"

lemma lsig_cached: "lcache_ok L c \<Longrightarrow> lsig_cached L c q n = (r, c') \<Longrightarrow> r = L (q, n) \<and> lcache_ok L c'"
  by (auto simp: lsig_cached_def lcache_ok_def str8_eq_def Let_def split: option.splits if_splits)

definition conv_event_c :: "(bytes \<Rightarrow> double option) \<Rightarrow> (Formula.name \<times> nat \<Rightarrow> ty list option) \<Rightarrow> lcache \<Rightarrow>
    bytes \<times> bytes list \<Rightarrow> (verror + Formula.event) \<times> lcache" where
  "conv_event_c pf L c e = (case e of (p, fs) \<Rightarrow> let q = string8_of_bytes p; m = nat_of_integer (ilen 0 fs) in
     (case lsig_cached L c q m of (r, c') \<Rightarrow> ((case r of
       None \<Rightarrow> Inl (VE_PREDICATE p m)
     | Some tys \<Rightarrow> map_sum (\<lambda>(i, t). VE_FIELD p i t) (Pair q) (conv_fields_a pf tys fs [])), c')))"

lemma conv_event_c: "lcache_ok L c \<Longrightarrow> conv_event_c pf L c e = (x, c') \<Longrightarrow> x = conv_event pf L e \<and> lcache_ok L c'"
proof -
  assume ok: "lcache_ok L c" and e: "conv_event_c pf L c e = (x, c')"
  obtain p fs where pfs: "e = (p, fs)"
    by (cases e)
  obtain r c'' where l: "lsig_cached L c (string8_of_bytes p) (nat_of_integer (ilen 0 fs)) = (r, c'')"
    by (cases "lsig_cached L c (string8_of_bytes p) (nat_of_integer (ilen 0 fs))")
  note R = lsig_cached[OF ok l]
  show ?thesis
    using e R unfolding conv_event_fast pfs by (auto simp: conv_event_c_def l Let_def split: option.splits)
qed

fun conv_events_c :: "(bytes \<Rightarrow> double option) \<Rightarrow> (Formula.name \<times> nat \<Rightarrow> ty list option) \<Rightarrow> lcache \<Rightarrow>
    Formula.event list \<Rightarrow> (bytes \<times> bytes list) list \<Rightarrow> verror + Formula.event list" where
  "conv_events_c pf L c acc [] = Inr (rev acc)"
| "conv_events_c pf L c acc (e # es) = (case conv_event_c pf L c e of
     (Inl err, _) \<Rightarrow> Inl err
   | (Inr x, c') \<Rightarrow> conv_events_c pf L c' (x # acc) es)"

lemma conv_events_c: "lcache_ok L c \<Longrightarrow> conv_events_c pf L c acc es = conv_events_acc pf L acc es"
proof (induction es arbitrary: c acc)
  case (Cons e es)
  obtain x c' where e: "conv_event_c pf L c e = (x, c')"
    by (cases "conv_event_c pf L c e")
  note E = conv_event_c[OF Cons.prems e]
  show ?case
    using Cons.IH[OF conjunct2[OF E]] conjunct1[OF E] e by (cases "conv_event pf L e") simp_all
qed simp

lemma conv_events_cached[code]: "conv_events pf L es = conv_events_c pf L None [] es"
  by (simp add: conv_events_c lcache_ok_def conv_events_code)

lemma add_ev_fast[code]: "add_ev (p, vs) g = add_evk (p, nat_of_integer (ilen 0 vs)) vs g"
  by (simp add: add_ev_code ilen)

subsection \<open>Free predicates\<close>

fun free_preds :: "'t Formula.formula \<Rightarrow> (Formula.name \<times> nat) list" where
  "free_preds (Formula.Pred e ts) = [(e, length ts)]"
| "free_preds (Formula.Let p \<phi> \<psi>) = free_preds \<phi> @ filter (\<lambda>x. x \<noteq> (p, Formula.nfv \<phi>)) (free_preds \<psi>)"
| "free_preds (Formula.Frz p \<phi> \<psi>) = free_preds \<phi> @ filter (\<lambda>x. x \<noteq> (p, Formula.nfv \<phi>)) (free_preds \<psi>)"
| "free_preds (Formula.LetPast p \<phi> \<psi>) = filter (\<lambda>x. x \<noteq> (p, Formula.nfv \<phi>)) (free_preds \<phi> @ free_preds \<psi>)"
| "free_preds (Formula.Eq t1 t2) = []"
| "free_preds (Formula.Less t1 t2) = []"
| "free_preds (Formula.LessEq t1 t2) = []"
| "free_preds (Formula.Neg \<phi>) = free_preds \<phi>"
| "free_preds (Formula.Or \<phi> \<psi>) = free_preds \<phi> @ free_preds \<psi>"
| "free_preds (Formula.And \<phi> \<psi>) = free_preds \<phi> @ free_preds \<psi>"
| "free_preds (Formula.Ands \<phi>s) = concat (map free_preds \<phi>s)"
| "free_preds (Formula.Exists t \<phi>) = free_preds \<phi>"
| "free_preds (Formula.Agg y \<omega> tys f \<phi>) = free_preds \<phi>"
| "free_preds (Formula.Prev I \<phi>) = free_preds \<phi>"
| "free_preds (Formula.Next I \<phi>) = free_preds \<phi>"
| "free_preds (Formula.Since \<phi> I \<psi>) = free_preds \<phi> @ free_preds \<psi>"
| "free_preds (Formula.Until \<phi> I \<psi>) = free_preds \<phi> @ free_preds \<psi>"
| "free_preds (Formula.Trigger \<phi> I \<psi>) = free_preds \<phi> @ free_preds \<psi>"
| "free_preds (Formula.Release \<phi> I \<psi>) = free_preds \<phi> @ free_preds \<psi>"
| "free_preds (Formula.MatchF I r) = regex_list free_preds r"
| "free_preds (Formula.MatchP I r) = regex_list free_preds r"
| "free_preds (Formula.TP t) = []"
| "free_preds (Formula.TS t) = []"
| "free_preds (Formula.LetRec p \<phi> \<psi>) = filter (\<lambda>x. x \<noteq> (p, Formula.nfv \<phi>)) (free_preds \<phi> @ free_preds \<psi>)"

lemma set_free_preds[simp]: "set (free_preds \<phi>) = Rewriting.preds \<phi>"
  by (induction \<phi> rule: free_preds.induct) (auto simp: fv_regex_alt)

subsection \<open>Monitor on the log\<close>

datatype vconf = VConf (vc_skip: "Formula.name \<Rightarrow> bool") (vc_lsig: lsig)
  (vc_lookup: "Formula.name \<times> nat \<Rightarrow> ty list option") (vc_pf: "bytes \<Rightarrow> double option")
  (vc_batch: bool)

text \<open>The parser keeps the events of free and of undeclared predicates; the others are neither
  converted nor checked.\<close>

definition vkeep :: "vconf \<Rightarrow> bytes \<Rightarrow> bool" where
  "vkeep cf b = (\<not> vc_skip cf (string8_of_bytes b))"

definition vskip :: "bool \<Rightarrow> tysym Formula.formula \<Rightarrow> lsig \<Rightarrow> Formula.name list" where
  "vskip filt \<phi> S = (if filt then (let F = set (map fst (free_preds \<phi>)) in filter (\<lambda>q. q \<notin> F) (map fst S))
     else [])"

definition vskip_fun :: "Formula.name list \<Rightarrow> Formula.name \<Rightarrow> bool" where
  "vskip_fun xs = (if length xs < 32 then (\<lambda>q. list_ex (str8_eq q) xs) else (let A = set xs in (\<lambda>q. q \<in> A)))"

type_synonym vmstate = "emstate \<times> nat"
type_synonym vstate = "estate \<times> vmstate"

datatype vout = VO_VERDICTS "(nat \<times> ts \<times> utable) list" | VO_ERROR integer verror

definition vtp :: "integer \<Rightarrow> Formula.event list \<Rightarrow> nat \<Rightarrow> vmstate \<Rightarrow> vout \<times> vmstate" where
  "vtp sp xs t z = (if t < snd z then (VO_ERROR sp (VE_ORDER t (snd z)), z)
     else (case emstep (build_db xs, t) (fst z) of (vs, ust) \<Rightarrow> (VO_VERDICTS vs, (ust, t))))"

text \<open>The database of several time points: per predicate that occurs at one of them, its table at
  each.\<close>

definition build_dbs :: "Formula.event list list \<Rightarrow> udatabase" where
  "build_dbs xss = (let dbs = map build_db xss;
     ks = remdups (concat (map (\<lambda>xs. map fst (group_evs xs)) xss)) in
     fold (\<lambda>k db. Mapping.update k (map (\<lambda>d. case Mapping.lookup d k of Some (X # _) \<Rightarrow> X | _ \<Rightarrow> {}) dbs) db)
       ks uempty_db)"

text \<open>The time points of a chunk are processed together if @{const vc_batch} holds (one at a time
  otherwise, as for @{text "-verbose"}, which reports each): an item that is not a time point
  first flushes the pending time points, whose verdicts precede its error.  A single pending time
  point takes the step for one time point, which builds its database directly.\<close>

definition vconv :: "vconf \<Rightarrow> out \<Rightarrow> nat \<Rightarrow> vout + Formula.event list \<times> nat" where
  "vconv cf x lt = (case x of
     O_ERROR pos e \<Rightarrow> Inl (VO_ERROR pos (VE_PARSE e))
   | O_ITEM sp (Command c args) \<Rightarrow> Inl (VO_ERROR sp (VE_COMMAND c))
   | O_ITEM sp (Entry ts evs) \<Rightarrow> (case bnat_of ts of
       None \<Rightarrow> Inl (VO_ERROR sp (VE_TIMESTAMP ts))
     | Some t \<Rightarrow> (case conv_events (vc_pf cf) (vc_lookup cf) evs of
         Inl e \<Rightarrow> Inl (VO_ERROR sp (case pred_error (vc_lsig cf) evs of
             Some e' \<Rightarrow> e'
           | None \<Rightarrow> if t < lt then VE_ORDER t lt
             else (case conv_error (vc_pf cf) (vc_lookup cf) (vc_lsig cf) evs of Some e' \<Rightarrow> e' | None \<Rightarrow> e)))
       | Inr xs \<Rightarrow> if t < lt then Inl (VO_ERROR sp (VE_ORDER t lt)) else Inr (xs, t))))"

definition vflush :: "(Formula.event list \<times> nat) list \<Rightarrow> vmstate \<Rightarrow> vout list \<times> vmstate" where
  "vflush tps z = (case tps of [] \<Rightarrow> ([], z)
     | [(xs, t)] \<Rightarrow> (case emstep (build_db xs, t) (fst z) of (vs, ust) \<Rightarrow> ([VO_VERDICTS vs], (ust, snd z)))
     | _ \<Rightarrow> (case emstepn (build_dbs (map fst tps), map snd tps) (fst z) of (vs, ust) \<Rightarrow> ([VO_VERDICTS vs], (ust, snd z))))"

fun vitemsb :: "vconf \<Rightarrow> out list \<Rightarrow> vmstate \<Rightarrow> (Formula.event list \<times> nat) list \<Rightarrow> vout list \<Rightarrow>
    vout list \<times> vmstate" where
  "vitemsb cf [] z pend acc = (case vflush (rev pend) z of (os, z') \<Rightarrow> (rev acc @ os, z'))"
| "vitemsb cf (x # xs) z pend acc = (case vconv cf x (snd z) of
     Inl v \<Rightarrow> (case vflush (rev pend) z of (os, z1) \<Rightarrow> vitemsb cf xs z1 [] (v # rev os @ acc))
   | Inr tp \<Rightarrow> if vc_batch cf then vitemsb cf xs (fst z, snd tp) (tp # pend) acc
       else (case vflush (rev (tp # pend)) (fst z, snd tp) of (os, z1) \<Rightarrow> vitemsb cf xs z1 [] (rev os @ acc)))"

definition vitems :: "vconf \<Rightarrow> out list \<Rightarrow> vmstate \<Rightarrow> vout list \<times> vmstate" where
  "vitems cf xs z = vitemsb cf xs z [] []"

definition vfeed_chunk :: "vconf \<Rightarrow> bytes \<Rightarrow> vstate \<Rightarrow> vout list \<times> vstate" where
  "vfeed_chunk cf s z = (case efeed_chunk (vkeep cf) s (fst z) of
     (xs, est) \<Rightarrow> (case vitems cf xs (snd z) of (vs, mst) \<Rightarrow> (vs, (est, mst))))"

definition vfinish :: "vconf \<Rightarrow> nat option \<Rightarrow> vstate \<Rightarrow> vout list" where
  "vfinish cf fin z = (case vitems cf (efinish (vkeep cf) (fst z)) (snd z) of
     (vs, mst) \<Rightarrow> vs @ (case fin of None \<Rightarrow> [] | Some t \<Rightarrow> [fst (vtp (fst (fst z)) [] t mst)]))"

text \<open>The initial state requires a well-formed formula whose preparation succeeds and that the
  compiler covers.\<close>

datatype vinit_error = VI_WF | VI_PREPARE String.literal | VI_FRAGMENT nat

definition vinit :: "bool \<Rightarrow> ipolicy \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> lsig \<Rightarrow> (bytes \<Rightarrow> double option) \<Rightarrow>
    tysym Formula.formula \<Rightarrow> vinit_error + vconf \<times> vstate" where
  "vinit bt ix mw rw filt S pf \<phi> = (if \<not> wf_formula \<phi> then Inl VI_WF else
     (case eminit_verimon ix mw rw (lsig_tsig S) \<phi> of
       Inl e \<Rightarrow> Inl (VI_PREPARE e)
     | Inr ust \<Rightarrow> (let n = efail_nodes (eabs (emstate_m ust)) in
         if n = 0 then Inr (VConf (vskip_fun (vskip filt \<phi> S)) S (lsig_lookup_fun S) pf bt, (einit, ust, 0))
         else Inl (VI_FRAGMENT n))))"

text \<open>For the driver: the least input offset that later outputs may report, apart from the pending
  item.\<close>

definition vpending :: "vstate \<Rightarrow> integer" where
  "vpending z = (case fst z of (b, l, _) \<Rightarrow> (case l of
     E_SIMPLE xs j t \<Rightarrow> t | E_QUOTED xs j t \<Rightarrow> t | E_ESCAPE xs j t \<Rightarrow> t | _ \<Rightarrow> b))"

lemma preds_map_formula[simp]: "Rewriting.preds (Formula.formula.map_formula f \<phi>) = Rewriting.preds \<phi>"
  by (induction \<phi>) (auto simp: fv_regex_alt regex.set_map)

(*<*)
end
(*>*)
