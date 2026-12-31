(*<*)
theory Tuple_Trie
  imports "MFOTL_Monitor_Devel.Event_Data" "Monitor_Impl.Efficient_Instance" "VeriMon_Parsers.Log_Native"
begin

hide_const (open) Log_Byte_Parser.sk
(*>*)

section \<open>Hash tries of tuples\<close>

text \<open>A window updates a mapping from its tuples for every tuple that enters or leaves.  In a search
  tree, every level compares tuples and copies a node.  A trie on the tuples' hash codes only looks at
  two bits per level, compares one tuple, and has half the depth.  The hash code is a machine word.\<close>

subsection \<open>Hash codes\<close>

text \<open>The correctness of the tries does not depend on the hash function.\<close>

text \<open>The hash code of a string reads its bytes.  Trusted: @{typ string8} and @{typ bytes} are both OCaml
  strings of the characters' codes (@{theory Log_Parser.Log_OCaml},
  @{theory MFOTL_Monitor_Devel.Event_Data}), so the conversion is the identity.\<close>

definition bytes_of_string8 :: "string8 \<Rightarrow> bytes" where
  "bytes_of_string8 s = Abs_bytes (Rep_string8 s)"

lemma Rep_bytes_of_string8[simp]: "Rep_bytes (bytes_of_string8 s) = Rep_string8 s"
  by (simp add: bytes_of_string8_def Abs_bytes_inverse)

declare [[code drop: bytes_of_string8]]

code_printing
  constant bytes_of_string8 \<rightharpoonup> (OCaml) "(fun x -> x)"

context
  includes bit_operations_syntax
begin

text \<open>The shifts are the machine's for words of more than 60 bits, which are the only ones in practice.\<close>

definition udrop2 :: "uint \<Rightarrow> uint" where "udrop2 h = drop_bit 2 h"
definition udrop32 :: "uint \<Rightarrow> uint" where "udrop32 h = drop_bit 32 h"

lemma udrop_code[code]:
  "udrop2 h = (if wide_words then uint_shiftr h 2 else drop_bit 2 h)"
  "udrop32 h = (if wide_words then uint_shiftr h 32 else drop_bit 32 h)"
  by (simp_all add: udrop2_def udrop32_def wide_words_def uint.shiftr_def)

definition uint_2 :: uint where "uint_2 = 2"
definition uint_31 :: uint where "uint_31 = 31"
definition uint_mult :: uint where "uint_mult = 0x1E3779B97F4A7C15"

definition mix :: "uint \<Rightarrow> uint \<Rightarrow> uint" where
  "mix h u = (let x = (h XOR u) * uint_mult in x XOR udrop32 x)"

text \<open>@{const Uint} takes the integer modulo the words' range, which a small one does not need.  The
  test compares with the largest signed word, as its successor is not a small integer of OCaml.\<close>

definition wivs_max_integer :: integer where "wivs_max_integer = wivs_overflow_integer - 1"

definition uint_of_integer :: "integer \<Rightarrow> uint" where
  "uint_of_integer i = Uint i"

lemma uint_of_integer_code[code]:
  "uint_of_integer i = (if wivs_least_integer \<le> i \<and> i \<le> wivs_max_integer then Uint_signed i else Uint i)"
  by (simp add: uint_of_integer_def Uint_signed_def wivs_max_integer_def less_integer.rep_eq less_eq_integer.rep_eq)

definition double_scale :: double where "double_scale = double_of_integer (2 ^ 52)"

definition hash_double :: "double \<Rightarrow> uint" where
  "hash_double x = (let i = integer_of_double x in
     mix (uint_of_integer i) (uint_of_integer (integer_of_double ((x - double_of_integer i) * double_scale))))"

partial_function (tailrec) hash_string :: "bytes \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> uint \<Rightarrow> uint" where
  "hash_string s n i h =
     (if i < n then hash_string s n (i + 1) (h * uint_31 + uint_of_char (bytes_at_u s i)) else h)"

declare hash_string.simps[code]

fun hash_event_data :: "event_data \<Rightarrow> uint" where
  "hash_event_data (EInt i) = uint_of_integer i"
| "hash_event_data (EFloat x) = hash_double x"
| "hash_event_data (EString s) = (let b = bytes_of_string8 s in hash_string b (bytes_length_u b) 0 1)"

fun hash_onto :: "uint \<Rightarrow> event_data list \<Rightarrow> uint" where
  "hash_onto h [] = h"
| "hash_onto h (a # x) = hash_onto (mix h (hash_event_data a)) x"

definition hash_tuple :: "event_data list \<Rightarrow> uint" where
  "hash_tuple = hash_onto uint_31"

subsection \<open>Bits\<close>

text \<open>The two lowest bits of the code select the child of a node, and the remaining code is that for the
  next level.\<close>

definition low0 :: "uint \<Rightarrow> bool" where "low0 h \<longleftrightarrow> h AND 1 = 0"
definition low1 :: "uint \<Rightarrow> bool" where "low1 h \<longleftrightarrow> h AND uint_2 = 0"

lemma low_bits: "low0 h \<longleftrightarrow> \<not> bit h 0" "low1 h \<longleftrightarrow> \<not> bit h 1"
proof -
  have "h AND 1 = 0 \<longleftrightarrow> \<not> bit h 0" for h :: uint by (simp add: and_one_eq bit_0 even_iff_mod_2_eq_zero)
  then show "low0 h \<longleftrightarrow> \<not> bit h 0" by (simp add: low0_def)
  have 2: "uint_2 = push_bit 1 1" by (simp add: uint_2_def)
  have "bit uint_2 n \<longleftrightarrow> n = 1 \<and> possible_bit TYPE(uint) n" for n
    unfolding 2 bit_push_bit_iff bit_1_iff by auto
  then show "low1 h \<longleftrightarrow> \<not> bit h 1"
    by (auto simp: low1_def bit_eq_iff[of "h AND uint_2" 0] bit_and_iff dest: bit_imp_possible_bit)
qed

lemma uint_split: "h = g \<longleftrightarrow> low0 h = low0 g \<and> low1 h = low1 g \<and> udrop2 h = udrop2 g"
proof
  assume e: "low0 h = low0 g \<and> low1 h = low1 g \<and> udrop2 h = udrop2 g"
  have "bit h n = bit g n" for n
  proof (cases "n < 2")
    case True
    then have "n = 0 \<or> n = 1" by auto
    then show ?thesis using e by (auto simp: low_bits)
  next
    case False
    then obtain m where "n = 2 + m" using le_Suc_ex not_less by blast
    then show ?thesis using arg_cong[OF e[THEN conjunct2, THEN conjunct2], of "\<lambda>x. bit x m"]
      by (simp add: udrop2_def bit_simps)
  qed
  then show "h = g" by (simp add: bit_eq_iff)
qed simp

lemma nat_of_uint_udrop2: "nat_of_uint (udrop2 h) = nat_of_uint h div 4"
  unfolding udrop2_def by transfer (simp only: unat_drop_bit_eq, simp add: drop_bit_eq_div)

lemma nat_of_uint_inject: "nat_of_uint h = nat_of_uint g \<longleftrightarrow> h = g"
  by transfer (rule word_unat_eq_iff[symmetric])

end

subsection \<open>Tries\<close>

text \<open>A leaf has the remaining code of its tuples, and a list of further tuples with the same code, which
  is hardly ever needed.\<close>

datatype 'v ttrie = TNil | TLeaf uint "event_data tuple" 'v "(event_data tuple \<times> 'v) list"
  | TNode "'v ttrie" "'v ttrie" "'v ttrie" "'v ttrie"

definition teq :: "event_data tuple \<Rightarrow> event_data tuple \<Rightarrow> bool" where
  "teq x y \<longleftrightarrow> x = y"

lemma comparator_refl_ed: "comparator_event_data a a = Eq"
  by (simp add: comparator.eq[OF comparator_event_data])

lemma teq_code[code]:
  "teq [] [] = True" "teq (a # x) [] = False" "teq [] (b # y) = False"
  "teq (a # x) (b # y) = (case comparator_event_data a b of Eq \<Rightarrow> teq x y | _ \<Rightarrow> False)"
  by (auto simp: teq_def comparator.eq[OF comparator_event_data] comparator_refl_ed split: order.split)

fun aget :: "event_data tuple \<Rightarrow> (event_data tuple \<times> 'v) list \<Rightarrow> 'v option" where
  "aget k [] = None"
| "aget k ((x, v) # r) = (if teq k x then Some v else aget k r)"

fun adel :: "event_data tuple \<Rightarrow> (event_data tuple \<times> 'v) list \<Rightarrow> (event_data tuple \<times> 'v) list" where
  "adel k [] = []"
| "adel k ((x, v) # r) = (if teq k x then adel k r else (x, v) # adel k r)"

lemma aget_adel: "aget x (adel k r) = (if x = k then None else aget x r)"
  by (induct k r rule: adel.induct) (auto simp: teq_def)

fun tget :: "uint \<Rightarrow> event_data tuple \<Rightarrow> 'v ttrie \<Rightarrow> 'v option" where
  "tget h k TNil = None"
| "tget h k (TLeaf g x v r) = (if h = g then if teq k x then Some v else aget k r else None)"
| "tget h k (TNode a b c d) =
     tget (udrop2 h) k (if low0 h then if low1 h then a else b else if low1 h then c else d)"

fun tnil :: "'v ttrie \<Rightarrow> bool" where
  "tnil TNil = True"
| "tnil _ = False"

definition tnode :: "'v ttrie \<Rightarrow> 'v ttrie \<Rightarrow> 'v ttrie \<Rightarrow> 'v ttrie \<Rightarrow> 'v ttrie" where
  "tnode a b c d = (if tnil a \<and> tnil b \<and> tnil c \<and> tnil d then TNil else TNode a b c d)"

lemma tnil_iff: "tnil t \<longleftrightarrow> t = TNil"
  by (cases t) simp_all

lemma tget_tnode[simp]: "tget h k (tnode a b c d) = tget h k (TNode a b c d)"
  by (simp add: tnode_def tnil_iff)

definition tleaf :: "uint \<Rightarrow> (event_data tuple \<times> 'v) list \<Rightarrow> 'v ttrie" where
  "tleaf g r = (case r of [] \<Rightarrow> TNil | (x, v) # r \<Rightarrow> TLeaf g x v r)"

lemma tget_tleaf[simp]: "tget h k (tleaf g r) = (if h = g then aget k r else None)"
  by (cases r) (auto simp: tleaf_def)

text \<open>Two leaves with different codes are placed below as many nodes as the codes have equal bits.\<close>

definition tone :: "uint \<Rightarrow> 'v ttrie \<Rightarrow> 'v ttrie" where
  "tone h t = (if low0 h then if low1 h then TNode t TNil TNil TNil else TNode TNil t TNil TNil
     else if low1 h then TNode TNil TNil t TNil else TNode TNil TNil TNil t)"

definition ttwo :: "uint \<Rightarrow> 'v ttrie \<Rightarrow> uint \<Rightarrow> 'v ttrie \<Rightarrow> 'v ttrie" where
  "ttwo h t g u = (let m = (\<lambda>p q. if low0 h = p \<and> low1 h = q then t else if low0 g = p \<and> low1 g = q then u else TNil)
     in TNode (m True True) (m True False) (m False True) (m False False))"

function tfork :: "uint \<Rightarrow> (uint \<Rightarrow> 'v ttrie) \<Rightarrow> uint \<Rightarrow> (uint \<Rightarrow> 'v ttrie) \<Rightarrow> 'v ttrie" where
  "tfork h t g u = (if h = g then t h
     else if low0 h = low0 g \<and> low1 h = low1 g then tone h (tfork (udrop2 h) t (udrop2 g) u)
     else ttwo h (t (udrop2 h)) g (u (udrop2 g)))"
  by pat_completeness auto
termination
proof (relation "measure (\<lambda>(h, _, g, _). nat_of_uint h + nat_of_uint g)")
  fix h g :: uint and t u :: "uint \<Rightarrow> 'v ttrie"
  assume "h \<noteq> g"
  then have "nat_of_uint h \<noteq> nat_of_uint g" by (simp add: nat_of_uint_inject)
  then show "((udrop2 h, t, udrop2 g, u), (h, t, g, u)) \<in> measure (\<lambda>(h, _, g, _). nat_of_uint h + nat_of_uint g)"
    by (simp add: nat_of_uint_udrop2)
qed simp

declare tfork.simps[simp del]

lemma tget_tfork:
  assumes "h \<noteq> g" "\<And>h i. tget i k (t h) = (if i = h then v else None)" "\<And>h i. tget i k (u h) = (if i = h then w else None)"
  shows "tget i k (tfork h t g u) = (if i = h then v else if i = g then w else None)"
  using assms
proof (induct h t g u arbitrary: i rule: tfork.induct)
  case (1 h t g u)
  note S = uint_split[of i h] uint_split[of i g] uint_split[of h g]
  show ?case
  proof (cases "low0 h = low0 g \<and> low1 h = low1 g")
    case True
    then have "udrop2 h \<noteq> udrop2 g" using 1(2) S(3) by simp
    from 1(1)[OF 1(2) True this 1(3,4), of "udrop2 i"] True 1(2) S(1,2) show ?thesis
      by (subst tfork.simps) (auto simp: tone_def split: if_splits)
  next
    case False
    have T: "tget i k (tfork h t g u) = tget i k (ttwo h (t (udrop2 h)) g (u (udrop2 g)))"
      using False 1(2) by (subst tfork.simps) auto
    show ?thesis
    proof (cases "low0 i = low0 h \<and> low1 i = low1 h")
      case True
      then show ?thesis using False S(1,2) by (auto simp: T ttwo_def 1(3))
    next
      case n: False
      then show ?thesis using S(1,2) by (auto simp: T ttwo_def 1(4))
    qed
  qed
qed

text \<open>One function looks a tuple up, inserts, changes and deletes it in one descent.\<close>

fun talter :: "('v option \<Rightarrow> 'v option) \<Rightarrow> uint \<Rightarrow> event_data tuple \<Rightarrow> 'v ttrie \<Rightarrow> 'v option \<times> 'v ttrie" where
  "talter f h k TNil = (None, case f None of None \<Rightarrow> TNil | Some w \<Rightarrow> TLeaf h k w [])"
| "talter f h k (TLeaf g x v r) = (if h = g then
      if teq k x then (Some v, case f (Some v) of None \<Rightarrow> tleaf g (adel k r) | Some w \<Rightarrow> TLeaf g x w r)
      else let e = aget k r in (e, case f e of None \<Rightarrow> TLeaf g x v (adel k r) | Some w \<Rightarrow> TLeaf g x v ((k, w) # adel k r))
    else (None, case f None of None \<Rightarrow> TLeaf g x v r
      | Some w \<Rightarrow> tfork h (\<lambda>h. TLeaf h k w []) g (\<lambda>g. TLeaf g x v r)))"
| "talter f h k (TNode a b c d) = (let h' = udrop2 h in
     if low0 h then
       if low1 h then case talter f h' k a of (e, a) \<Rightarrow> (e, tnode a b c d)
       else case talter f h' k b of (e, b) \<Rightarrow> (e, tnode a b c d)
     else if low1 h then case talter f h' k c of (e, c) \<Rightarrow> (e, tnode a b c d)
       else case talter f h' k d of (e, d) \<Rightarrow> (e, tnode a b c d))"

lemma fst_talter: "fst (talter f h k t) = tget h k t"
  by (induct f h k t rule: talter.induct) (auto simp: Let_def split: prod.splits)

lemma tget_talter:
  "tget i x (snd (talter f h k t)) = (if i = h \<and> x = k then f (tget h k t) else tget i x t)"
proof (induct f h k t arbitrary: i rule: talter.induct)
  case (2 f h k g y v r)
  then show ?case
    by (cases "h = g") (auto simp: teq_def aget_adel tget_tfork Let_def split: option.split)
next
  case (3 f h k a b c d)
  then show ?case
    using uint_split[of i h] by (auto simp: Let_def split: prod.splits)
qed (auto simp: teq_def split: option.split)

subsection \<open>The mapping of a trie\<close>

definition tmap :: "'v ttrie \<Rightarrow> (event_data tuple, 'v) mapping" where
  "tmap t = Mapping.Mapping (\<lambda>k. tget (hash_tuple k) k t)"

definition tupdate :: "('v option \<Rightarrow> 'v option) \<Rightarrow> event_data tuple \<Rightarrow> 'v ttrie \<Rightarrow> 'v option \<times> 'v ttrie" where
  "tupdate f k t = talter f (hash_tuple k) k t"

lemma lookup_tmap: "Mapping.lookup (tmap t) k = tget (hash_tuple k) k t"
  by (simp add: tmap_def Mapping.lookup.abs_eq)

lemma tmap_TNil[simp]: "tmap TNil = Mapping.empty"
  by (rule mapping_eqI) (simp add: lookup_tmap)

theorem tupdate:
  "fst (tupdate f k t) = Mapping.lookup (tmap t) k"
  "Mapping.lookup (tmap (snd (tupdate f k t))) x =
     (if x = k then f (Mapping.lookup (tmap t) k) else Mapping.lookup (tmap t) x)"
  by (auto simp: tupdate_def lookup_tmap fst_talter tget_talter)

(*<*)
end
(*>*)
