(*<*)
theory Table_Sizes
  imports Exec_Tables Tuple_Trie "Monitor_Impl.Monomorphic_Instance"
begin
(*>*)

section \<open>Comparing the sizes of tables\<close>

text \<open>Sizes are compared by counting up to a bound, so a large table next to a small one costs
  no more than the small one.  The room of a table is what is left of the bound.\<close>

fun rbt_room :: "('a \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> ('a, 'b) rbt \<Rightarrow> nat" where
  "rbt_room p n RBT_Impl.Empty = n"
| "rbt_room p n (Branch c l k v r) =
     (if n = 0 then 0 else rbt_room p (rbt_room p (if p k then n - 1 else n) l) r)"

lemma rbt_room_eq: "rbt_room p n t = n - length (filter p (RBT_Impl.keys t))"
  by (induct t arbitrary: n) (simp_all add: Let_def)

text \<open>All elements are counted with machine words, as a join of large tables of similar sizes counts
  them at every time point.\<close>

definition rbt_free :: "nat \<Rightarrow> ('a, 'b) rbt \<Rightarrow> nat" where
  "rbt_free = rbt_room (\<lambda>_. True)"

fun rbt_left :: "uint \<Rightarrow> ('a, 'b) rbt \<Rightarrow> uint" where
  "rbt_left n RBT_Impl.Empty = n"
| "rbt_left n (Branch c l k v r) = (if n = 0 then 0 else rbt_left (rbt_left (n - 1) l) r)"

lemma nat_of_uint_simps: "nat_of_uint 0 = 0" "nat_of_uint n = 0 \<longleftrightarrow> n = 0"
  "n \<noteq> 0 \<Longrightarrow> nat_of_uint (n - 1) = nat_of_uint n - 1"
  by (transfer, simp add: unat_eq_0 unat_minus_one)+

lemma rbt_left: "nat_of_uint (rbt_left n t) = rbt_free (nat_of_uint n) t"
  by (induct t arbitrary: n) (simp_all add: nat_of_uint_simps rbt_free_def)

lemma nat_of_uint_Uint: "integer_of_nat n < uint_bound \<Longrightarrow> nat_of_uint (Uint (integer_of_nat n)) = n"
  unfolding uint_bound_def including integer.lifting by transfer (transfer, simp add: unat_of_nat_eq)

lemma rbt_free_code[code]:
  "rbt_free n t = (let i = integer_of_nat n in if i < uint_bound
     then nat_of_integer (integer_of_uint (rbt_left (uint_of_integer i) t))
     else n - length (RBT_Impl.keys t))"
proof -
  have "nat_of_integer (integer_of_uint u) = nat_of_uint u" for u
    including integer.lifting by transfer (transfer, simp)
  then show ?thesis
    by (simp add: rbt_left nat_of_uint_Uint uint_of_integer_def Let_def) (simp add: rbt_free_def rbt_room_eq)
qed

definition room_where :: "(event_data tuple \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> utable \<Rightarrow> nat" where
  "room_where p n X = n - card (Set.filter p X)"

lemma room_where_code[code]:
  "room_where p n (RBT_set t) = rbt_room p n (RBT_Mapping2.impl_of t)"
  "room_where p n (DList_set d) = n - card (Set.filter p (DList_set d))"
  "room_where p n (Set_Monad xs) = n - card (Set.filter p (Set_Monad xs))"
  "room_where p n (Collect_set P) = n - card (Set.filter p (Collect_set P))"
  "room_where p n (Complement X) = n - card (Set.filter p (Complement X))"
proof -
  have i: "ID CCOMPARE(event_data list) \<noteq> None" by (simp add: ID_ccompare_etuple)
  have "Set.filter p (RBT_set t) = set (filter p (RBT_Set2.keys t))"
    by (auto simp: RBT_set_conv_keys[OF i])
  then show "room_where p n (RBT_set t) = rbt_room p n (RBT_Mapping2.impl_of t)"
    using distinct_card[OF distinct_filter[OF RBT_Set2.distinct_keys[OF i, of t], of p]]
    by (simp add: room_where_def rbt_room_eq RBT_Set2.keys.rep_eq)
qed (simp_all add: room_where_def)

definition room :: "nat \<Rightarrow> utable \<Rightarrow> nat" where
  "room = room_where (\<lambda>_. True)"

lemma room_eq: "room n X = n - card X"
proof -
  have "Set.filter (\<lambda>_. True) X = X" by auto
  then show ?thesis by (simp add: room_def room_where_def)
qed

lemma room_code[code]:
  "room n (RBT_set t) = rbt_free n (RBT_Mapping2.impl_of t)"
  "room n (DList_set d) = room_where (\<lambda>_. True) n (DList_set d)"
  "room n (Set_Monad xs) = room_where (\<lambda>_. True) n (Set_Monad xs)"
  "room n (Collect_set P) = room_where (\<lambda>_. True) n (Collect_set P)"
  "room n (Complement X) = room_where (\<lambda>_. True) n (Complement X)"
  by (simp_all only: room_def room_where_code(1) rbt_free_def)

definition key_room :: "nat \<Rightarrow> (event_data tuple, 'a) mapping \<Rightarrow> nat" where
  "key_room n m = room n (Mapping.keys m)"

lemma key_room_code[code]:
  "key_room n (RBT_Mapping t) = rbt_free n (RBT_Mapping2.impl_of t)"
  "key_room n (Assoc_List_Mapping al) = room n (Mapping.keys (Assoc_List_Mapping al))"
  "key_room n (Mapping f) = room n (Mapping.keys (Mapping f))"
proof -
  have "rbt_free n (RBT_Mapping2.impl_of (RBT_Mapping2.map (\<lambda>_ _. ()) t)) = rbt_free n (RBT_Mapping2.impl_of t)"
    by (simp add: rbt_free_def rbt_room_eq RBT_Mapping2.map.rep_eq)
  then show "key_room n (RBT_Mapping t) = rbt_free n (RBT_Mapping2.impl_of t)"
    unfolding key_room_def keys_Mapping(1) room_code(1) .
qed (simp_all only: key_room_def)

text \<open>The number of different keys in some tables is counted up to a bound, too.  The state has what is
  left of the bound and the keys seen so far, and is @{const None} once the bound is reached.  Then the
  rest of the tables is not read.\<close>

fun add_key :: "(event_data tuple \<Rightarrow> event_data tuple option) \<Rightarrow> event_data tuple \<Rightarrow>
    (nat \<times> utable) option \<Rightarrow> (nat \<times> utable) option" where
  "add_key f x None = None"
| "add_key f x (Some (n, K)) = (case f x of None \<Rightarrow> Some (n, K)
     | Some k \<Rightarrow> if k \<in> K then Some (n, K) else if n \<le> 1 then None else Some (n - 1, Set.insert k K))"

definition add_keys :: "(event_data tuple \<Rightarrow> event_data tuple option) \<Rightarrow> utable \<Rightarrow>
    (nat \<times> utable) option \<Rightarrow> (nat \<times> utable) option" where
  "add_keys f T = fold (add_key f) (csl T)"

definition keys_left :: "nat \<Rightarrow> utable \<Rightarrow> (nat \<times> utable) option" where
  "keys_left n K = (if n \<le> card K then None else Some (n - card K, K))"

lemma add_key_left: "finite K \<Longrightarrow> add_key f x (keys_left n K) = keys_left n (K \<union> set_option (f x))"
  by (auto simp: keys_left_def insert_absorb split: option.split)

lemma add_keys_left:
  assumes "finite T" "finite K"
  shows "add_keys f T (keys_left n K) = keys_left n (K \<union> Option.these (f ` T))"
proof -
  have "fold (add_key f) xs (keys_left n K) = keys_left n (K \<union> Option.these (f ` set xs))" for xs
    using assms(2)
  proof (induct xs arbitrary: K)
    case (Cons x xs)
    then show ?case
      using Cons(1)[of "K \<union> set_option (f x)"] by (cases "f x") (simp_all add: add_key_left)
  qed simp
  then show ?thesis using assms(1) by (simp add: add_keys_def set_csl_ed)
qed

fun rbt_add_keys :: "(event_data tuple \<Rightarrow> event_data tuple option) \<Rightarrow> (event_data tuple, 'b) rbt \<Rightarrow>
    (nat \<times> utable) option \<Rightarrow> (nat \<times> utable) option" where
  "rbt_add_keys f RBT_Impl.Empty s = s"
| "rbt_add_keys f (Branch c l x v r) s =
     (case s of None \<Rightarrow> None | Some _ \<Rightarrow> rbt_add_keys f r (add_key f x (rbt_add_keys f l s)))"

lemma rbt_add_keys_eq: "rbt_add_keys f t s = fold (add_key f) (RBT_Impl.keys t) s"
proof -
  have "fold (add_key f) xs None = None" for xs by (induct xs) simp_all
  then show ?thesis by (induct t arbitrary: s) (simp_all split: option.split)
qed

lemma csl_RBT: "csl (RBT_set t :: utable) = RBT_Impl.keys (RBT_Mapping2.impl_of t)"
proof -
  have "finite (RBT_set t)" using RBT_set_conv_keys[of t] by (simp add: ID_ccompare_etuple)
  then show ?thesis by (simp add: csl_def csorted_list_of_set_code(3) ID_ccompare_etuple RBT_Set2.keys.rep_eq)
qed

lemma add_keys_code[code]:
  "add_keys f (RBT_set t) s = rbt_add_keys f (RBT_Mapping2.impl_of t) s"
  "add_keys f (DList_set d) s = fold (add_key f) (csl (DList_set d)) s"
  "add_keys f (Set_Monad xs) s = fold (add_key f) (csl (Set_Monad xs)) s"
  "add_keys f (Collect_set P) s = fold (add_key f) (csl (Collect_set P)) s"
  "add_keys f (Complement X) s = fold (add_key f) (csl (Complement X)) s"
  by (simp_all add: add_keys_def rbt_add_keys_eq csl_RBT)

text \<open>Whether one table has at most a @{text k}-th of the elements of another, given by the rooms
  that they leave.  Counts at most about the elements of the second and @{text k} times those of
  the first.  Where the first turns out to have at least @{term n} elements, the second needs at
  least @{term "k * n"}, or the count ends.  The answer only chooses between equal computations.\<close>

partial_function (tailrec) few_from ::
    "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "few_from n k r1 r2 = (let a = r1 n in
     if 0 < a then r2 (k * (n - a)) = 0
     else if n = 0 \<or> 0 < r2 (k * n) then False
     else few_from (8 * n) k r1 r2)"

declare few_from.simps[code]

definition few :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "few = few_from 16"

(*<*)
end
(*>*)
