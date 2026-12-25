(*<*)
theory Table_Sizes
  imports Exec_Tables "Monitor_Impl.Monomorphic_Instance"
begin
(*>*)

section \<open>Comparing the sizes of tables\<close>

text \<open>Sizes are compared by counting up to a bound, so a large table next to a small one costs
  no more than the small one.\<close>

definition room :: "nat \<Rightarrow> utable \<Rightarrow> nat" where
  "room n X = n - card X"

fun rbt_room :: "nat \<Rightarrow> ('a, 'b) rbt \<Rightarrow> nat" where
  "rbt_room n RBT_Impl.Empty = n"
| "rbt_room n (Branch c l k v r) =
     (if n = 0 then 0 else rbt_room (rbt_room (n - 1) l) r)"

lemma rbt_room_eq: "rbt_room n t = n - length (RBT_Impl.keys t)"
  by (induct t arbitrary: n) (simp_all add: Let_def)

lemma room_code[code]:
  "room n (RBT_set t) = rbt_room n (RBT_Mapping2.impl_of t)"
  "room n (DList_set d) = n - card (DList_set d)"
  "room n (Set_Monad xs) = n - card (Set_Monad xs)"
  "room n (Collect_set P) = n - card (Collect_set P)"
  "room n (Complement X) = n - card (Complement X)"
  by (simp_all add: room_def rbt_room_eq RBT_Set2.keys_def RBT_Mapping2.keys.rep_eq ID_ccompare_etuple
      card_code)

text \<open>The same for the number of keys of an index.\<close>

definition key_room :: "nat \<Rightarrow> (event_data tuple, utable) mapping \<Rightarrow> nat" where
  "key_room n m = n - card (Mapping.keys m)"

lemma key_room_code[code]:
  "key_room n (RBT_Mapping t) = rbt_room n (RBT_Mapping2.impl_of t)"
  "key_room n (Assoc_List_Mapping al) = n - card (Mapping.keys (Assoc_List_Mapping al))"
  "key_room n (Mapping f) = n - card (Mapping.keys (Mapping f))"
  by (simp_all add: key_room_def rbt_room_eq keys_Mapping card_code ID_ccompare_etuple
      RBT_Set2.keys_def RBT_Mapping2.keys.rep_eq RBT_Mapping2.map.rep_eq del: RBT_Mapping_def)

text \<open>Whether @{term A} has at most a @{text k}-th of the elements of a set, given by the room
  @{term r} that it leaves.  Counts at most about the elements of that set and @{text k} times
  those of @{term A}.  The answer only chooses between equal computations.\<close>

function few_from :: "nat \<Rightarrow> nat \<Rightarrow> utable \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "few_from n k A r = (let a = room n A in
     if 0 < a then r (k * (n - a)) = 0
     else if n = 0 \<or> 0 < r n then False
     else few_from (8 * n) k A r)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(n, k, A, r). Suc (card A) - n)") (auto simp: room_def)

declare few_from.simps[simp del]

definition few :: "nat \<Rightarrow> utable \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "few = few_from 16"

(*<*)
end
(*>*)
