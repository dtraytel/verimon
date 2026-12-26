(*<*)
theory Table_Sizes
  imports Exec_Tables "Monitor_Impl.Monomorphic_Instance"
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
