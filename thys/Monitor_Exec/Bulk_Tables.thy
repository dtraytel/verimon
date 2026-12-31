(*<*)
theory Bulk_Tables
  imports "Monitor_Impl.Monomorphic_Instance" "Log_Parser.Log_OCaml"
begin
(*>*)

section \<open>Building tables in one pass\<close>

text \<open>A table whose tuples are all known at once, such as a predicate's events at a time point, is
  built by sorting the tuples and turning the sorted list into a balanced tree in linear time.
  Inserting the tuples one by one would copy a path of the tree for each of them.  The sort is linear
  if the tuples come in ascending order, as they do when they are taken from another table and keep
  the order of their columns.\<close>

subsection \<open>Sorting\<close>

text \<open>A tail-recursive merge sort of runs that drops duplicates; merging onto an accumulator
  reverses, so every other round uses the converse comparator.\<close>

lemma lt_of_comp_Lt: "lt_of_comp c x y \<longleftrightarrow> c x y = order.Lt"
  by (simp add: lt_of_comp_def split: order.splits)

lemma comparator_converse:
  assumes "comparator c"
  shows "comparator (\<lambda>x y. c y x)"
proof
  fix x y z
  show "invert_order (c y x) = c x y"
    by (rule comparator.sym[OF assms])
  show "c y x = order.Eq \<Longrightarrow> x = y"
    using comparator.weak_eq[OF assms, of y x] by simp
  show "c y x = order.Lt \<Longrightarrow> c z y = order.Lt \<Longrightarrow> c z x = order.Lt"
    using comparator.comp_trans[OF assms, of z y x] by simp
qed

fun cmerge :: "'a comparator \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "cmerge c [] ys = ys"
| "cmerge c (x # xs) [] = x # xs"
| "cmerge c (x # xs) (y # ys) = (case c x y of
     order.Lt \<Rightarrow> x # cmerge c xs (y # ys)
   | order.Gt \<Rightarrow> y # cmerge c (x # xs) ys
   | order.Eq \<Rightarrow> x # cmerge c xs ys)"

lemma set_cmerge: "comparator c \<Longrightarrow> set (cmerge c xs ys) = set xs \<union> set ys"
  by (induction c xs ys rule: cmerge.induct) (auto split: order.splits dest: comparator.weak_eq)

lemma sorted_cmerge: "comparator c \<Longrightarrow> sorted_wrt (lt_of_comp c) xs \<Longrightarrow> sorted_wrt (lt_of_comp c) ys \<Longrightarrow>
  sorted_wrt (lt_of_comp c) (cmerge c xs ys)"
proof (induction c xs ys rule: cmerge.induct)
  case (3 c x xs y ys)
  have tr: "lt_of_comp c a b \<Longrightarrow> lt_of_comp c b d \<Longrightarrow> lt_of_comp c a d" for a b d
    using comparator.comp_trans[OF 3(4), of a b d] by (simp add: comparator.Lt_lt_conv[OF 3(4)])
  note conv = comparator.Lt_lt_conv[OF 3(4)] comparator.Gt_lt_conv[OF 3(4)] comparator.eq_Eq_conv[OF 3(4)]
  from 3 show ?case
    by (auto simp: set_cmerge conv split: order.splits intro: tr)
qed simp_all

fun cmerge_rev :: "'a comparator \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "cmerge_rev c acc [] ys = fold Cons ys acc"
| "cmerge_rev c acc (x # xs) [] = fold Cons (x # xs) acc"
| "cmerge_rev c acc (x # xs) (y # ys) = (case c x y of
     order.Lt \<Rightarrow> cmerge_rev c (x # acc) xs (y # ys)
   | order.Gt \<Rightarrow> cmerge_rev c (y # acc) (x # xs) ys
   | order.Eq \<Rightarrow> cmerge_rev c (x # acc) xs ys)"

lemma cmerge_rev: "cmerge_rev c acc xs ys = rev (cmerge c xs ys) @ acc"
  by (induction c acc xs ys rule: cmerge_rev.induct) (auto simp: fold_Cons_rev split: order.splits)

fun cmerge_pairs :: "'a comparator \<Rightarrow> 'a list list \<Rightarrow> 'a list list \<Rightarrow> 'a list list" where
  "cmerge_pairs c acc (a # b # r) = cmerge_pairs c (cmerge_rev c [] a b # acc) r"
| "cmerge_pairs c acc [a] = rev a # acc"
| "cmerge_pairs c acc [] = acc"

lemma length_cmerge_pairs: "length (cmerge_pairs c acc xss) = length acc + (length xss + 1) div 2"
  by (induction c acc xss rule: cmerge_pairs.induct) auto

lemma set_cmerge_pairs: "comparator c \<Longrightarrow> \<Union> (set ` set (cmerge_pairs c acc xss)) = \<Union> (set ` set (acc @ xss))"
  by (induction c acc xss rule: cmerge_pairs.induct) (auto simp: cmerge_rev set_cmerge)

lemma sorted_rev_converse:
  "sorted_wrt (lt_of_comp (\<lambda>x y. c y x)) (rev xs) \<longleftrightarrow> sorted_wrt (lt_of_comp c) xs"
  "sorted_wrt (lt_of_comp c) (rev xs) \<longleftrightarrow> sorted_wrt (lt_of_comp (\<lambda>x y. c y x)) xs"
proof -
  have L: "lt_of_comp (\<lambda>x y. c y x) = (\<lambda>a b. lt_of_comp c b a)"
    by (simp add: fun_eq_iff lt_of_comp_def)
  show "sorted_wrt (lt_of_comp (\<lambda>x y. c y x)) (rev xs) \<longleftrightarrow> sorted_wrt (lt_of_comp c) xs"
    unfolding L sorted_wrt_rev by (rule refl)
  show "sorted_wrt (lt_of_comp c) (rev xs) \<longleftrightarrow> sorted_wrt (lt_of_comp (\<lambda>x y. c y x)) xs"
    unfolding L sorted_wrt_rev by (rule refl)
qed

lemma sorted_cmerge_pairs: "comparator c \<Longrightarrow> \<forall>a \<in> set xss. sorted_wrt (lt_of_comp c) a \<Longrightarrow>
    \<forall>a \<in> set acc. sorted_wrt (lt_of_comp (\<lambda>x y. c y x)) a \<Longrightarrow>
    \<forall>a \<in> set (cmerge_pairs c acc xss). sorted_wrt (lt_of_comp (\<lambda>x y. c y x)) a"
proof (induction c acc xss rule: cmerge_pairs.induct)
  case (1 c acc a b r)
  then show ?case
    using sorted_cmerge[of c a b] by (simp add: cmerge_rev sorted_rev_converse)
qed (simp_all add: sorted_rev_converse)

function cmerge_all :: "'a comparator \<Rightarrow> bool \<Rightarrow> 'a list list \<Rightarrow> 'a list" where
  "cmerge_all c d [] = []"
| "cmerge_all c d [a] = (if d then rev a else a)"
| "cmerge_all c d (a # b # r) = cmerge_all c (\<not> d) (cmerge_pairs (if d then (\<lambda>x y. c y x) else c) [] (a # b # r))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(c, d, xss). length xss)") (auto simp: length_cmerge_pairs)

lemma cmerge_all: "comparator c \<Longrightarrow> \<forall>a \<in> set xss. sorted_wrt (lt_of_comp (if d then (\<lambda>x y. c y x) else c)) a \<Longrightarrow>
  set (cmerge_all c d xss) = \<Union> (set ` set xss) \<and> sorted_wrt (lt_of_comp c) (cmerge_all c d xss)"
proof (induction c d xss rule: cmerge_all.induct)
  case (2 c d a)
  then show ?case
    by (cases d) (simp_all add: sorted_rev_converse)
next
  case (3 c d a b r)
  let ?c = "if d then (\<lambda>x y. c y x) else c"
  have comp: "comparator ?c"
    using 3(2) comparator_converse[OF 3(2)] by (cases d) simp_all
  have conv: "(\<lambda>x y. ?c y x) = (if \<not> d then (\<lambda>x y. c y x) else c)"
    by auto
  have "\<forall>a \<in> set (cmerge_pairs ?c [] (a # b # r)). sorted_wrt (lt_of_comp (if \<not> d then (\<lambda>x y. c y x) else c)) a"
    using sorted_cmerge_pairs[OF comp, of "a # b # r" "[]"] 3(3) unfolding conv by simp
  with 3(1)[OF 3(2)] set_cmerge_pairs[OF comp, of "[]" "a # b # r"] show ?case
    by simp
qed simp

fun runs_tc :: "'a comparator \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a list list \<Rightarrow> 'a list \<Rightarrow> 'a list list" where
  "runs_tc c x cur acc [] = rev (x # cur) # acc"
| "runs_tc c x cur acc (y # ys) = (if c x y = order.Lt then runs_tc c y (x # cur) acc ys
     else runs_tc c y [] (rev (x # cur) # acc) ys)"

lemma sorted_runs_tc: "comparator c \<Longrightarrow> sorted_wrt (lt_of_comp c) (rev (x # cur)) \<Longrightarrow>
  \<forall>a \<in> set acc. sorted_wrt (lt_of_comp c) a \<Longrightarrow> \<forall>a \<in> set (runs_tc c x cur acc ys). sorted_wrt (lt_of_comp c) a"
proof (induction c x cur acc ys rule: runs_tc.induct)
  case (2 c x cur acc y ys)
  show ?case
  proof (cases "c x y = order.Lt")
    case True
    have "lt_of_comp c z y" if "z \<in> set (x # cur)" for z
    proof -
      have "z = x \<or> lt_of_comp c z x"
        using that 2(4) by (auto simp: sorted_wrt_append)
      then show ?thesis
        using True comparator.comp_trans[OF 2(3), of z x y] by (auto simp: comparator.Lt_lt_conv[OF 2(3)])
    qed
    then have "sorted_wrt (lt_of_comp c) (rev (y # x # cur))"
      using 2(4) by (simp add: sorted_wrt_append)
    with True 2 show ?thesis
      by simp
  next
    case False
    have A: "\<forall>a \<in> set (rev (x # cur) # acc). sorted_wrt (lt_of_comp c) a"
      using 2(4,5) by simp
    have S: "sorted_wrt (lt_of_comp c) (rev [y])"
      by simp
    have R: "runs_tc c x cur acc (y # ys) = runs_tc c y [] (rev (x # cur) # acc) ys"
      using False by simp
    show ?thesis
      unfolding R by (rule 2(2)[OF False 2(3) S A])
  qed
qed simp

lemma set_runs_tc: "\<Union> (set ` set (runs_tc c x cur acc ys)) = Set.insert x (set cur \<union> \<Union> (set ` set acc) \<union> set ys)"
  by (induction c x cur acc ys rule: runs_tc.induct) auto

definition csort :: "'a comparator \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "csort c xs = (case xs of [] \<Rightarrow> [] | x # ys \<Rightarrow> cmerge_all c False (runs_tc c x [] [] ys))"

lemma csort:
  assumes "comparator c"
  shows "set (csort c xs) = set xs" and "sorted_wrt (lt_of_comp c) (csort c xs)"
proof -
  have "set (csort c xs) = set xs \<and> sorted_wrt (lt_of_comp c) (csort c xs)"
  proof (cases xs)
    case (Cons x ys)
    have "\<forall>a \<in> set (runs_tc c x [] [] ys). sorted_wrt (lt_of_comp c) a"
      by (rule sorted_runs_tc[OF assms]) simp_all
    then have "set (cmerge_all c False (runs_tc c x [] [] ys)) = \<Union> (set ` set (runs_tc c x [] [] ys)) \<and>
      sorted_wrt (lt_of_comp c) (cmerge_all c False (runs_tc c x [] [] ys))"
      using cmerge_all[OF assms, of "runs_tc c x [] [] ys" False] by simp
    then show ?thesis
      unfolding Cons csort_def set_runs_tc by simp
  qed (simp add: csort_def)
  then show "set (csort c xs) = set xs" and "sorted_wrt (lt_of_comp c) (csort c xs)"
    by simp_all
qed

subsection \<open>Table construction\<close>

text \<open>A copy of @{const rbtreeify} that computes with integers instead of natural numbers.\<close>

lemma nat_of_integer_half: "\<not> n \<le> 0 \<Longrightarrow> n \<noteq> 1 \<Longrightarrow> nat_of_integer (n div 2) < nat_of_integer n"
  "\<not> n \<le> 1 \<Longrightarrow> nat_of_integer (n div 2) < nat_of_integer n"
  including integer.lifting by (transfer, auto)+

function rbtreeify_fi :: "integer \<Rightarrow> ('a \<times> 'b) list \<Rightarrow> ('a, 'b) rbt \<times> ('a \<times> 'b) list"
  and rbtreeify_gi :: "integer \<Rightarrow> ('a \<times> 'b) list \<Rightarrow> ('a, 'b) rbt \<times> ('a \<times> 'b) list" where
  "rbtreeify_fi n kvs = (if n \<le> 0 then (RBT_Impl.Empty, kvs)
    else if n = 1 then (case kvs of (k, v) # kvs' \<Rightarrow> (RBT_Impl.Branch RBT_Impl.R RBT_Impl.Empty k v RBT_Impl.Empty, kvs'))
    else (case Code_Numeral.divmod_abs n 2 of (n', r) \<Rightarrow>
      if r = 0 then (case rbtreeify_fi n' kvs of (t1, (k, v) # kvs') \<Rightarrow>
        apfst (RBT_Impl.Branch RBT_Impl.B t1 k v) (rbtreeify_gi n' kvs'))
      else (case rbtreeify_fi n' kvs of (t1, (k, v) # kvs') \<Rightarrow>
        apfst (RBT_Impl.Branch RBT_Impl.B t1 k v) (rbtreeify_fi n' kvs'))))"
| "rbtreeify_gi n kvs = (if n \<le> 1 then (RBT_Impl.Empty, kvs)
    else (case Code_Numeral.divmod_abs n 2 of (n', r) \<Rightarrow>
      if r = 0 then (case rbtreeify_gi n' kvs of (t1, (k, v) # kvs') \<Rightarrow>
        apfst (RBT_Impl.Branch RBT_Impl.B t1 k v) (rbtreeify_gi n' kvs'))
      else (case rbtreeify_fi n' kvs of (t1, (k, v) # kvs') \<Rightarrow>
        apfst (RBT_Impl.Branch RBT_Impl.B t1 k v) (rbtreeify_gi n' kvs'))))"
  by pat_completeness auto
termination
  by (relation "measure (case_sum (\<lambda>(n, _). nat_of_integer n) (\<lambda>(n, _). nat_of_integer n))")
    (auto simp: divmod_abs_def nat_of_integer_half)

declare rbtreeify_fi.simps[simp del] rbtreeify_gi.simps[simp del]

lemma integer_of_nat_rbt_simps:
  "integer_of_nat n \<le> 0 \<longleftrightarrow> n = 0" "integer_of_nat n \<le> 1 \<longleftrightarrow> n = 0 \<or> n = 1"
  "integer_of_nat n = 1 \<longleftrightarrow> n = 1"
  "Code_Numeral.divmod_abs (integer_of_nat n) 2 = (integer_of_nat (n div 2), integer_of_nat (n mod 2))"
  "integer_of_nat m = 0 \<longleftrightarrow> m = 0"
  by (simp_all add: integer_eq_iff less_eq_integer.rep_eq divmod_abs_def integer_of_nat.rep_eq
      zdiv_int zmod_int le_Suc_eq)

lemma rbtreeify_fi: "rbtreeify_fi (integer_of_nat n) kvs = rbtreeify_f n kvs"
  and rbtreeify_gi: "rbtreeify_gi (integer_of_nat n) kvs = rbtreeify_g n kvs"
proof -
  have fg: "rbtreeify_fi (integer_of_nat n) kvs = rbtreeify_f n kvs \<and>
      rbtreeify_gi (integer_of_nat n) kvs = rbtreeify_g n kvs" for n and kvs :: "('a \<times> 'b) list"
  proof (induction n arbitrary: kvs rule: less_induct)
    case (less n kvs)
    consider "n = 0" | "n = 1" | "1 < n"
      by linarith
    then show ?case
    proof cases
      case 3
      then have ne: "n \<noteq> 0" "n \<noteq> 1" and lt: "n div 2 < n"
        by simp_all
      show ?thesis
      proof
        show "rbtreeify_fi (integer_of_nat n) kvs = rbtreeify_f n kvs"
          by (subst rbtreeify_fi.simps, subst rbtreeify_f.simps)
            (simp only: integer_of_nat_rbt_simps less.IH[OF lt] ne if_False prod.case)
        show "rbtreeify_gi (integer_of_nat n) kvs = rbtreeify_g n kvs"
          by (subst rbtreeify_gi.simps, subst rbtreeify_g.simps)
            (simp only: integer_of_nat_rbt_simps less.IH[OF lt] ne if_False prod.case simp_thms)
      qed
    qed (simp_all add: rbtreeify_fi.simps rbtreeify_gi.simps rbtreeify_f.simps rbtreeify_g.simps
      integer_of_nat_rbt_simps)
  qed
  show "rbtreeify_fi (integer_of_nat n) kvs = rbtreeify_f n kvs"
    using fg by simp
  show "rbtreeify_gi (integer_of_nat n) kvs = rbtreeify_g n kvs"
    using fg by simp
qed

fun ilen :: "integer \<Rightarrow> 'a list \<Rightarrow> integer" where
  "ilen acc [] = acc"
| "ilen acc (x # xs) = ilen (acc + 1) xs"

lemma ilen: "ilen acc xs = acc + integer_of_nat (length xs)"
  by (induction acc xs rule: ilen.induct) (simp_all add: integer_of_nat_eq_of_nat)

lemma ilen_code[code]: "ilen acc [] = acc" "ilen acc (x # xs) = ilen (idx_succ acc) xs"
  by (simp_all add: idx_succ_def)

definition rbtreeify_i :: "('a \<times> 'b) list \<Rightarrow> ('a, 'b) rbt" where
  "rbtreeify_i kvs = fst (rbtreeify_gi (ilen 1 kvs) kvs)"

lemma rbtreeify_i: "rbtreeify_i kvs = rbtreeify kvs"
proof -
  have "ilen 1 kvs = integer_of_nat (Suc (length kvs))"
    by (simp add: ilen integer_of_nat_eq_of_nat)
  then show ?thesis
    by (simp add: rbtreeify_i_def rbtreeify_def rbtreeify_gi)
qed

definition map_t :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a list \<Rightarrow> 'b list" where
  "map_t f xs = rev (fold (\<lambda>x acc. f x # acc) xs [])"

lemma map_t[simp]: "map_t f xs = map f xs"
proof -
  have "fold (\<lambda>x acc. f x # acc) xs acc = rev (map f xs) @ acc" for acc
    by (induction xs arbitrary: acc) auto
  then show ?thesis
    by (simp add: map_t_def)
qed

lemma comparator_edl: "comparator ed_comparator"
  by (rule ID_ccompare'[OF ID_ccompare_etuple])

lemma ed_comparator_refl[simp]: "ed_comparator x x = order.Eq"
  using comparator.sym[OF comparator_edl, of x x] by (cases "ed_comparator x x") simp_all

text \<open>The tree of an association list whose keys are strictly sorted.\<close>

lift_definition rbt_of_alist :: "(event_data list \<times> 'v) list \<Rightarrow> (event_data list, 'v) mapping_rbt" is
  "\<lambda>kvs. if sorted_wrt (lt_of_comp ed_comparator) (map fst kvs) then rbtreeify kvs else RBT_Impl.Empty"
proof -
  fix kvs :: "(event_data list \<times> 'v) list"
  note lin = comparator.linorder[OF comparator_edl]
  show "ord.is_rbt (lt_of_comp ccomp) (if sorted_wrt (lt_of_comp ed_comparator) (map fst kvs)
      then rbtreeify kvs else RBT_Impl.Empty) \<or> ID CCOMPARE(event_data list) = None"
    using linorder.is_rbt_rbtreeify[OF lin, of kvs]
    by (simp add: ccomp_etuple linorder.strict_sorted_iff[OF lin] ord.Empty_is_rbt)
qed

lemma lookup_rbt_of_alist:
  assumes "sorted_wrt (lt_of_comp ed_comparator) (map fst kvs)"
  shows "RBT_Mapping2.lookup (rbt_of_alist kvs) = map_of kvs"
  using assms linorder.rbt_lookup_rbtreeify[OF comparator.linorder[OF comparator_edl], of kvs]
  by (simp add: RBT_Mapping2.lookup.rep_eq rbt_of_alist.rep_eq ccomp_etuple rbt_comp_lookup[OF comparator_edl]
      linorder.strict_sorted_iff[OF comparator.linorder[OF comparator_edl]])

definition urbt_sort :: "event_data list list \<Rightarrow> event_data list set_rbt" where
  "urbt_sort xs = rbt_of_alist (map (\<lambda>x. (x, ())) (csort ed_comparator xs))"

lemma urbt_sort_code[code abstract]:
  "RBT_Mapping2.impl_of (urbt_sort xs) = rbtreeify_i (map_t (\<lambda>x. (x, ())) (csort ed_comparator xs))"
  using csort(2)[OF comparator_edl, of xs] by (simp add: urbt_sort_def rbt_of_alist.rep_eq rbtreeify_i comp_def)

definition utable_of_list :: "event_data list list \<Rightarrow> event_data list set" where
  "utable_of_list xs = set xs"

lemma utable_of_list_code[code]: "utable_of_list xs = RBT_set (urbt_sort xs)"
proof -
  have "RBT_Mapping2.lookup (urbt_sort xs) = map_of (map (\<lambda>x. (x, ())) (csort ed_comparator xs))"
    using csort(2)[OF comparator_edl, of xs] by (simp add: urbt_sort_def lookup_rbt_of_alist comp_def)
  then show ?thesis
    by (auto simp: utable_of_list_def RBT_set_def RBT_Set2.member_def RBT_Mapping2.lookup.rep_eq[symmetric] map_of_map_restrict restrict_map_def
        csort(1)[OF comparator_edl] split: if_splits)
qed

subsection \<open>Index construction\<close>

text \<open>An index of tuples by keys is built from the pairs of a key and a tuple in the same way.  The pairs
  are sorted by key and then by tuple, and those with the same key are gathered from the back.\<close>

fun pair_comparator :: "(event_data list \<times> event_data list) comparator" where
  "pair_comparator (k, x) (l, y) = (case ed_comparator k l of order.Eq \<Rightarrow> ed_comparator x y | r \<Rightarrow> r)"

lemma comparator_pair: "comparator pair_comparator"
proof
  note c = comparator_edl
  fix p q r :: "event_data list \<times> event_data list"
  show "invert_order (pair_comparator p q) = pair_comparator q p"
    using comparator.sym[OF c, of "fst p" "fst q"] comparator.sym[OF c, of "snd p" "snd q"]
    by (cases p; cases q; cases "ed_comparator (fst p) (fst q)") auto
  show "pair_comparator p q = order.Eq \<Longrightarrow> p = q"
    by (cases p; cases q) (auto split: order.splits dest: comparator.weak_eq[OF c])
  show "pair_comparator p q = order.Lt \<Longrightarrow> pair_comparator q r = order.Lt \<Longrightarrow> pair_comparator p r = order.Lt"
    by (cases p; cases q; cases r) (auto split: order.splits dest: comparator.weak_eq[OF c] comparator.comp_trans[OF c])
qed

fun gather :: "event_data list \<times> 'v \<Rightarrow> (event_data list \<times> 'v list) list \<Rightarrow> (event_data list \<times> 'v list) list" where
  "gather (k, x) [] = [(k, [x])]"
| "gather (k, x) ((h, l) # r) = (case ed_comparator k h of order.Eq \<Rightarrow> (h, x # l) # r | _ \<Rightarrow> (k, [x]) # (h, l) # r)"

lemma gather:
  assumes "sorted_wrt (\<lambda>p q. ed_comparator (fst p) (fst q) \<noteq> order.Gt) ps"
  shows "sorted_wrt (lt_of_comp ed_comparator) (map fst (foldr gather ps [])) \<and>
    fst ` set (foldr gather ps []) = fst ` set ps \<and>
    map_of (foldr gather ps []) k = (case map snd (filter (\<lambda>p. fst p = k) ps) of [] \<Rightarrow> None | l \<Rightarrow> Some l)"
  using assms
proof (induct ps)
  case (Cons p ps)
  note c = comparator_edl
  obtain h x where p: "p = (h, x)" by (cases p)
  have le: "ed_comparator h g \<noteq> order.Gt" if "g \<in> fst ` set ps" for g using Cons(2) that by (auto simp: p)
  note IH = Cons(1)[OF Cons(2)[unfolded sorted_wrt.simps, THEN conjunct2]]
  show ?case
  proof (cases "foldr gather ps []")
    case Nil
    then show ?thesis using IH by (simp add: p)
  next
    case (Cons q r)
    obtain g l where q: "q = (g, l)" by (cases q)
    have g: "ed_comparator h g \<noteq> order.Gt" using IH Cons by (intro le) (auto simp: q)
    show ?thesis
    proof (cases "ed_comparator h g")
      case Eq
      then have "h = g" by (rule comparator.weak_eq[OF c])
      then show ?thesis using IH Cons Eq by (auto simp: p q split: list.splits if_splits)
    next
      case Lt
      have lt: "ed_comparator h g' = order.Lt" if "g' \<in> fst ` set ps" for g'
      proof (cases "g' = g")
        case False
        have "fst ` set ps = Set.insert g (fst ` set r)" using IH Cons by (simp add: q)
        with that False have "g' \<in> fst ` set r" by simp
        then have "ed_comparator g g' = order.Lt" using IH Cons by (auto simp: q lt_of_comp_Lt)
        then show ?thesis by (rule comparator.comp_trans[OF c Lt])
      qed (use Lt in simp)
      then have "h \<notin> fst ` set ps" by force
      then have "filter (\<lambda>p. fst p = h) ps = []" by (auto simp: filter_empty_conv)
      then show ?thesis using IH Cons Lt lt by (auto simp: p q lt_of_comp_Lt)
    qed (use g in simp)
  qed
qed simp

definition uindex :: "(event_data list \<times> event_data list) list \<Rightarrow> (event_data list, event_data list list) mapping_rbt" where
  "uindex kxs = rbt_of_alist (foldr gather (csort pair_comparator kxs) [])"

lemma sorted_pairs: "sorted_wrt (\<lambda>p q. ed_comparator (fst p) (fst q) \<noteq> order.Gt) (csort pair_comparator kxs)"
  by (rule sorted_wrt_mono_rel[OF _ csort(2)[OF comparator_pair]])
    (auto simp: lt_of_comp_def split: order.splits)

lemma uindex_code[code abstract]:
  "RBT_Mapping2.impl_of (uindex kxs) = rbtreeify_i (foldr gather (csort pair_comparator kxs) [])"
  using gather[OF sorted_pairs] by (simp add: uindex_def rbt_of_alist.rep_eq rbtreeify_i)

lemma lookup_uindex: "RBT_Mapping2.lookup (uindex kxs) k =
  (case map snd (filter (\<lambda>p. fst p = k) (csort pair_comparator kxs)) of [] \<Rightarrow> None | l \<Rightarrow> Some l)"
  using gather[OF sorted_pairs] by (simp add: uindex_def lookup_rbt_of_alist)

text \<open>Tuples that come in ascending order are also ascending in the index.\<close>

theorem lookup_uindex_sorted:
  assumes "sorted_wrt (lt_of_comp ed_comparator) xs"
  shows "RBT_Mapping2.lookup (uindex (map (\<lambda>x. (f x, x)) xs)) k =
    (case filter (\<lambda>x. f x = k) xs of [] \<Rightarrow> None | l \<Rightarrow> Some l)"
proof -
  let ?ps = "csort pair_comparator (map (\<lambda>x. (f x, x)) xs)"
  have "sorted_wrt (\<lambda>p q. fst p = fst q \<longrightarrow> lt_of_comp ed_comparator (snd p) (snd q)) ?ps"
    by (rule sorted_wrt_mono_rel[OF _ csort(2)[OF comparator_pair]])
      (auto simp: lt_of_comp_def)
  then have "sorted_wrt (lt_of_comp ed_comparator) (map snd (filter (\<lambda>p. fst p = k) ?ps))"
    unfolding sorted_wrt_map by (rule sorted_wrt_mono_rel[rotated, OF sorted_wrt_filter]) auto
  moreover have "set (map snd (filter (\<lambda>p. fst p = k) ?ps)) = set (filter (\<lambda>x. f x = k) xs)"
    by (force simp: csort(1)[OF comparator_pair])
  ultimately have "map snd (filter (\<lambda>p. fst p = k) ?ps) = filter (\<lambda>x. f x = k) xs"
    using sorted_wrt_filter[OF assms]
    by (intro linorder.strict_sorted_equal[OF comparator.linorder[OF comparator_edl]]) auto
  then show ?thesis by (simp only: lookup_uindex)
qed

subsection \<open>Folds from the largest element\<close>

text \<open>The elements of a table in descending order, so that a list accumulated from them is
  ascending.\<close>

fun rbt_foldr_key :: "('a \<Rightarrow> 's \<Rightarrow> 's) \<Rightarrow> ('a, 'b) rbt \<Rightarrow> 's \<Rightarrow> 's" where
  "rbt_foldr_key f RBT_Impl.Empty s = s"
| "rbt_foldr_key f (RBT_Impl.Branch c l k v r) s = rbt_foldr_key f l (f k (rbt_foldr_key f r s))"

lemma rbt_foldr_key: "rbt_foldr_key f t s = foldr f (RBT_Impl.keys t) s"
  by (induction f t s rule: rbt_foldr_key.induct) simp_all

definition urbt_foldr :: "(event_data list \<Rightarrow> 's \<Rightarrow> 's) \<Rightarrow> event_data list set_rbt \<Rightarrow> 's \<Rightarrow> 's" where
  "urbt_foldr f t = rbt_foldr_key f (RBT_Mapping2.impl_of t)"

lemma urbt_foldr: "urbt_foldr f t s = foldr f (RBT_Set2.keys t) s"
  by (simp add: urbt_foldr_def rbt_foldr_key RBT_Set2.keys.rep_eq)

(*<*)
end
(*>*)
