(*<*)
theory Tail_Recursive_Code
  imports "Monitor_Impl.Efficient_Instance" "Monitor_Impl.Monitor_Instance"
begin
(*>*)

section \<open>Code in constant stack space\<close>

text \<open>The library's list functions build their results on the way back from the recursion, so the
  generated code needs a stack frame per element: it overflows the stack on a table of some
  100000 tuples or a window of as many time points.  The code equations below collect the results
  in an accumulator, and descend into a tree in stack space proportional to its height.\<close>

subsection \<open>Lists\<close>

fun map_rev :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a list \<Rightarrow> 'b list \<Rightarrow> 'b list" where
  "map_rev f [] ys = ys"
| "map_rev f (x # xs) ys = map_rev f xs (f x # ys)"

lemma map_rev_eq: "map_rev f xs ys = rev (map f xs) @ ys"
  by (induct xs arbitrary: ys) simp_all

fun filter_rev :: "('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "filter_rev P [] ys = ys"
| "filter_rev P (x # xs) ys = filter_rev P xs (if P x then x # ys else ys)"

lemma filter_rev_eq: "filter_rev P xs ys = rev (filter P xs) @ ys"
  by (induct xs arbitrary: ys) simp_all

fun map_filter_rev :: "('a \<Rightarrow> 'b option) \<Rightarrow> 'a list \<Rightarrow> 'b list \<Rightarrow> 'b list" where
  "map_filter_rev f [] ys = ys"
| "map_filter_rev f (x # xs) ys = map_filter_rev f xs (case f x of None \<Rightarrow> ys | Some y \<Rightarrow> y # ys)"

lemma map_filter_rev_eq: "map_filter_rev f xs ys = rev (List.map_filter f xs) @ ys"
  by (induct xs arbitrary: ys) (simp_all split: option.split)

fun takeWhile_rev :: "('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "takeWhile_rev P [] ys = ys"
| "takeWhile_rev P (x # xs) ys = (if P x then takeWhile_rev P xs (x # ys) else ys)"

lemma takeWhile_rev_eq: "takeWhile_rev P xs ys = rev (takeWhile P xs) @ ys"
  by (induct xs arbitrary: ys) simp_all

fun take_rev :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "take_rev n [] ys = ys"
| "take_rev n (x # xs) ys = (if n = 0 then ys else take_rev (n - 1) xs (x # ys))"

lemma take_rev_eq: "take_rev n xs ys = rev (take n xs) @ ys"
  by (induct xs arbitrary: n ys) (simp_all add: take_Cons')

fun zip_rev :: "'a list \<Rightarrow> 'b list \<Rightarrow> ('a \<times> 'b) list \<Rightarrow> ('a \<times> 'b) list" where
  "zip_rev (x # xs) (y # ys) zs = zip_rev xs ys ((x, y) # zs)"
| "zip_rev xs ys zs = zs"

lemma zip_rev_eq: "zip_rev xs ys zs = rev (zip xs ys) @ zs"
  by (induct xs ys zs rule: zip_rev.induct) (simp_all add: zip_Cons1 split: list.split)

fun replicate_onto :: "nat \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "replicate_onto n x ys = (if n = 0 then ys else replicate_onto (n - 1) x (x # ys))"

declare replicate_onto.simps[simp del]

lemma replicate_onto_eq: "replicate_onto n x ys = replicate n x @ ys"
  by (induct n arbitrary: ys)
    (simp_all add: replicate_onto.simps[of "Suc _"] replicate_onto.simps[of 0] replicate_app_Cons_same)

fun upt_onto :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "upt_onto i j ys = (if i < j then upt_onto i (j - 1) ((j - 1) # ys) else ys)"

declare upt_onto.simps[simp del]

lemma upt_onto_eq: "upt_onto i j ys = [i..<j] @ ys"
  by (induct j arbitrary: ys) (simp_all add: upt_onto.simps[of i "Suc _"] upt_onto.simps[of i 0])

declare [[code drop: map filter List.map_filter takeWhile take zip replicate upt foldr append]]

lemma list_code[code]:
  "map f xs = rev (map_rev f xs [])"
  "filter P xs = rev (filter_rev P xs [])"
  "List.map_filter g xs = rev (map_filter_rev g xs [])"
  "takeWhile P xs = rev (takeWhile_rev P xs [])"
  "take n xs = rev (take_rev n xs [])"
  "zip xs zs = rev (zip_rev xs zs [])"
  "replicate n x = replicate_onto n x []"
  "[i..<j] = upt_onto i j []"
  "foldr h xs = fold h (rev_prepend xs [])"
  "xs @ ys = rev_prepend (rev xs) ys"
  by (simp_all add: map_rev_eq filter_rev_eq map_filter_rev_eq takeWhile_rev_eq take_rev_eq
      zip_rev_eq replicate_onto_eq upt_onto_eq foldr_conv_fold rev_prepend_eq)

text \<open>The equation of @{const foldr} does not mention @{const rev}, since the preprocessor turns
  @{text "fold h (rev xs)"} back into a @{const foldr}.  The code export removes the library's
  printing of append by OCaml's own, which is not tail-recursive.\<close>

subsection \<open>Trees\<close>

fun entries_onto :: "('a, 'b) rbt \<Rightarrow> ('a \<times> 'b) list \<Rightarrow> ('a \<times> 'b) list" where
  "entries_onto RBT_Impl.Empty xs = xs"
| "entries_onto (Branch c l k v r) xs = entries_onto l ((k, v) # entries_onto r xs)"

lemma entries_onto_eq: "entries_onto t xs = RBT_Impl.entries t @ xs"
  by (induct t arbitrary: xs) simp_all

fun keys_onto :: "('a, 'b) rbt \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "keys_onto RBT_Impl.Empty xs = xs"
| "keys_onto (Branch c l k v r) xs = keys_onto l (k # keys_onto r xs)"

lemma keys_onto_eq: "keys_onto t xs = RBT_Impl.keys t @ xs"
  by (induct t arbitrary: xs) simp_all

declare [[code drop: RBT_Impl.entries RBT_Impl.keys]]

lemma rbt_list_code[code]:
  "RBT_Impl.entries t = entries_onto t []"
  "RBT_Impl.keys t = keys_onto t []"
  by (simp_all add: entries_onto_eq keys_onto_eq)

subsection \<open>Queues and buffers\<close>

function takedropWhile_queue_rev :: "('a \<Rightarrow> bool) \<Rightarrow> 'a queue \<Rightarrow> 'a list \<Rightarrow> 'a queue \<times> 'a list" where
  "takedropWhile_queue_rev f q xs = (case safe_hd q of (None, q') \<Rightarrow> (q', rev xs)
  | (Some a, q') \<Rightarrow> if f a then takedropWhile_queue_rev f (tl_queue q') (a # xs) else (q', rev xs))"
  by pat_completeness auto
termination
  using length_tl_queue_safe_hd[OF sym]
  by (relation "measure (\<lambda>(f, q, _). length (linearize q))") (fastforce split: prod.splits)+

declare takedropWhile_queue_rev.simps[simp del]

lemma takedropWhile_queue_rev_eq:
  "takedropWhile_queue_rev f q xs = apsnd ((@) (rev xs)) (takedropWhile_queue f q)"
proof (induct f q xs rule: takedropWhile_queue_rev.induct)
  case (1 f q xs)
  obtain h q' where h: "safe_hd q = (h, q')" by fastforce
  show ?case
    using 1[OF h[symmetric]]
    by (subst takedropWhile_queue_rev.simps, subst takedropWhile_queue.simps)
      (auto simp: h simp del: takedropWhile_queue.simps split: option.split prod.split)
qed

function takeWhile_queue_rev :: "('a \<Rightarrow> bool) \<Rightarrow> 'a queue \<Rightarrow> 'a list \<Rightarrow> 'a queue" where
  "takeWhile_queue_rev f q xs = (case safe_hd q of (None, q') \<Rightarrow> fold prepend_queue xs q'
  | (Some a, q') \<Rightarrow> if f a then takeWhile_queue_rev f (tl_queue q') (a # xs)
      else fold prepend_queue xs empty_queue)"
  by pat_completeness auto
termination
  using length_tl_queue_safe_hd[OF sym]
  by (relation "measure (\<lambda>(f, q, _). length (linearize q))") (fastforce split: prod.splits)+

declare takeWhile_queue_rev.simps[simp del]

lemma takeWhile_queue_rev_eq:
  "takeWhile_queue_rev f q xs = fold prepend_queue xs (fst (takeWhile_queue f q))"
proof (induct f q xs rule: takeWhile_queue_rev.induct)
  case (1 f q xs)
  obtain h q' where h: "safe_hd q = (h, q')" by fastforce
  show ?case
    using 1[OF h[symmetric]]
    by (subst takeWhile_queue_rev.simps, subst takeWhile_queue.simps)
      (auto simp: h simp del: takeWhile_queue.simps split: option.split prod.split)
qed

lemma snd_takeWhile_queue: "snd (takeWhile_queue f q) = snd (safe_hd q)"
  by (subst takeWhile_queue.simps) (simp del: takeWhile_queue.simps split: option.split prod.split)

fun mebuf2_take_rev where
  "mebuf2_take_rev f (xs, ys) zs = (case mbuf_t_cases xs of (None, xs') \<Rightarrow> (rev zs, (xs', ys))
  | (Some x, xs') \<Rightarrow> (case mbuf_t_cases ys of (None, ys') \<Rightarrow> (rev zs, (x ## xs', ys'))
    | (Some y, ys') \<Rightarrow> mebuf2_take_rev f (xs', ys') (f x y # zs)))"

declare mebuf2_take_rev.simps[simp del]

lemma mebuf2_take_rev_eq: "mebuf2_take_rev f b zs = apfst ((@) (rev zs)) (mebuf2_take f b)"
proof (induct f b zs rule: mebuf2_take_rev.induct)
  case (1 f xs ys zs)
  obtain x xs' where x: "mbuf_t_cases xs = (x, xs')" by fastforce
  obtain y ys' where y: "mbuf_t_cases ys = (y, ys')" by fastforce
  show ?case
    using 1[OF x[symmetric] _ y[symmetric]]
    by (subst mebuf2_take_rev.simps, subst mebuf2_take.simps)
      (auto simp: x y simp del: mebuf2_take.simps split: option.split prod.split)
qed

fun meprev_next_rev where
  "meprev_next_rev I xs ts zs = (case mbuf_t_cases xs of (None, xs') \<Rightarrow> (rev zs, mbuf_t_empty, ts)
  | (Some x, xs') \<Rightarrow> (case mbuf_t_cases ts of (None, ts') \<Rightarrow> (rev zs, x ## xs', mbuf_t_empty)
  | (Some t, ts') \<Rightarrow> (case mbuf_t_cases ts' of (None, ts'') \<Rightarrow> (rev zs, x ## xs', t ## mbuf_t_empty)
  | (Some t', ts'') \<Rightarrow>
      meprev_next_rev I xs' (t' ## ts'') ((if mem I (t' - t) then x else empty_table) # zs))))"

declare meprev_next_rev.simps[simp del]

lemma meprev_next_rev_eq:
  "meprev_next_rev I xs ts zs = apfst ((@) (rev zs)) (meprev_next I xs ts)"
proof (induct I xs ts zs rule: meprev_next_rev.induct)
  case (1 I xs ts zs)
  obtain x xs' where x: "mbuf_t_cases xs = (x, xs')" by fastforce
  obtain t ts' where t: "mbuf_t_cases ts = (t, ts')" by fastforce
  obtain t' ts'' where t': "mbuf_t_cases ts' = (t', ts'')" by fastforce
  show ?case
    using 1[OF x[symmetric] _ t[symmetric] _ t'[symmetric]]
    by (subst meprev_next_rev.simps, subst meprev_next.simps)
      (auto simp: x t t' simp del: meprev_next.simps split: option.split prod.split)
qed

declare [[code drop: takedropWhile_queue takeWhile_queue mebuf2_take meprev_next]]

lemma queue_code[code]:
  "takedropWhile_queue f q = takedropWhile_queue_rev f q []"
  "takeWhile_queue f q = (takeWhile_queue_rev f q [], snd (safe_hd q))"
  "mebuf2_take h b = mebuf2_take_rev h b []"
  "meprev_next I xs ts = meprev_next_rev I xs ts []"
  by (simp_all add: takedropWhile_queue_rev_eq takeWhile_queue_rev_eq mebuf2_take_rev_eq
      meprev_next_rev_eq prod_eq_iff snd_takeWhile_queue apfst_def apsnd_def map_prod_def
      split_beta del: takedropWhile_queue.simps takeWhile_queue.simps mebuf2_take.simps
      meprev_next.simps)

(*<*)
end
(*>*)
