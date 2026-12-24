(*<*)
theory Multiway_Join
  imports Exec_Tables "Monitor_Impl.Monomorphic_Instance"
begin
(*>*)

section \<open>Multi-way join\<close>

text \<open>
  The kernel's @{const mmulti_join} joins its operands in the order of the formula.  The
  executable join follows an order planned from the columns.  Operands connected by shared columns
  form a component; every component is joined on its own, and the results are combined by cross
  products.  The join of a component starts with its smallest operand, and every next one shares
  columns with those joined before it.  Operands that add the same new columns, such as
  @{text "B(y,z)"} and @{text "C(z,x)"} to @{text "A(x,y)"}, are joined in one step, which extends a
  tuple by the shortest of their lists of matching tuples and tests the others.  A conjunction with
  a cycle whose operands have similar sizes is thus joined without the intermediate results of a
  pairwise join, which can be much larger than its result.
\<close>

subsection \<open>Join plans\<close>

text \<open>An entry of a step holds an operand's position, its plan against the columns joined so far,
  and the positions of its columns among those after the step.\<close>

type_synonym join_step = "(nat \<times> ejoin_plan \<times> bool list) list"

text \<open>The best operand has no new columns; then come one that has all the present columns, one
  that shares some, and one that shares none.\<close>

fun join_rank :: "ejoin_plan \<Rightarrow> nat" where
  "join_rank (EJSup msk) = 1"
| "join_rank (EJGen p lk rk) = (if True \<in> set lk then 2 else 3)"
| "join_rank p = 0"

definition join_next :: "cols \<Rightarrow> (nat \<times> cols) list \<Rightarrow>
    cols \<times> (nat \<times> cols) list \<times> (nat \<times> cols) list" where
  "join_next acc ops =
     (let rank = (\<lambda>(i, c). join_rank (mk_djoin acc c)); new = (\<lambda>(i, c). merge_cols acc c);
          x = arg_min_list rank ops
      in (new x, partition (\<lambda>y. y = x \<or> rank x = 2 \<and> rank y = 2 \<and> new y = new x) ops))"

lemma join_nextD:
  assumes "join_next acc ops = (m, now, later)" and "ops \<noteq> []"
  shows "now \<noteq> []" and "set ops = set now \<union> set later" and "length later < length ops"
    and "(i, c) \<in> set now \<Longrightarrow> merge_cols acc c = m"
  using assms arg_min_list_in[OF assms(2), of "\<lambda>(i, c). join_rank (mk_djoin acc c)"]
  by (auto simp: join_next_def Let_def filter_empty_conv intro!: length_filter_less
      split: prod.splits)

function (sequential) join_steps :: "cols \<Rightarrow> (nat \<times> cols) list \<Rightarrow> join_step list" where
  "join_steps acc [] = []"
| "join_steps acc ops = (case join_next acc ops of (m, now, later) \<Rightarrow>
     map (\<lambda>(i, c). (i, mk_djoin acc c, mrg_left_key (mrg_plan m c))) now # join_steps m later)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(_, ops). length ops)") (auto dest!: join_nextD(3)[OF sym])

fun eands_cols :: "cols \<Rightarrow> cols list \<Rightarrow> cols" where
  "eands_cols acc [] = acc"
| "eands_cols acc (c # cs) = eands_cols (merge_cols acc c) cs"

text \<open>The plan of a group of operands has the steps that follow for every operand it can start
  with.\<close>

type_synonym join_group = "(nat \<times> join_step list) list"

definition join_group :: "(nat \<times> cols) list \<Rightarrow> join_group" where
  "join_group ops = map (\<lambda>(i, c). (i, join_steps c (removeAll (i, c) ops))) ops"

fun components :: "(nat \<times> cols) list \<Rightarrow> (nat \<times> cols) list list" where
  "components [] = []"
| "components ((i, c) # ops) =
     (let (near, far) = partition (list_ex (\<lambda>(_, d). list_ex (\<lambda>x. x \<in> set d) c)) (components ops)
      in ((i, c) # concat near) # far)"

lemma set_components: "(\<Union>ops \<in> set (components ops0). set ops) = set ops0"
  by (induct ops0 rule: components.induct) auto

lemma components_ne: "ops \<in> set (components ops0) \<Longrightarrow> ops \<noteq> []"
  by (induct ops0 rule: components.induct) auto

text \<open>A node is asked for the masks at which its consumer probes its result.\<close>

fun jreq_l :: "ejoin_plan \<Rightarrow> bool \<Rightarrow> bool list list" where
  "jreq_l (EJGen p lk rk) True = [lk]"
| "jreq_l (EJSub msk) True = [msk]"
| "jreq_l _ _ = []"

fun jreq_r :: "ejoin_plan \<Rightarrow> bool \<Rightarrow> bool list list" where
  "jreq_r (EJGen p lk rk) True = [rk]"
| "jreq_r (EJSup msk) True = [msk]"
| "jreq_r _ _ = []"

fun step_req :: "nat \<Rightarrow> join_step \<Rightarrow> bool list list" where
  "step_req k ((i, p, _) # _) = (if i = k then jreq_r p True else [])"
| "step_req k [] = []"

fun start_req :: "join_step list \<Rightarrow> bool list list" where
  "start_req (((_, p, _) # _) # _) = jreq_l p True"
| "start_req _ = []"

definition group_req :: "nat \<Rightarrow> join_group \<Rightarrow> bool list list" where
  "group_req k g = concat (map (\<lambda>(i, st).
     (if i = k then start_req st else []) @ concat (map (step_req k) st)) g)"

text \<open>The plan of a join consists of the masks at which the joins probe each operand, the groups of
  its components, and the group that joins their results.\<close>

type_synonym join_plan = "bool list list list \<times> join_group list \<times> join_group"

definition join_plan :: "cols list \<Rightarrow> join_plan" where
  "join_plan cs =
     (let comps = components (zip [0..<length cs] cs); gs = map join_group comps
      in (map (\<lambda>k. remdups (concat (map (group_req k) gs))) [0..<length cs], gs,
          join_group (zip [0..<length comps] (map (\<lambda>ops. eands_cols [] (map snd ops)) comps))))"

subsection \<open>Comparing sizes\<close>

text \<open>Sizes are compared by counting up to a bound, so a large table next to a small one costs
  no more than the small one.  Two tables are not compared: their join is the same from either
  side.\<close>

definition room :: "nat \<Rightarrow> utable \<Rightarrow> nat" where
  "room n X = n - card X"

fun rbt_room :: "nat \<Rightarrow> ('a, 'b) rbt \<Rightarrow> nat" where
  "rbt_room n RBT_Impl.Empty = n"
| "rbt_room n (Branch c l k v r) =
     (if n = 0 then 0 else let m = rbt_room n l in if m = 0 then 0 else rbt_room (m - 1) r)"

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

function smallest :: "nat \<Rightarrow> utable list \<Rightarrow> nat" where
  "smallest n Xs = (if length Xs \<le> 2 then 0
     else let rs = map (room n) Xs; m = foldr max rs 0
       in if m = 0 \<and> 0 < n then smallest (8 * n) Xs else length (takeWhile (\<lambda>r. r \<noteq> m) rs))"
  by pat_completeness auto
termination
proof (relation "measure (\<lambda>(n, Xs). Suc (card (hd Xs)) - n)", goal_cases)
  case (2 n Xs)
  then show ?case by (cases Xs) (auto simp: room_def)
qed simp

declare smallest.simps[simp del]

subsection \<open>Joining several operands at once\<close>

text \<open>The index of an operand holds only the keys that occur on the other side.\<close>

definition key_index_step :: "bool list \<Rightarrow> event_data tuple \<Rightarrow>
    (event_data tuple, event_data tuple list) mapping \<Rightarrow>
    (event_data tuple, event_data tuple list) mapping" where
  "key_index_step rk b m = (let k = eproj rk b in case Mapping.lookup m k of
       None \<Rightarrow> m
     | Some l \<Rightarrow> Mapping.update k (b # l) m)"

definition key_index :: "bool list \<Rightarrow> bool list \<Rightarrow> utable \<Rightarrow> utable \<Rightarrow>
    (event_data tuple, event_data tuple list) mapping" where
  "key_index lk rk A B = fold (key_index_step rk) (csl B)
     (fold (\<lambda>a. Mapping.update (eproj lk a) []) (csl A) Mapping.empty)"

fun shorter :: "'a list \<Rightarrow> 'b list \<Rightarrow> bool" where
  "shorter (x # xs) (y # ys) = shorter xs ys"
| "shorter xs ys = (xs = [])"

fun shortest :: "('a list \<times> 'b) list \<Rightarrow> 'a list \<times> 'b \<Rightarrow> 'a list \<times> 'b" where
  "shortest [] x = x"
| "shortest (y # ys) x = shortest ys (if shorter (fst x) (fst y) then x else y)"

lemma shortest_in: "shortest ys x \<in> set (x # ys)"
  by (induct ys arbitrary: x) (auto split: if_splits)

text \<open>An operand that is much larger than the present table is not indexed, only tested.\<close>

definition extenders :: "utable list \<Rightarrow> join_step \<Rightarrow> utable \<Rightarrow>
    (mrg list \<times> bool list \<times> (event_data tuple, event_data tuple list) mapping) list" where
  "extenders us ops A = (let n = Suc (16 * card A) in
     List.map_filter (\<lambda>(i, p, _). case p of
         EJGen p lk rk \<Rightarrow> if 0 < room n (us ! i) then Some (p, lk, key_index lk rk A (us ! i)) else None
       | _ \<Rightarrow> None) ops)"

definition in_operands :: "utable list \<Rightarrow> join_step \<Rightarrow> event_data tuple \<Rightarrow> bool" where
  "in_operands us ops x = list_all (\<lambda>(i, _, msk). eproj msk x \<in> us ! i) ops"

definition extend_tuple where
  "extend_tuple us ops e es a acc =
     (let cands = (\<lambda>(p, lk, m). (bucket m (eproj lk a), p)); (bs, p) = shortest (map cands es) (cands e)
      in fold (\<lambda>b acc. let x = emerge p a b in
           if in_operands us ops x then Set.insert x acc else acc) bs acc)"

text \<open>A step is given the join with each operand as a function of the plan: the evaluator over
  indexed tables probes the operand's index.\<close>

definition join_step :: "(ejoin_plan \<Rightarrow> utable) list \<Rightarrow> utable list \<Rightarrow> join_step \<Rightarrow> utable \<Rightarrow> utable" where
  "join_step js us ops A = (case ops of
     [] \<Rightarrow> A
   | (i, p, _) # ops' \<Rightarrow> if ops' = [] then (js ! i) p else
       (case extenders us ops A of
          [] \<Rightarrow> Set.filter (in_operands us ops') ((js ! i) p)
        | e # es \<Rightarrow> fold (extend_tuple us ops e es) (csl A) {}))"

subsection \<open>The join of the evaluator\<close>

fun gands_neg :: "ejoin_plan list \<Rightarrow> 'b :: ccompare list set \<Rightarrow> 'b list set list \<Rightarrow>
    'b list set" where
  "gands_neg [] t us = t"
| "gands_neg (p # ps) t [] = t"
| "gands_neg (p # ps) t (u # us) = gands_neg ps (gbin_join p t False u) us"

text \<open>The join is written for any representation @{typ 't} of tables, given its translations from
  and to sets and its binary join: the evaluator over indexed tables instantiates it, too.  A group
  joins the operands at its positions, and the results of the components are joined like operands.
  An empty operand ends the join at once.\<close>

definition eval_group :: "('t \<Rightarrow> utable) \<Rightarrow> (utable \<Rightarrow> 't) \<Rightarrow> (ejoin_plan \<Rightarrow> 't \<Rightarrow> 't \<Rightarrow> utable) \<Rightarrow>
    't list \<Rightarrow> utable list \<Rightarrow> join_group \<Rightarrow> utable" where
  "eval_group st em jn us ts g =
     (let (i, steps) = g ! smallest 16 (map (\<lambda>(i, _). ts ! i) g) in case drop i us of
        [] \<Rightarrow> {}
      | u # _ \<Rightarrow> st (fold (\<lambda>ops A. em (join_step (map (\<lambda>u p. jn p A u) us) ts ops (st A))) steps u))"

definition multi_join :: "('t \<Rightarrow> utable) \<Rightarrow> (utable \<Rightarrow> 't) \<Rightarrow> (ejoin_plan \<Rightarrow> 't \<Rightarrow> 't \<Rightarrow> utable) \<Rightarrow>
    join_plan \<Rightarrow> ejoin_plan list \<Rightarrow> 't list \<Rightarrow> utable" where
  "multi_join st em jn pl ns us = (case pl of (ms, gs, g) \<Rightarrow>
     let n = length ms; pos = take n us; ts = map st pos in
     if list_ex (\<lambda>T. Set.is_empty T) ts then {} else
       let rs = map (eval_group st em jn pos ts) gs in
       gands_neg ns (eval_group (\<lambda>T. T) (\<lambda>T. T) (\<lambda>p A B. gbin_join p A True B) rs rs g)
         (map st (drop n us)))"

definition gmulti_join :: "join_plan \<Rightarrow> ejoin_plan list \<Rightarrow> utable list \<Rightarrow> utable" where
  "gmulti_join = multi_join (\<lambda>T. T) (\<lambda>T. T) (\<lambda>p A B. gbin_join p A True B)"

(*<*)
end
(*>*)
