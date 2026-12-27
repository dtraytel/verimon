(*<*)
theory Multiway_Join
  imports Table_Sizes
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

text \<open>The masks at which a join probes its operands.\<close>

fun jreq_l :: "ejoin_plan \<Rightarrow> bool list list" where
  "jreq_l (EJGen p lk rk) = [lk]"
| "jreq_l (EJSub msk) = [msk]"
| "jreq_l _ = []"

fun jreq_r :: "ejoin_plan \<Rightarrow> bool list list" where
  "jreq_r (EJGen p lk rk) = [rk]"
| "jreq_r (EJSup msk) = [msk]"
| "jreq_r _ = []"

definition step_req :: "nat \<Rightarrow> join_step \<Rightarrow> bool list list" where
  "step_req k ops = concat (map (\<lambda>(i, p, _). if i = k then jreq_r p else []) ops)"

fun start_req :: "join_step list \<Rightarrow> bool list list" where
  "start_req (((_, p, _) # _) # _) = jreq_l p"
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

subsection \<open>The smallest operand\<close>

text \<open>The position of the smallest of several tables, given by the rooms that they leave (@{const
  room}).  Two tables are not compared: their join is the same from either side.  The bound starts at
  two, so that next to a table with one tuple hardly anything is counted.\<close>

partial_function (tailrec) smallest :: "nat \<Rightarrow> (nat \<Rightarrow> nat) list \<Rightarrow> nat" where
  "smallest n rs = (if length rs \<le> 2 then 0
     else let ms = map (\<lambda>r. r n) rs; m = foldr max ms 0
       in if m = 0 \<and> 0 < n then smallest (8 * n) rs else length (takeWhile (\<lambda>r. r \<noteq> m) ms))"

declare smallest.simps[code]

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

text \<open>The join is written for any representation @{typ 't} of tables, given its translations
  @{text st} to and @{text em} from sets, the room @{text rm} and the membership test @{text mb} of
  a table, its binary join @{text jn}, and @{text ix}, which gives the lists of a table's tuples by
  their key where the table has an index at a mask.  The evaluator over indexed tables instantiates
  it, too.\<close>

definition operand :: "(utable \<Rightarrow> 't) \<Rightarrow> 't list \<Rightarrow> nat \<Rightarrow> 't" where
  "operand em us i = (case drop i us of [] \<Rightarrow> em {} | u # _ \<Rightarrow> u)"

text \<open>An extender has the plan of an operand and finds the operand's tuples that match a tuple of
  the present table.  An operand that is much larger than the present table is not used to extend its
  tuples, only to test them.\<close>

type_synonym extender = "mrg list \<times> bool list \<times> (event_data tuple \<Rightarrow> event_data tuple list)"

definition extenders :: "('t \<Rightarrow> utable) \<Rightarrow> (utable \<Rightarrow> 't) \<Rightarrow> (nat \<Rightarrow> 't \<Rightarrow> nat) \<Rightarrow>
    ('t \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> event_data tuple list) option) \<Rightarrow> 't list \<Rightarrow> join_step \<Rightarrow>
    utable \<Rightarrow> extender list" where
  "extenders st em rm ix us ops A = (let n = Suc (16 * card A) in
     List.map_filter (\<lambda>(i, p, _). case p of
         EJGen p lk rk \<Rightarrow> let u = operand em us i in
           if 0 < rm n u then
             Some (p, lk, case ix u rk of
                 None \<Rightarrow> let m = key_index lk rk A (st u) in bucket m
               | Some h \<Rightarrow> h)
           else None
       | _ \<Rightarrow> None) ops)"

definition in_operands :: "(utable \<Rightarrow> 't) \<Rightarrow> ('t \<Rightarrow> event_data tuple \<Rightarrow> bool) \<Rightarrow> 't list \<Rightarrow>
    join_step \<Rightarrow> event_data tuple \<Rightarrow> bool" where
  "in_operands em mb us ops = (let ts = map (\<lambda>(i, _, msk). (mb (operand em us i), msk)) ops
     in (\<lambda>x. list_all (\<lambda>(m, msk). m (eproj msk x)) ts))"

definition extend_tuple :: "(event_data tuple \<Rightarrow> bool) \<Rightarrow> extender \<Rightarrow> extender list \<Rightarrow>
    event_data tuple \<Rightarrow> utable \<Rightarrow> utable" where
  "extend_tuple test e es a acc =
     (let cands = (\<lambda>(p, lk, h). (h (eproj lk a), p)); (bs, p) = shortest (map cands es) (cands e)
      in fold (\<lambda>b acc. let x = emerge p a b in if test x then Set.insert x acc else acc) bs acc)"

text \<open>If the first operand of a step is small, a tuple has few partners in it: they are joined
  pairwise, and the other operands tested.\<close>

definition join_step :: "('t \<Rightarrow> utable) \<Rightarrow> (utable \<Rightarrow> 't) \<Rightarrow> (nat \<Rightarrow> 't \<Rightarrow> nat) \<Rightarrow>
    ('t \<Rightarrow> event_data tuple \<Rightarrow> bool) \<Rightarrow> (ejoin_plan \<Rightarrow> 't \<Rightarrow> bool \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow>
    ('t \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> event_data tuple list) option) \<Rightarrow> 't list \<Rightarrow>
    join_step \<Rightarrow> 't \<Rightarrow> 't" where
  "join_step st em rm mb jn ix us ops A = (case ops of
     [] \<Rightarrow> A
   | (i, p, _) # ops' \<Rightarrow> let u = operand em us i in if ops' = [] then jn p A True u else
       (case (if 0 < rm 64 u then [] else extenders st em rm ix us ops (st A)) of
          [] \<Rightarrow> em (Set.filter (in_operands em mb us ops') (st (jn p A True u)))
        | e # es \<Rightarrow> em (fold (extend_tuple (in_operands em mb us ops) e es) (csl (st A)) {})))"

subsection \<open>The join of the evaluator\<close>

text \<open>A group joins the operands at its positions, and the results of the components are joined like
  operands.  An empty operand of another component ends the join before the components are computed;
  within one, the join starts with it.  The negated operands come last.\<close>

definition eval_group :: "('t \<Rightarrow> utable) \<Rightarrow> (utable \<Rightarrow> 't) \<Rightarrow> (nat \<Rightarrow> 't \<Rightarrow> nat) \<Rightarrow>
    ('t \<Rightarrow> event_data tuple \<Rightarrow> bool) \<Rightarrow> (ejoin_plan \<Rightarrow> 't \<Rightarrow> bool \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow>
    ('t \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> event_data tuple list) option) \<Rightarrow> 't list \<Rightarrow>
    join_group \<Rightarrow> 't" where
  "eval_group st em rm mb jn ix us g =
     (let (i, steps) = g ! smallest 2 (map (\<lambda>u n. rm n u) (map (\<lambda>(i, _). operand em us i) g))
      in fold (join_step st em rm mb jn ix us) steps (operand em us i))"

definition multi_join :: "('t \<Rightarrow> utable) \<Rightarrow> (utable \<Rightarrow> 't) \<Rightarrow> (nat \<Rightarrow> 't \<Rightarrow> nat) \<Rightarrow>
    ('t \<Rightarrow> event_data tuple \<Rightarrow> bool) \<Rightarrow> (ejoin_plan \<Rightarrow> 't \<Rightarrow> bool \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow>
    ('t \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> event_data tuple list) option) \<Rightarrow> join_plan \<Rightarrow>
    ejoin_plan list \<Rightarrow> 't list \<Rightarrow> 't" where
  "multi_join st em rm mb jn ix pl ns us = (case pl of (ms, gs, g) \<Rightarrow>
     let n = length ms; pos = take n us; eval = eval_group st em rm mb jn ix in
     if 1 < length gs \<and> list_ex (\<lambda>u. 0 < rm 1 u) pos then em {}
     else fold (\<lambda>(p, u) A. jn p A False u) (zip ns (drop n us)) (eval (map (eval pos) gs) g))"

definition gmulti_join :: "join_plan \<Rightarrow> ejoin_plan list \<Rightarrow> utable list \<Rightarrow> utable" where
  "gmulti_join = multi_join (\<lambda>T. T) (\<lambda>T. T) room (\<lambda>T x. x \<in> T) gbin_join (\<lambda>_ _. None)"

(*<*)
end
(*>*)
