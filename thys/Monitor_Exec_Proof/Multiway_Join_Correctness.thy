(*<*)
theory Multiway_Join_Correctness
  imports "Monitor_Exec.Multiway_Join" Exec_Tables_Simulation
begin
(*>*)

section \<open>Correctness of the multi-way join\<close>

text \<open>The join of tables over ascending columns is the set of the tuples over the union of their
  columns whose restriction to each operand's columns is in the operand's table.  This description
  does not depend on the order of the joins.\<close>

subsection \<open>Pairwise joins\<close>

lemma eframe_same: "sorted_wrt (<) c \<Longrightarrow> eframe c c"
  by (simp add: eframe_def strict_sorted_iff)

lemma etabc_iff:
  assumes "eframe ks cs" "table ks T"
  shows "x \<in> etabc ks cs T \<longleftrightarrow> wf_tuple cs x \<and> restrict ks cs x \<in> T"
proof -
  have "restrict cs ks (restrict ks cs x) = x" if "wf_tuple cs x"
    using restrict_inv'[OF assms(1)] that by (simp add: wf_tuple_def)
  then show ?thesis
    using assms(2) restrict_inv[OF assms(1)] by (force simp: etabc_def table_def)
qed

lemma gbin_join_iff:
  assumes c: "sorted_wrt (<) c" and d: "sorted_wrt (<) d"
    and A: "table c (A :: event_data table)" "finite A" and B: "table d B" "finite B"
  shows "x \<in> gbin_join (mk_djoin c d) A True B \<longleftrightarrow> wf_tuple (merge_cols c d) x \<and>
    restrict c (merge_cols c d) x \<in> A \<and> restrict d (merge_cols c d) x \<in> B"
proof -
  note f = eframe_same[OF c] eframe_same[OF d]
  note dc = eframeD(1)[OF f(1)] and dd = eframeD(1)[OF f(2)]
  let ?j = "join c A True d B"
  have "gbin_join (mk_djoin c d) A True B = etabc (cols_union c d) (merge_cols c d) ?j"
    using gbin_join_join[OF f A(1) B(1) _ A(2) B(2), of True] A B dc dd by (simp add: etabc_same)
  moreover have "table (cols_union c d) ?j" using A B by (intro join_table) auto
  ultimately show ?thesis
    using join_restrict[OF dc dd A(1) B(1), of True "restrict (cols_union c d) (merge_cols c d) x"]
    by (simp add: etabc_iff[OF eframe_merge[OF f]] restrict_restrict)
qed

lemma gbin_join_neg:
  assumes c: "sorted_wrt (<) c" and d: "sorted_wrt (<) d" and sub: "set d \<subseteq> set c"
    and A: "table c (A :: event_data table)" "finite A" and B: "table d B" "finite B"
  shows "gbin_join (mk_djoin c d) A False B = {x \<in> A. restrict d c x \<notin> B}"
proof -
  note f = eframe_same[OF c] eframe_same[OF d]
  note dc = eframeD(1)[OF f(1)] and dd = eframeD(1)[OF f(2)]
  have j: "join c A False d B = {x \<in> A. restrict d c x \<notin> B}"
    using join_sub_eq[OF dc dd A(1) B(1) sub, of False] by simp
  have "table c {x \<in> A. restrict d c x \<notin> B}" using A(1) by (auto simp: table_def)
  then show ?thesis
    using gbin_join_join[OF f A(1) B(1) _ A(2) B(2), of False] sub A B dc dd
    by (simp add: etabc_same etabc_join_sub_res[OF f sub] j)
qed

lemma gands_neg_eq:
  assumes "sorted_wrt (<) c" and "table c (A :: event_data table)" "finite A"
    and "list_all2 (\<lambda>d B. sorted_wrt (<) d \<and> set d \<subseteq> set c \<and> table d B \<and> finite B) ds Bs"
  shows "fold (\<lambda>(p, u) A. gbin_join p A False u) (zip (map (mk_djoin c) ds) Bs) A =
    {x \<in> A. list_all2 (\<lambda>d B. restrict d c x \<notin> B) ds Bs}"
  using assms(4,2,3)
proof (induct ds Bs arbitrary: A rule: list_all2_induct)
  case (Cons d ds B Bs)
  let ?A = "{x \<in> A. restrict d c x \<notin> B}"
  have "table c ?A" "finite ?A" using Cons(4,5) by (auto simp: table_def)
  then show ?case using Cons(1,3-5) gbin_join_neg[OF assms(1), of d A B] by auto
qed simp

subsection \<open>Joining several operands at once\<close>

lemma map_tup_get: "wf_tuple c a \<Longrightarrow> distinct c \<Longrightarrow> map (tup_get c a) c = a"
  using restrict_idle[of c a] by (simp add: restrict_def)

lemma restrict_map_fun: "set d \<subseteq> set c \<Longrightarrow> restrict d c (map h c) = map h d"
  by (auto simp: restrict_def tup_get_def map_of_zip_map)

lemma emerge_restrict:
  assumes c: "sorted_wrt (<) c" and d: "sorted_wrt (<) d" and x: "wf_tuple (merge_cols c d) x"
  defines "p \<equiv> mrg_plan c d" and "a \<equiv> restrict c (merge_cols c d) x" and "b \<equiv> restrict d (merge_cols c d) x"
  shows "emerge p a b = x" and "eproj (mrg_left_key p) a = eproj (mrg_right_key p) b"
proof -
  have dm: "distinct (merge_cols c d)"
    using sorted_merge_cols[OF c d] by (simp add: strict_sorted_iff)
  have "ejoin1 p a b = Some x"
    using ejoin1_mrg_plan[OF c d, of "tup_get (merge_cols c d) x" "tup_get (merge_cols c d) x"]
      map_tup_get[OF x dm] by (simp add: p_def a_def b_def restrict_def)
  moreover have "length a = length (filter (\<lambda>m. m \<noteq> MRgt) p)" "length b = length (filter (\<lambda>m. m \<noteq> MLft) p)"
    by (simp_all add: a_def b_def p_def length_filter_mrg_plan_left length_filter_mrg_plan_right)
  ultimately show "emerge p a b = x" and "eproj (mrg_left_key p) a = eproj (mrg_right_key p) b"
    by (simp_all add: ejoin1_dmerge split: if_splits)
qed

lemma restrict_emerge:
  assumes c: "sorted_wrt (<) c" and d: "sorted_wrt (<) d" and a: "wf_tuple c a" and b: "wf_tuple d b"
  defines "p \<equiv> mrg_plan c d"
  assumes k: "eproj (mrg_left_key p) a = eproj (mrg_right_key p) b"
  shows "wf_tuple (merge_cols c d) (emerge p a b)"
    and "restrict c (merge_cols c d) (emerge p a b) = a"
    and "restrict d (merge_cols c d) (emerge p a b) = b"
proof -
  have dc: "distinct c" "distinct d" using c d by (simp_all add: strict_sorted_iff)
  define h where "h = (\<lambda>y. if y \<in> set c then tup_get c a y else tup_get d b y)"
  have "length a = length (filter (\<lambda>m. m \<noteq> MRgt) p)" "length b = length (filter (\<lambda>m. m \<noteq> MLft) p)"
    using a b by (simp_all add: p_def wf_tuple_def length_filter_mrg_plan_left length_filter_mrg_plan_right)
  then have "ejoin1 p a b = Some (emerge p a b)" using k by (simp add: ejoin1_dmerge)
  moreover have "ejoin1 p a b = (if \<forall>y \<in> set c \<inter> set d. tup_get c a y = tup_get d b y
      then Some (map h (merge_cols c d)) else None)"
    using ejoin1_mrg_plan[OF c d, of "tup_get c a" "tup_get d b"]
    by (simp add: map_tup_get[OF a dc(1)] map_tup_get[OF b dc(2)] p_def h_def)
  ultimately have e: "emerge p a b = map h (merge_cols c d)"
    and ag: "\<forall>y \<in> set c \<inter> set d. tup_get c a y = tup_get d b y"
    by (simp_all split: if_split_asm)
  show "wf_tuple (merge_cols c d) (emerge p a b)" by (simp add: e wf_tuple_def)
  have "map h c = map (tup_get c a) c" by (simp add: h_def)
  then show "restrict c (merge_cols c d) (emerge p a b) = a"
    using map_tup_get[OF a dc(1)] by (simp add: e restrict_map_fun set_merge_cols)
  have "map h d = map (tup_get d b) d" using ag by (simp add: h_def)
  then show "restrict d (merge_cols c d) (emerge p a b) = b"
    using map_tup_get[OF b dc(2)] by (simp add: e restrict_map_fun set_merge_cols)
qed

lemma eproj_restrict:
  assumes "sorted_wrt (<) m" and "sorted_wrt (<) d" and "set d \<subseteq> set m" and "wf_tuple m x"
  shows "eproj (mrg_left_key (mrg_plan m d)) x = restrict d m x"
  using eproj_mrg_left_key[OF assms(1-3), of "tup_get m x"] map_tup_get[OF assms(4)] assms(1)
  by (simp add: restrict_def strict_sorted_iff)

lemma bucket_key_index_step:
  "bucket (key_index_step rk b m) k =
     (if eproj rk b = k \<and> k \<in> Mapping.keys m then b # bucket m k else bucket m k)"
  "Mapping.keys (key_index_step rk b m) = Mapping.keys m"
  by (auto simp: key_index_step_def bucket_def Let_def Mapping.lookup_update' keys_dom_lookup
      split: option.split if_split_asm)

lemma bucket_key_index:
  assumes "a \<in> set (csl A)"
  shows "bucket (key_index lk rk A B) (eproj lk a) = rev (filter (\<lambda>b. eproj rk b = eproj lk a) (csl B))"
proof -
  let ?m = "fold (\<lambda>a. Mapping.update (eproj lk a) []) (csl A) Mapping.empty"
  have 1: "Mapping.keys (fold (\<lambda>a. Mapping.update (eproj lk a) []) xs m) = eproj lk ` set xs \<union> Mapping.keys m"
    for xs and m :: "(event_data tuple, event_data tuple list) mapping"
    by (induct xs arbitrary: m) auto
  have 2: "\<forall>k. bucket m k = [] \<Longrightarrow> bucket (fold (\<lambda>a. Mapping.update (eproj lk a) []) xs m) k = []"
    for xs m and k :: "event_data tuple"
  proof (induct xs arbitrary: m)
    case (Cons x xs)
    show ?case unfolding fold.simps comp_def
      by (rule Cons(1)) (use Cons(2) in \<open>auto simp: bucket_def Mapping.lookup_update'\<close>)
  qed simp
  have 3: "k \<in> Mapping.keys m \<Longrightarrow> bucket (fold (key_index_step rk) ys m) k =
      rev (filter (\<lambda>b. eproj rk b = k) ys) @ bucket m k" for ys m k
    by (induct ys arbitrary: m) (auto simp: bucket_key_index_step)
  have "bucket ?m (eproj lk a) = []" by (rule 2) (simp add: bucket_def)
  then show ?thesis unfolding key_index_def
    using assms by (subst 3) (simp_all add: 1)
qed

lemma fold_insert_if: "fold (\<lambda>b acc. let x = f b in if P x then Set.insert x acc else acc) bs acc =
    {x \<in> f ` set bs. P x} \<union> acc"
  by (induct bs arbitrary: acc) (auto simp: Let_def)

lemma set_map_filter: "set (List.map_filter f xs) = {y. \<exists>x \<in> set xs. f x = Some y}"
  by (induct xs) (auto split: option.split)

lemma mk_djoin_EJGen: "mk_djoin c d = EJGen p lk rk \<Longrightarrow>
    p = mrg_plan c d \<and> lk = mrg_left_key p \<and> rk = mrg_right_key p"
  by (auto simp: mk_djoin_def Let_def split: if_splits)

text \<open>The operands of a step, each with its position and columns.\<close>

definition step_of :: "cols \<Rightarrow> cols \<Rightarrow> (nat \<times> cols) list \<Rightarrow> join_step" where
  "step_of c m ops = map (\<lambda>(i, d). (i, mk_djoin c d, mrg_left_key (mrg_plan m d))) ops"

definition wf_ops :: "utable list \<Rightarrow> (nat \<times> cols) list \<Rightarrow> bool" where
  "wf_ops us ops \<longleftrightarrow> (\<forall>i d. (i, d) \<in> set ops \<longrightarrow> i < length us \<and> sorted_wrt (<) d \<and> table d (us ! i) \<and> finite (us ! i))"

definition in_ops :: "utable list \<Rightarrow> (nat \<times> cols) list \<Rightarrow> cols \<Rightarrow> event_data tuple \<Rightarrow> bool" where
  "in_ops us ops m x \<longleftrightarrow> (\<forall>i d. (i, d) \<in> set ops \<longrightarrow> restrict d m x \<in> us ! i)"

text \<open>The join's functions on sets.\<close>

abbreviation set_step :: "utable list \<Rightarrow> join_step \<Rightarrow> utable \<Rightarrow> utable" where
  "set_step us \<equiv> join_step (\<lambda>T. T) (\<lambda>T. T) room (\<lambda>T x. x \<in> T) gbin_join (\<lambda>_ _. None) us"

abbreviation set_extenders where
  "set_extenders \<equiv> extenders (\<lambda>T. T) (\<lambda>T. T) room (\<lambda>_ _. None)"

abbreviation in_tables where
  "in_tables \<equiv> in_operands (\<lambda>T. T) (\<lambda>T x. x \<in> T)"

lemma operand_nth: "i < length us \<Longrightarrow> operand em us i = us ! i"
  by (simp add: operand_def Cons_nth_drop_Suc[symmetric])

lemma in_operands_iff:
  assumes "sorted_wrt (<) m" "wf_ops us ops" "\<And>i d. (i, d) \<in> set ops \<Longrightarrow> set d \<subseteq> set m" "wf_tuple m x"
  shows "in_tables us (step_of c m ops) x \<longleftrightarrow> in_ops us ops m x"
  using assms by (fastforce simp: in_operands_def in_ops_def step_of_def wf_ops_def list_all_iff eproj_restrict operand_nth)

lemma join_step_eq:
  assumes c: "sorted_wrt (<) c" and A: "table c A" "finite A" and ops: "wf_ops us ops" "ops \<noteq> []"
    and m: "\<And>i d. (i, d) \<in> set ops \<Longrightarrow> merge_cols c d = m"
  shows "set_step us (step_of c m ops) A =
    {x. wf_tuple m x \<and> restrict c m x \<in> A \<and> in_ops us ops m x}"
proof -
  obtain i d ops' where o: "ops = (i, d) # ops'" using ops(2) by (cases ops) auto
  have md: "merge_cols c d = m" by (rule m[of i d]) (simp add: o)
  have sm: "sorted_wrt (<) m"
    using ops(1) sorted_merge_cols[OF c, of d] unfolding md by (simp add: o wf_ops_def)
  have sub: "set d \<subseteq> set m" if "(i, d) \<in> set ops" for i d
    using set_merge_cols[of c d] unfolding m[OF that] by simp
  have first: "x \<in> gbin_join (mk_djoin c d) A True (us ! i) \<longleftrightarrow>
      wf_tuple m x \<and> restrict c m x \<in> A \<and> restrict d m x \<in> us ! i" for x
    using gbin_join_iff[OF c _ A, of d "us ! i" x] ops(1) unfolding md by (simp add: o wf_ops_def)
  have i: "i < length us" using ops(1) by (simp add: o wf_ops_def)
  show ?thesis
  proof (cases "ops' = [] \<or> 0 < room 64 (us ! i) \<or> set_extenders us (step_of c m ops) A = []")
    case True
    have "x \<in> set_step us (step_of c m ops) A \<longleftrightarrow>
        x \<in> gbin_join (mk_djoin c d) A True (us ! i) \<and> in_tables us (step_of c m ops') x" for x
      using True i by (auto simp: join_step_def Let_def o step_of_def in_operands_def operand_nth)
    moreover have "in_tables us (step_of c m ops') x \<longleftrightarrow> in_ops us ops' m x" if "wf_tuple m x" for x
    proof (rule in_operands_iff[OF sm _ _ that])
      show "wf_ops us ops'" using ops(1) by (simp add: o wf_ops_def)
      show "set d' \<subseteq> set m" if "(j, d') \<in> set ops'" for j d' using sub[of j d'] that by (simp add: o)
    qed
    ultimately show ?thesis by (auto simp: first o in_ops_def)
  next
    case False
    then obtain e es where e: "set_extenders us (step_of c m ops) A = e # es" and ne: "ops' \<noteq> []"
      and large: "\<not> 0 < room 64 (us ! i)"
      by (cases "set_extenders us (step_of c m ops) A") auto
    have ext: "extend_tuple (in_tables us (step_of c m ops)) e es a acc =
        {x. wf_tuple m x \<and> restrict c m x = a \<and> in_ops us ops m x} \<union> acc" if a: "a \<in> A" for a acc
    proof -
      let ?cand = "\<lambda>(p, lk, h). (h (eproj lk a), p :: mrg list)"
      obtain bs p where sh: "shortest (map ?cand es) (?cand e) = (bs, p)" by fastforce
      then have "(bs, p) \<in> set (map ?cand (set_extenders us (step_of c m ops) A))"
        using shortest_in[of "map ?cand es" "?cand e"] by (simp add: e)
      then obtain j d' lk rk where j: "(j, d') \<in> set ops" "mk_djoin c d' = EJGen p lk rk"
        "bs = bucket (key_index lk rk A (operand (\<lambda>T. T) us j)) (eproj lk a)"
        by (auto simp: extenders_def set_map_filter step_of_def Let_def split: ejoin_plan.splits if_splits)
      note p = mk_djoin_EJGen[OF j(2)]
      have d': "sorted_wrt (<) d'" "table d' (us ! j)" "finite (us ! j)" "merge_cols c d' = m"
        using j(1) ops(1) m[OF j(1)] by (simp_all add: wf_ops_def)
      have "operand (\<lambda>T. T) us j = us ! j" using j(1) ops(1) by (intro operand_nth) (simp add: wf_ops_def)
      then have bs: "set bs = {b \<in> us ! j. eproj rk b = eproj lk a}"
        using a by (auto simp: j(3) bucket_key_index set_csl_ed A(2) d'(3))
      have wa: "wf_tuple c a" using A(1) a by (auto simp: table_def)
      have em: "wf_tuple m (emerge p a b) \<and> restrict c m (emerge p a b) = a \<and> restrict d' m (emerge p a b) = b"
        if "b \<in> set bs" for b
        using restrict_emerge[OF c d'(1) wa, of b] that d'(2) p by (auto simp: bs d'(4) table_def)
      have "x \<in> emerge p a ` set bs \<longleftrightarrow> wf_tuple m x \<and> restrict c m x = a \<and> restrict d' m x \<in> us ! j" for x
      proof
        assume "x \<in> emerge p a ` set bs"
        then show "wf_tuple m x \<and> restrict c m x = a \<and> restrict d' m x \<in> us ! j"
          using em by (elim imageE) (simp add: bs)
      next
        assume x: "wf_tuple m x \<and> restrict c m x = a \<and> restrict d' m x \<in> us ! j"
        then have "emerge p a (restrict d' m x) = x" "restrict d' m x \<in> set bs"
          using emerge_restrict[OF c d'(1), of x] p unfolding d'(4) by (simp_all add: bs)
        then show "x \<in> emerge p a ` set bs" by (metis imageI)
      qed
      then have "{x \<in> emerge p a ` set bs. in_tables us (step_of c m ops) x} =
          {x. wf_tuple m x \<and> restrict c m x = a \<and> in_ops us ops m x}"
        using in_operands_iff[OF sm ops(1) sub] j(1) by (intro Collect_cong) (auto simp: in_ops_def)
      then show ?thesis by (simp add: extend_tuple_def sh fold_insert_if)
    qed
    have "fold (extend_tuple (in_tables us (step_of c m ops)) e es) as acc =
        {x. wf_tuple m x \<and> restrict c m x \<in> set as \<and> in_ops us ops m x} \<union> acc"
      if "set as \<subseteq> A" for as acc
      using that by (induct as arbitrary: acc) (auto simp: ext)
    from this[of "csl A" "{}"] show ?thesis
      using e ne large by (simp add: join_step_def Let_def o step_of_def operand_nth[OF i] set_csl_ed[OF A(2)])
  qed
qed

lemma join_steps_eq:
  assumes "sorted_wrt (<) c" "table c A" "finite A" "wf_ops us ops"
    and "sorted_wrt (<) K" "set K = set c \<union> (\<Union>(i, d) \<in> set ops. set d)"
  shows "fold (set_step us) (join_steps c ops) A =
    {x. wf_tuple K x \<and> restrict c K x \<in> A \<and> in_ops us ops K x} \<and>
    finite (fold (set_step us) (join_steps c ops) A)"
    (is "?F c ops A = _ \<and> _")
  using assms(1-4,6)
proof (induct c ops arbitrary: A rule: join_steps.induct)
  case (1 c)
  then have "K = c" using assms(5) by (intro strict_sorted_equal) auto
  then show ?case using 1 eframeD(1)[OF eframe_same[OF 1(1)]]
    by (auto simp: in_ops_def restrict_idle dest: tableD)
next
  case (2 c op ops0)
  let ?ops = "op # ops0"
  obtain m now later where n: "join_next c ?ops = (m, now, later)" by (cases "join_next c ?ops") auto
  note nd = join_nextD[OF n list.distinct(2)]
  have wn: "wf_ops us now" and wl: "wf_ops us later" using 2(5) nd(2) by (auto simp: wf_ops_def)
  have mm: "merge_cols c d = m" if "(i, d) \<in> set now" for i d by (rule nd(4)[OF that])
  obtain i d where id: "(i, d) \<in> set now" using nd(1) by (cases now) auto
  then have sm: "sorted_wrt (<) m"
    using wn sorted_merge_cols[OF 2(2), of d] unfolding mm[OF id] by (simp add: wf_ops_def)
  let ?B = "set_step us (step_of c m now) A"
  have B: "?B = {x. wf_tuple m x \<and> restrict c m x \<in> A \<and> in_ops us now m x}"
    by (rule join_step_eq[OF 2(2-4) wn _ mm]) (use nd(1) in simp)
  have setm: "set m = set c \<union> set d'" if "(j, d') \<in> set now" for j d'
    using set_merge_cols[of c d'] unfolding mm[OF that] .
  have tB: "table m ?B" unfolding B by (auto simp: table_def)
  have fB: "finite ?B"
  proof (rule finite_subset)
    show "?B \<subseteq> (\<lambda>(a, b). emerge (mrg_plan c d) a b) ` (A \<times> us ! i)"
    proof
      fix x assume "x \<in> ?B"
      then have x: "wf_tuple m x" "restrict c m x \<in> A" "restrict d m x \<in> us ! i"
        using id by (auto simp: B in_ops_def)
      have "merge_cols c d = m" "sorted_wrt (<) d" using id mm[OF id] wn by (simp_all add: wf_ops_def)
      then show "x \<in> (\<lambda>(a, b). emerge (mrg_plan c d) a b) ` (A \<times> us ! i)"
        using x emerge_restrict(1)[OF 2(2), of d x] by force
    qed
    show "finite ((\<lambda>(a, b). emerge (mrg_plan c d) a b) ` (A \<times> us ! i))"
      using 2(4) wn id by (auto simp: wf_ops_def)
  qed
  have sK: "set K = set m \<union> (\<Union>(i, d) \<in> set later. set d)"
  proof -
    have "set m = set c \<union> (\<Union>(i, d) \<in> set now. set d)"
    proof
      show "set m \<subseteq> set c \<union> (\<Union>(i, d) \<in> set now. set d)" using setm[OF id] id by auto
    qed (use setm id in blast)
    then show ?thesis unfolding 2(6) by (simp only: nd(2) UN_Un Un_assoc)
  qed
  have sub: "set c \<subseteq> set K" "set m \<subseteq> set K" "\<And>j d'. (j, d') \<in> set now \<Longrightarrow> set d' \<subseteq> set m" "set c \<subseteq> set m"
    using sK setm setm[OF id] by auto
  have F: "?F c ?ops A = ?F m later ?B" by (simp add: n step_of_def)
  note IH = 2(1)[OF n[symmetric] refl sm tB fB wl sK]
  have "?F c ?ops A = {x. wf_tuple K x \<and> restrict m K x \<in> ?B \<and> in_ops us later K x}"
    unfolding F using IH by blast
  also have "\<dots> = {x. wf_tuple K x \<and> restrict c K x \<in> A \<and> in_ops us ?ops K x}"
    unfolding B using sub(3) nd(2)
    by (auto simp: restrict_restrict[OF sub(4)] in_ops_def restrict_restrict)
  finally show ?case using conjunct2[OF IH] by (simp only: F simp_thms)
qed

subsection \<open>The join of the evaluator\<close>

abbreviation rooms :: "utable list \<Rightarrow> (nat \<Rightarrow> nat) list" where
  "rooms \<equiv> map (\<lambda>X n. room n X)"

lemma smallest_less: "Xs \<noteq> [] \<Longrightarrow> 0 < n \<Longrightarrow> smallest n (rooms Xs) < length Xs"
proof (induct "Suc (card (hd Xs)) - n" arbitrary: n rule: less_induct)
  case less
  have fm: "foldr max rs 0 = 0 \<or> foldr max rs 0 \<in> set rs" for rs :: "nat list"
    by (induct rs) (auto simp: max_def)
  let ?rs = "map (room n) Xs"
  let ?m = "foldr max ?rs 0"
  have rs: "map (\<lambda>r. r n) (rooms Xs) = ?rs" by simp
  consider "length Xs \<le> 2" | "\<not> length Xs \<le> 2" "?m = 0" | "\<not> length Xs \<le> 2" "?m \<noteq> 0" by blast
  then show ?case
  proof cases
    case 2
    then have "room n (hd Xs) = 0" by (cases Xs) auto
    then have "smallest (8 * n) (rooms Xs) < length Xs"
      using less by (intro less(1)) (auto simp: room_eq)
    then show ?thesis using 2 less(3)
      by (subst smallest.simps) (simp add: Let_def rs del: map_map)
  next
    case 3
    then have "?m \<in> set ?rs" using fm[of ?rs] by simp
    then have "length (takeWhile (\<lambda>r. r \<noteq> ?m) ?rs) < length ?rs"
      by (intro length_takeWhile_less) auto
    then show ?thesis using 3 by (subst smallest.simps) (simp add: Let_def rs del: map_map)
  qed (use less in \<open>subst smallest.simps, simp\<close>)
qed

lemma set_eands_cols: "set (eands_cols c cs) = set c \<union> (\<Union>d \<in> set cs. set d)"
  by (induct cs arbitrary: c) (auto simp: set_merge_cols)

lemma sorted_eands_cols: "sorted_wrt (<) c \<Longrightarrow> \<forall>d \<in> set cs. sorted_wrt (<) d \<Longrightarrow> sorted_wrt (<) (eands_cols c cs)"
  by (induct cs arbitrary: c) (auto simp: sorted_merge_cols)

abbreviation eval_tables :: "utable list \<Rightarrow> join_group \<Rightarrow> utable" where
  "eval_tables us \<equiv> eval_group (\<lambda>T. T) (\<lambda>T. T) room (\<lambda>T x. x \<in> T) gbin_join (\<lambda>_ _. None) us"

lemma eval_group_eq:
  assumes ops: "wf_ops us ops" "ops \<noteq> []"
    and K: "sorted_wrt (<) K" "set K = (\<Union>(i, d) \<in> set ops. set d)"
  shows "eval_tables us (join_group ops) = {x. wf_tuple K x \<and> in_ops us ops K x}"
    and "finite (eval_tables us (join_group ops))"
proof -
  let ?Us = "map (\<lambda>(i, _). operand (\<lambda>T. T) us i) (join_group ops)"
  let ?k = "smallest 16 (rooms ?Us)"
  obtain i c where ic: "ops ! ?k = (i, c)" by fastforce
  have k: "?k < length ops"
    using smallest_less[of ?Us 16] ops(2)
    by (simp add: join_group_def del: map_map)
  from nth_mem[OF k] have mem: "(i, c) \<in> set ops" unfolding ic .
  then have i: "i < length us" "sorted_wrt (<) c" "table c (us ! i)" "finite (us ! i)"
    using ops(1) by (simp_all add: wf_ops_def)
  have g: "join_group ops ! ?k = (i, join_steps c (removeAll (i, c) ops))"
    using k ic by (simp add: join_group_def del: map_map)
  have e: "eval_tables us (join_group ops) =
      fold (set_step us)
        (join_steps c (removeAll (i, c) ops)) (us ! i)"
    by (simp add: eval_group_def g operand_nth[OF i(1)] del: map_map)
  have wf: "wf_ops us (removeAll (i, c) ops)" using ops(1) by (auto simp: wf_ops_def)
  have sK: "set K = set c \<union> (\<Union>(i, d) \<in> set (removeAll (i, c) ops). set d)"
    unfolding K(2) using mem by auto
  note js = join_steps_eq[OF i(2-4) wf K(1) sK]
  show "finite (eval_tables us (join_group ops))" unfolding e by (rule conjunct2[OF js])
  show "eval_tables us (join_group ops) = {x. wf_tuple K x \<and> in_ops us ops K x}"
    unfolding e conjunct1[OF js] using mem by (auto simp: in_ops_def)
qed

text \<open>The components' results are again tables over ascending columns, so the lemma applies to
  their join as well.\<close>

lemma eval_groups_eq:
  assumes ops: "wf_ops us ops" "ops \<noteq> []"
    and K: "sorted_wrt (<) K" "set K = (\<Union>(i, d) \<in> set ops. set d)"
  defines "col \<equiv> \<lambda>ops. eands_cols [] (map snd ops)" and "cs \<equiv> components ops"
  shows "eval_tables (map (eval_tables us \<circ> join_group) cs) (join_group (zip [0..<length cs] (map col cs))) =
    {x. wf_tuple K x \<and> in_ops us ops K x}" (is "eval_tables ?rs (join_group ?os) = _")
    and "finite (eval_tables (map (eval_tables us \<circ> join_group) cs)
      (join_group (zip [0..<length cs] (map col cs))))"
proof -
  have sc: "(\<Union>g \<in> set cs. set g) = set ops" unfolding cs_def by (rule set_components)
  have w: "wf_ops us g" if "g \<in> set cs" for g
    using ops(1) sc that unfolding wf_ops_def by blast
  have col: "sorted_wrt (<) (col g)" "set (col g) = (\<Union>(i, d) \<in> set g. set d)" if "g \<in> set cs" for g
    using w[OF that] unfolding col_def wf_ops_def
    by (auto simp: set_eands_cols intro!: sorted_eands_cols split: prod.splits)
  have r: "eval_tables us (join_group g) = {x. wf_tuple (col g) x \<and> in_ops us g (col g) x}"
    "finite (eval_tables us (join_group g))" if "g \<in> set cs" for g
    using eval_group_eq[OF w[OF that] _ col[OF that]] components_ne that unfolding cs_def by auto
  have os: "(j, d) \<in> set ?os \<longleftrightarrow> j < length cs \<and> d = col (cs ! j)" for j d
    by (auto simp: in_set_zip intro!: exI[of _ j])
  have wo: "wf_ops ?rs ?os"
    unfolding wf_ops_def os using r col(1) by (auto simp: table_def)
  have ne: "?os \<noteq> []" using ops(2) sc by auto
  have sK: "set K = (\<Union>(j, d) \<in> set ?os. set d)"
  proof -
    have "(\<Union>(j, d) \<in> set ?os. set d) = (\<Union>g \<in> set cs. set (col g))"
      by (force simp: os in_set_conv_nth)
    also have "\<dots> = (\<Union>g \<in> set cs. \<Union>(i, d) \<in> set g. set d)" using col(2) by simp
    also have "\<dots> = set K" unfolding K(2) sc[symmetric] by simp
    finally show ?thesis ..
  qed
  note e = eval_group_eq[OF wo ne K(1) sK]
  show "finite (eval_tables ?rs (join_group ?os))" by (rule e(2))
  have "in_ops ?rs ?os K x \<longleftrightarrow> in_ops us ops K x" if x: "wf_tuple K x" for x
  proof -
    have sub: "set (col g) \<subseteq> set K" if "g \<in> set cs" for g
      unfolding K(2) col(2)[OF that] sc[symmetric] using that by blast
    have 1: "restrict (col g) K x \<in> eval_tables us (join_group g) \<longleftrightarrow> in_ops us g K x"
      if g: "g \<in> set cs" for g
    proof -
      have "restrict d (col g) (restrict (col g) K x) = restrict d K x" if "(i, d) \<in> set g" for i d
        using that col(2)[OF g] sub[OF g] by (intro restrict_restrict) auto
      then show ?thesis by (simp add: r(1)[OF g] in_ops_def)
    qed
    have "in_ops ?rs ?os K x \<longleftrightarrow> (\<forall>g \<in> set cs. in_ops us g K x)"
      unfolding in_ops_def[of ?rs] os by (auto simp: 1 all_set_conv_all_nth)
    then show ?thesis unfolding in_ops_def sc[symmetric] by blast
  qed
  then show "eval_tables ?rs (join_group ?os) = {x. wf_tuple K x \<and> in_ops us ops K x}"
    unfolding e(1) by blast
qed

theorem gmulti_join_iff:
  assumes ne: "cs \<noteq> []" and pos: "list_all2 (\<lambda>d U. sorted_wrt (<) d \<and> table d U \<and> finite U) cs Us"
    and neg: "list_all2 (\<lambda>d V. sorted_wrt (<) d \<and> set d \<subseteq> set K \<and> table d V \<and> finite V) ds Vs"
    and K: "sorted_wrt (<) K" "set K = (\<Union>d \<in> set cs. set d)"
  shows "x \<in> gmulti_join (join_plan cs) (map (mk_djoin K) ds) (Us @ Vs) \<longleftrightarrow> wf_tuple K x \<and>
    list_all2 (\<lambda>d U. restrict d K x \<in> U) cs Us \<and> list_all2 (\<lambda>d V. restrict d K x \<notin> V) ds Vs"
proof -
  have l: "length cs = length Us" using pos by (rule list_all2_lengthD)
  define ops where "ops = zip [0..<length cs] cs"
  have ops: "(i, d) \<in> set ops \<longleftrightarrow> i < length cs \<and> d = cs ! i" for i d
    by (auto simp: ops_def in_set_zip intro!: exI[of _ i])
  have wo: "wf_ops Us ops" using pos by (simp add: wf_ops_def ops list_all2_conv_all_nth)
  have sc: "set cs = snd ` set ops" by (simp add: ops_def flip: set_map)
  have no: "ops \<noteq> []" using ne by (simp add: ops_def)
  have sK: "set K = (\<Union>(i, d) \<in> set ops. set d)"
    unfolding K(2) sc by (simp add: case_prod_beta)
  note G = eval_groups_eq[OF wo no K(1) sK]
  let ?R = "{x. wf_tuple K x \<and> in_ops Us ops K x}"
  have R: "x \<in> ?R \<longleftrightarrow> wf_tuple K x \<and> list_all2 (\<lambda>d U. restrict d K x \<in> U) cs Us" for x
    using l unfolding in_ops_def by (auto simp: list_all2_conv_all_nth ops)
  have emp: "0 < room (Suc 0) U \<longleftrightarrow> U = {}" if "U \<in> set Us" for U
    using pos that by (auto simp: room_eq list_all2_conv_all_nth in_set_conv_nth)
  show ?thesis
  proof (cases "1 < length (components ops) \<and> {} \<in> set Us")
    case True
    then have "gmulti_join (join_plan cs) (map (mk_djoin K) ds) (Us @ Vs) = {}"
      by (auto simp: gmulti_join_def multi_join_def join_plan_def Let_def l list_ex_iff emp ops_def)
    then show ?thesis using True by (auto simp: list_all2_conv_all_nth in_set_conv_nth)
  next
    case False
    then have "gmulti_join (join_plan cs) (map (mk_djoin K) ds) (Us @ Vs) =
        fold (\<lambda>(p, u) A. gbin_join p A False u) (zip (map (mk_djoin K) ds) Vs) ?R"
      using G by (auto simp: gmulti_join_def multi_join_def join_plan_def Let_def l list_ex_iff emp ops_def comp_def)
    also have "\<dots> = {x \<in> ?R. list_all2 (\<lambda>d V. restrict d K x \<notin> V) ds Vs}"
      using G by (intro gands_neg_eq[OF K(1) _ _ neg]) (auto simp: table_def)
    finally show ?thesis using R by blast
  qed
qed

lemma UN_eframes: "list_all2 eframe kss css \<Longrightarrow> (\<Union>k \<in> set kss. set k) = (\<Union>c \<in> set css. set c)"
  by (induct rule: list_all2_induct) (auto dest: eframeD(3))

theorem gmulti_join_eq:
  assumes ne: "css \<noteq> []" and pos: "list_all2 eframe kss css" and neg: "list_all2 eframe nkss nss"
    and Ts: "list_all2 (\<lambda>k T. table k T \<and> finite T) kss (Ts :: event_data table list)"
    and Vs: "list_all2 (\<lambda>k T. table k T \<and> finite T) nkss (Vs :: event_data table list)"
    and K: "eframe ks K" "set K = (\<Union>d \<in> set css. set d)" and sub: "\<forall>d \<in> set nss. set d \<subseteq> set K"
  shows "gmulti_join (join_plan css) (map (mk_djoin K) nss)
      (map2 (\<lambda>(k, c). etabc k c) (zip kss css) Ts @ map2 (\<lambda>(k, c). etabc k c) (zip nkss nss) Vs) =
    etabc ks K (mmulti_join ks kss nkss (Ts @ Vs))"
proof (rule set_eqI)
  fix x :: "event_data tuple"
  let ?z = "restrict ks K x"
  note l = list_all2_lengthD[OF pos] list_all2_lengthD[OF neg] list_all2_lengthD[OF Ts] list_all2_lengthD[OF Vs]
  have ek: "set k = set c" if "eframe k c" for k c using eframeD(3)[OF that] by simp
  have sk: "(\<Union>k \<in> set kss. set k) = set K"
    unfolding K(2) by (rule UN_eframes[OF pos])
  have mem: "restrict c K x \<in> etabc k c T \<longleftrightarrow> restrict k ks ?z \<in> T"
    if "eframe k c" "table k T" "set c \<subseteq> set K" for k c T
    using that ek[OF that(1)] eframeD(3)[OF K(1)] by (simp add: etabc_iff restrict_restrict)
  have subp: "i < length css \<Longrightarrow> set (css ! i) \<subseteq> set K" for i unfolding K(2) by (auto intro!: bexI[OF _ nth_mem])
  have subn: "i < length nss \<Longrightarrow> set (nss ! i) \<subseteq> set K" for i using sub by auto
  have mj: "z \<in> mmulti_join ks kss nkss (Ts @ Vs) \<longleftrightarrow> wf_tuple ks z \<and>
      list_all2 (\<lambda>k T. restrict k ks z \<in> T) kss Ts \<and> list_all2 (\<lambda>k T. restrict k ks z \<notin> T) nkss Vs" for z
  proof -
    have 1: "list_all2 (\<lambda>k T. distinct k \<and> table k T) (kss @ nkss) (Ts @ Vs)"
      using pos neg Ts Vs l by (intro list_all2_appendI) (auto simp: list_all2_conv_all_nth dest: eframeD(1))
    have 2: "(\<Union>k \<in> set nkss. set k) \<subseteq> (\<Union>k \<in> set kss. set k)"
      unfolding sk UN_eframes[OF neg] using sub by blast
    have "kss \<noteq> []" using ne l by auto
    from mmulti_join_correct[OF this 1 2 eframeD(1)[OF K(1)], of z] show ?thesis
      using l sk eframeD(3)[OF K(1)] by (simp del: mmulti_join.simps)
  qed
  have "x \<in> etabc ks K (mmulti_join ks kss nkss (Ts @ Vs)) \<longleftrightarrow> wf_tuple K x \<and>
      ?z \<in> mmulti_join ks kss nkss (Ts @ Vs)"
    by (rule etabc_iff[OF K(1)]) (simp add: table_def mj del: mmulti_join.simps)
  also have "\<dots> \<longleftrightarrow> x \<in> gmulti_join (join_plan css) (map (mk_djoin K) nss)
      (map2 (\<lambda>(k, c). etabc k c) (zip kss css) Ts @ map2 (\<lambda>(k, c). etabc k c) (zip nkss nss) Vs)"
    unfolding mj
  proof (subst gmulti_join_iff[OF ne _ _ eframeD(2)[OF K(1)] K(2)])
    show "list_all2 (\<lambda>d U. sorted_wrt (<) d \<and> table d U \<and> finite U) css (map2 (\<lambda>(k, c). etabc k c) (zip kss css) Ts)"
      using pos Ts l by (auto simp: list_all2_conv_all_nth table_etabc finite_etabc dest: eframeD(2))
    show "list_all2 (\<lambda>d V. sorted_wrt (<) d \<and> set d \<subseteq> set K \<and> table d V \<and> finite V) nss
        (map2 (\<lambda>(k, c). etabc k c) (zip nkss nss) Vs)"
      using neg Vs l subn by (auto simp: list_all2_conv_all_nth table_etabc finite_etabc dest: eframeD(2))
  qed (use pos neg Ts Vs l subp subn in \<open>auto simp: list_all2_conv_all_nth mem\<close>)
  finally show "x \<in> gmulti_join (join_plan css) (map (mk_djoin K) nss)
      (map2 (\<lambda>(k, c). etabc k c) (zip kss css) Ts @ map2 (\<lambda>(k, c). etabc k c) (zip nkss nss) Vs) \<longleftrightarrow>
    x \<in> etabc ks K (mmulti_join ks kss nkss (Ts @ Vs))" by simp
qed

subsection \<open>The join on other representations of tables\<close>

text \<open>An index's list of tuples has the tuples of the one that a join step builds, but maybe in
  another order.  A step then picks the same operand to extend a tuple, as this depends on the
  lengths only, and collects the same set.\<close>

definition same_tuples :: "event_data tuple list \<Rightarrow> event_data tuple list \<Rightarrow> bool" where
  "same_tuples xs ys \<longleftrightarrow> set xs = set ys \<and> length xs = length ys"

lemma shorter_iff: "shorter xs ys \<longleftrightarrow> length xs \<le> length ys"
  by (induct xs ys rule: shorter.induct) auto

lemma shortest_same:
  assumes "list_all2 (rel_prod same_tuples (=)) ys ys'" "rel_prod same_tuples (=) x x'"
  shows "rel_prod same_tuples (=) (shortest ys x) (shortest ys' x')"
  using assms
  by (induct ys ys' arbitrary: x x' rule: list_all2_induct)
    (auto simp: shorter_iff same_tuples_def rel_prod_conv split: prod.splits)

definition same_extender where
  "same_extender A = (\<lambda>(p :: mrg list, lk, h) (p', lk', h'). p = p' \<and> lk = lk' \<and>
     (\<forall>a \<in> set (csl A). same_tuples (h (eproj lk a)) (h' (eproj lk a))))"

lemma extend_tuple_same:
  assumes "list_all2 (same_extender A) (e # es) (e' # es')" "a \<in> set (csl A)"
  shows "extend_tuple t e es a = extend_tuple t e' es' a"
proof (rule ext, goal_cases)
  case (1 acc)
  let ?c = "\<lambda>(p, lk, h). (h (eproj lk a), p :: mrg list)"
  obtain bs p where sh: "shortest (map ?c es) (?c e) = (bs, p)" by fastforce
  obtain bs' p' where sh': "shortest (map ?c es') (?c e') = (bs', p')" by fastforce
  have "rel_prod same_tuples (=) (bs, p) (bs', p')"
    unfolding sh[symmetric] sh'[symmetric] using assms by (intro shortest_same)
      (auto simp: same_extender_def list_all2_map1 list_all2_map2 elim!: list_all2_mono)
  then show ?case
    by (simp add: extend_tuple_def sh sh' fold_insert_if same_tuples_def)
qed

locale join_tables =
  fixes st :: "'t \<Rightarrow> utable" and em :: "utable \<Rightarrow> 't" and rm :: "nat \<Rightarrow> 't \<Rightarrow> nat"
    and mb :: "'t \<Rightarrow> event_data tuple \<Rightarrow> bool" and jn :: "ejoin_plan \<Rightarrow> 't \<Rightarrow> bool \<Rightarrow> 't \<Rightarrow> 't"
    and ix :: "'t \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> event_data tuple list) option"
  assumes st_em: "st (em X) = X" and rm: "rm n u = room n (st u)" and mb: "mb u x \<longleftrightarrow> x \<in> st u"
    and jn: "st (jn p A pos B) = gbin_join p (st A) pos (st B)"
    and ix: "ix u msk = Some h \<Longrightarrow> finite (st u) \<and> h k = csl {b \<in> st u. eproj msk b = k}"
begin

lemma operand_st: "operand (\<lambda>T. T) (map st us) i = st (operand em us i)"
  by (simp add: operand_def drop_map st_em split: list.split)

lemma ix_key_index:
  assumes "ix u rk = Some h" "a \<in> set (csl A)"
  shows "same_tuples (h (eproj lk a)) (bucket (key_index lk rk A (st u)) (eproj lk a))"
proof -
  let ?S = "{b \<in> st u. eproj rk b = eproj lk a}"
  let ?l = "bucket (key_index lk rk A (st u)) (eproj lk a)"
  have fin: "finite (st u)" and h: "h (eproj lk a) = csl ?S" using ix[OF assms(1)] by simp_all
  have 1: "set (csl ?S) = ?S" using fin by (simp add: set_csl_ed)
  have 2: "set ?l = ?S" "distinct ?l"
    using fin by (auto simp: bucket_key_index[OF assms(2)] set_csl_ed distinct_csl_edl)
  show ?thesis
    using distinct_card[OF 2(2)] distinct_card[OF distinct_csl_edl[of ?S]]
    by (simp only: same_tuples_def h 1 2)
qed

lemma extenders_same: "list_all2 (same_extender A) (extenders st em rm ix us ops A)
    (set_extenders (map st us) ops A)"
proof (induct ops)
  case (Cons e ops)
  obtain i p msk where "e = (i, p, msk)" by (cases e)
  then show ?case
    using Cons ix_key_index[of "operand em us i"]
    by (cases p) (auto simp: extenders_def same_extender_def Let_def operand_st rm same_tuples_def
        split: option.split)
qed (simp add: extenders_def)

lemma in_operands_st: "in_operands em mb us ops = in_tables (map st us) ops"
  by (rule ext) (simp add: in_operands_def list_all_iff case_prod_beta mb operand_st)

lemma st_join_step: "st (join_step st em rm mb jn ix us ops A) = set_step (map st us) ops (st A)"
proof (cases ops)
  case (Cons e ops')
  obtain i p msk where e: "e = (i, p, msk)" by (cases e)
  let ?E = "extenders st em rm ix us ops (st A)"
  let ?E' = "set_extenders (map st us) ops (st A)"
  have same: "fold (extend_tuple t x xs) (csl (st A)) {} = fold (extend_tuple t x' xs') (csl (st A)) {}"
    if "?E = x # xs" "?E' = x' # xs'" for t x xs x' xs'
    using extenders_same[of "st A" us ops] that by (intro fold_cong extend_tuple_same) auto
  have "?E = [] \<longleftrightarrow> ?E' = []"
    using extenders_same[of "st A" us ops] by (auto dest: list_all2_lengthD)
  then show ?thesis
    using same by (cases ?E; cases ?E')
      (simp_all add: join_step_def Let_def Cons e jn st_em rm operand_st in_operands_st)
qed (simp add: join_step_def)

lemma st_eval_group: "st (eval_group st em rm mb jn ix us g) = eval_tables (map st us) g"
proof -
  have "st (fold (join_step st em rm mb jn ix us) sts A) =
      fold (set_step (map st us)) sts (st A)" for sts A
    by (induct sts arbitrary: A) (simp_all add: st_join_step)
  then show ?thesis by (simp add: eval_group_def Let_def rm operand_st comp_def case_prod_beta')
qed

theorem st_multi_join:
  "st (multi_join st em rm mb jn ix ps ns us) = gmulti_join ps ns (map st us)"
proof -
  have neg: "st (fold (\<lambda>(p, u) A. jn p A False u) (zip ps us) A) =
      fold (\<lambda>(p, u) A. gbin_join p A False u) (zip ps (map st us)) (st A)" for ps us A
    by (induct ps us arbitrary: A rule: list_induct2') (simp_all add: jn)
  have ex: "list_ex P (map st us) = list_ex (\<lambda>u. P (st u)) us" for P us
    by (induct us) simp_all
  show ?thesis
    by (auto simp: gmulti_join_def multi_join_def Let_def neg st_eval_group st_em rm take_map
        drop_map comp_def ex split: prod.split)
qed

end

(*<*)
end
(*>*)
