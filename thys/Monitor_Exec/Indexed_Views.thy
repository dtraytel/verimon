(*<*)
theory Indexed_Views
  imports Indexed_Tables Multiway_Join
begin
(*>*)

section \<open>Views of indexed tables\<close>

text \<open>A union or an anti-join of large tables that a join only looks into need not be built, and
  neither does an aggregation over it.  A view describes it by the tables that it is computed from,
  and a look-up in the view asks their clusterings.  A view is a table, a union, a selection of the
  tuples that pass a test, or an aggregation.  A test is a comparison, the absence of the tuple or
  of its projection from another view, or its presence among the keys of another view.\<close>

subsection \<open>Views\<close>

text \<open>A table that was built from a view carries the view's weight, whether its tables lack
  clusterings, and whether it has an aggregation (@{text vweight}, @{text vbare} and @{text vaggs}
  below).\<close>

datatype view = VTab "(nat \<times> bool \<times> bool) option" itable | VOr view view | VSel view test
  | VAgg eaggp view
  and test = TCmp "Formula.trm \<times> bool \<times> mconstraint \<times> Formula.trm" | TNotIn "bool list option" view
  | TKey tkey view

fun vkey :: "bool list option \<Rightarrow> event_data tuple \<Rightarrow> event_data tuple" where
  "vkey None x = x"
| "vkey (Some msk) x = eproj msk x"

primrec vset :: "view \<Rightarrow> utable" and passes :: "test \<Rightarrow> event_data tuple \<Rightarrow> bool" where
  "vset (VTab w A) = iset A"
| "vset (VOr V W) = vset V \<union> vset W"
| "vset (VSel V t) = Set.filter (passes t) (vset V)"
| "vset (VAgg p V) = uagg p (vset V)"
| "passes (TCmp c) x = ueval_constraint c x"
| "passes (TNotIn k V) x = (vkey k x \<notin> vset V)"
| "passes (TKey f V) x = (x \<in> kimg f (vset V))"

abbreviation vtab :: "utable \<Rightarrow> view" where
  "vtab X \<equiv> VTab None (itab X)"

subsection \<open>Sizes\<close>

text \<open>The sizes of the tables bound that of the view (@{text leaves_room}), which suffices to
  choose between equal computations.  The multi-way join needs the number of the view's tuples
  (@{text vroom}): it is counted up to the bound, and a tuple of a union's second operand counts
  only if the first one lacks it.  The count is right for finite tables; the test for them is
  free on trees.  Without tuples in its tables, a view has none (@{text vnone}); the converse fails,
  as a selection may keep nothing, but the test only saves time.\<close>

fun leaves_room :: "nat \<Rightarrow> view \<Rightarrow> nat" where
  "leaves_room n (VTab w A) = room n (iset A)"
| "leaves_room n (VOr V W) = leaves_room (leaves_room n V) W"
| "leaves_room n (VSel V t) = leaves_room n V"
| "leaves_room n (VAgg p V) = leaves_room n V"

definition vfew :: "nat \<Rightarrow> view \<Rightarrow> view \<Rightarrow> bool" where
  "vfew k V W = few k (\<lambda>n. leaves_room n V) (\<lambda>n. leaves_room n W)"

definition vsmall :: "view \<Rightarrow> bool" where
  "vsmall V \<longleftrightarrow> 0 < leaves_room 64 V"

fun vfin :: "view \<Rightarrow> bool" where
  "vfin (VTab w A) = finite (iset A)"
| "vfin (VOr V W) = (vfin V \<and> vfin W)"
| "vfin (VSel V t) = vfin V"
| "vfin (VAgg p V) = vfin V"

lemma vfin_finite: "vfin V \<Longrightarrow> finite (vset V)"
  by (induct V rule: vfin.induct) (auto simp: finite_uagg)

fun vnone :: "view \<Rightarrow> bool" where
  "vnone (VTab w A) = Set.is_empty (iset A)"
| "vnone (VOr V W) = (vnone V \<and> vnone W)"
| "vnone (VSel V t) = vnone V"
| "vnone (VAgg p V) = (\<not> fst p \<and> vnone V)"

lemma vnone_empty: "vnone V \<Longrightarrow> vset V = {}"
  by (induct V rule: vnone.induct) (auto simp: uagg_empty)

text \<open>Views share their parts, but look-ups walk them as trees, whose size can double with every
  let.  The weight of a view is the number of the tree's leaves and aggregations, counted up to a
  bound; heavier views are built.  The bound 256 is a measured compromise: with 64, four nested
  unions of four selections each are built although a join only looks into them.\<close>

definition max_weight :: nat where
  "max_weight = 256"

fun weight_room :: "nat \<Rightarrow> view \<Rightarrow> nat" and test_room :: "nat \<Rightarrow> test \<Rightarrow> nat" where
  "weight_room n (VTab w A) = n - (case w of None \<Rightarrow> 1 | Some (m, _, _) \<Rightarrow> m)"
| "weight_room n (VOr V W) = (let m = weight_room n V in if m = 0 then 0 else weight_room m W)"
| "weight_room n (VSel V t) = (let m = weight_room n V in if m = 0 then 0 else test_room m t)"
| "weight_room n (VAgg p V) = weight_room n V - 1"
| "test_room n (TCmp c) = n"
| "test_room n (TNotIn k V) = weight_room n V"
| "test_room n (TKey f V) = weight_room n V"

definition vweight :: "view \<Rightarrow> nat" where
  "vweight V = Suc max_weight - weight_room (Suc max_weight) V"

text \<open>Whether look-ups by a key find no clusterings, so that the view is computed for them.  A small
  side of a union is no obstacle, as it is clustered at once (@{text clu_or} below).\<close>

fun vbare :: "view \<Rightarrow> bool" where
  "vbare (VTab w A) = (case w of None \<Rightarrow> ibare A | Some (_, b, _) \<Rightarrow> b)"
| "vbare (VOr V W) \<longleftrightarrow> vbare V \<and> \<not> vsmall V \<or> vbare W \<and> \<not> vsmall W"
| "vbare (VSel V t) = vbare V"
| "vbare (VAgg p V) = vbare V"

text \<open>Whether a look-up in the view computes an aggregation, or would do so if the view had not been
  built.\<close>

fun vaggs :: "view \<Rightarrow> bool" where
  "vaggs (VTab w A) = (case w of None \<Rightarrow> False | Some (_, _, a) \<Rightarrow> a)"
| "vaggs (VOr V W) \<longleftrightarrow> vaggs V \<or> vaggs W"
| "vaggs (VSel V t) = vaggs V"
| "vaggs (VAgg p V) = True"

definition origin :: "view \<Rightarrow> (nat \<times> bool \<times> bool) option" where
  "origin V = Some (vweight V, vbare V, vaggs V)"

subsection \<open>Look-ups in aggregations\<close>

text \<open>The result tuples with given values in some columns come from the groups with the values of
  those of the columns that are group columns.  The mask @{text gmask} selects these columns in the
  aggregated table, and @{text gkeep} drops the aggregation's value from the look-up key.\<close>

definition gmask :: "eaggp \<Rightarrow> bool list \<Rightarrow> bool list" where
  "gmask p msk = (case p of (g0, \<omega>, f, k, pos) \<Rightarrow> replicate k False @ take pos msk @ drop (Suc pos) msk)"

definition gkeep :: "eaggp \<Rightarrow> bool list \<Rightarrow> event_data tuple \<Rightarrow> event_data tuple" where
  "gkeep p msk key = (case p of (g0, \<omega>, f, k, pos) \<Rightarrow> if pos < length msk \<and> msk ! pos
     then (let c = length (filter id (take pos msk)) in take c key @ drop (Suc c) key) else key)"

definition gclu :: "eaggp \<Rightarrow> bool list \<Rightarrow> bool" where
  "gclu p msk \<longleftrightarrow> \<not> fst p \<and> True \<in> set (gmask p msk)"

lemma eproj_Cons: "eproj (b # bs) (x # xs) = (if b then x # eproj bs xs else eproj bs xs)"
  by (cases b) simp_all

lemma eproj_append: "length bs = length xs \<Longrightarrow> eproj (bs @ cs) (xs @ ys) = eproj bs xs @ eproj cs ys"
  by (induct bs xs rule: list_induct2) (auto split: bool.split simp: eproj_Cons)

lemma eproj_take: "eproj bs xs = eproj bs (take (length bs) xs)"
  by (induct bs xs rule: eproj.induct) auto

lemma length_eproj: "length bs = length xs \<Longrightarrow> length (eproj bs xs) = length (filter id bs)"
  by (induct bs xs rule: list_induct2) (auto simp: eproj_Cons)

lemma gkeep_mkr:
  assumes "pos \<le> length g"
  shows "eproj (take pos msk @ drop (Suc pos) msk) g = gkeep (g0, \<omega>, f, k, pos) msk (eproj msk (mkr pos g v))"
proof (cases "pos < length msk")
  case True
  have m: "msk = take pos msk @ msk ! pos # drop (Suc pos) msk" using True by (simp add: id_take_nth_drop[symmetric])
  have l: "length (take pos msk) = length (take pos g)" using True assms by simp
  have "eproj msk (mkr pos g v) = eproj (take pos msk) (take pos g) @ eproj (msk ! pos # drop (Suc pos) msk) (v # drop pos g)"
    unfolding mkr_def by (subst m, rule eproj_append[OF l])
  moreover have "eproj (take pos msk @ drop (Suc pos) msk) g = eproj (take pos msk) (take pos g) @ eproj (drop (Suc pos) msk) (drop pos g)"
    using eproj_append[OF l, of "drop (Suc pos) msk" "drop pos g"] by simp
  ultimately show ?thesis using True length_eproj[OF l] by (cases "msk ! pos") (simp_all add: gkeep_def)
next
  case False
  have "eproj msk (mkr pos g v) = eproj msk g"
    using False assms by (subst (1 2) eproj_take) (simp add: mkr_def)
  then show ?thesis using False by (simp add: gkeep_def)
qed

lemma eproj_gmask: "gkey k pos x = Some g \<Longrightarrow> eproj (gmask (g0, \<omega>, f, k, pos) msk) x = eproj (take pos msk @ drop (Suc pos) msk) g"
proof -
  assume "gkey k pos x = Some g"
  then have g: "g = drop k x" "k \<le> length x" by (auto simp: gkey_def split: if_splits)
  have F: "eproj (replicate (length ys) False) ys = []" for ys :: "event_data tuple" by (induct ys) simp_all
  have "eproj (replicate k False @ bs) (take k x @ drop k x) = eproj bs (drop k x)" for bs
    using eproj_append[of "replicate k False" "take k x" bs "drop k x"] F[of "take k x"] g(2) by (simp add: min_absorb2)
  then show ?thesis by (simp add: gmask_def g(1))
qed

theorem uagg_lookup:
  assumes "\<not> fst p"
  shows "{y \<in> uagg p T. eproj msk y = key} =
    Set.filter (\<lambda>y. eproj msk y = key) (uagg p {x \<in> T. eproj (gmask p msk) x = gkeep p msk key})"
proof -
  obtain g0 \<omega> f k pos where p: "p = (g0, \<omega>, f, k, pos)" by (cases p)
  let ?H = "{x \<in> T. eproj (gmask p msk) x = gkeep p msk key}"
  have H: "grp k pos ?H g = (if eproj (take pos msk @ drop (Suc pos) msk) g = gkeep p msk key then grp k pos T g else {})" for g
    using eproj_gmask[of k pos _ g g0 \<omega> f msk] by (auto simp: p)
  have g: "eproj (take pos msk @ drop (Suc pos) msk) g = gkeep p msk key"
    if "grp k pos T g \<noteq> {}" "eproj msk (mkr pos g v) = key" for g v
  proof -
    have "pos \<le> length g" using that(1) by (auto simp: gkey_def split: if_splits)
    from gkeep_mkr[OF this, of msk g0 \<omega> f k v] that(2) show ?thesis by (simp add: p)
  qed
  have "uagg p X = {mkr pos g (eval_agg_op \<omega> (uagg_values f (grp k pos X g))) | g. grp k pos X g \<noteq> {}}" for X
    using assms unfolding p uagg_eq by simp
  note n = this
  show ?thesis
  proof (intro set_eqI iffI)
    fix y
    assume "y \<in> {y \<in> uagg p T. eproj msk y = key}"
    then obtain h where h: "grp k pos T h \<noteq> {}" "y = mkr pos h (eval_agg_op \<omega> (uagg_values f (grp k pos T h)))" "eproj msk y = key"
      unfolding n by blast
    then have e: "grp k pos ?H h = grp k pos T h" unfolding H using g[of h] by simp
    have "y \<in> uagg p ?H" unfolding n[of ?H]
      by (intro CollectI exI[of _ h]) (simp only: e h(1) h(2)[symmetric] simp_thms)
    then show "y \<in> Set.filter (\<lambda>y. eproj msk y = key) (uagg p ?H)" using h(3) by simp
  next
    fix y
    assume "y \<in> Set.filter (\<lambda>y. eproj msk y = key) (uagg p ?H)"
    then have "y \<in> uagg p ?H" and y: "eproj msk y = key" by auto
    then obtain h where h: "grp k pos ?H h \<noteq> {}" "y = mkr pos h (eval_agg_op \<omega> (uagg_values f (grp k pos ?H h)))"
      unfolding n[of ?H] by (elim CollectE exE conjE) (rule that)
    then have e: "grp k pos T h = grp k pos ?H h" unfolding H by (simp split: if_splits)
    have "y \<in> uagg p T" unfolding n[of T]
      by (intro CollectI exI[of _ h]) (simp only: e h(1) h(2)[symmetric] simp_thms)
    then show "y \<in> {y \<in> uagg p T. eproj msk y = key}" using y by simp
  qed
qed

subsection \<open>Look-up and membership\<close>

text \<open>The clustering of a view by a key, where the clusterings of its tables give one.  If only one
  side of a union has it and the other side is small, the small side is clustered at once.\<close>

definition clu_or :: "tkey \<Rightarrow> view \<Rightarrow> view \<Rightarrow> (event_data tuple \<Rightarrow> utable) option \<Rightarrow>
    (event_data tuple \<Rightarrow> utable) option \<Rightarrow> (event_data tuple \<Rightarrow> utable) option" where
  "clu_or f V W g h = (let un = (\<lambda>g h y. g y \<union> h y);
       now = (\<lambda>V. ibucket (icluster (kapp f) (vset V))) in case (g, h) of
     (Some g, Some h) \<Rightarrow> Some (un g h)
   | (Some g, None) \<Rightarrow> if vsmall W then Some (un g (now W)) else None
   | (None, Some h) \<Rightarrow> if vsmall V then Some (un (now V) h) else None
   | (None, None) \<Rightarrow> None)"

definition has_key :: "tkey \<Rightarrow> view \<Rightarrow> (event_data tuple \<Rightarrow> utable) option \<Rightarrow>
    event_data tuple \<Rightarrow> bool" where
  "has_key f V h = (case h of Some h \<Rightarrow> (\<lambda>y. \<not> Set.is_empty (h y))
     | None \<Rightarrow> let K = kimg f (vset V) in (\<lambda>y. y \<in> K))"

fun vclu :: "view \<Rightarrow> tkey \<Rightarrow> (event_data tuple \<Rightarrow> utable) option"
  and vmem :: "view \<Rightarrow> event_data tuple \<Rightarrow> bool"
  and vtest :: "test \<Rightarrow> event_data tuple \<Rightarrow> bool" where
  "vclu (VTab w A) f = (case iclu A f of None \<Rightarrow> None | Some m \<Rightarrow> Some (ibucket m))"
| "vclu (VOr V W) f = clu_or f V W (vclu V f) (vclu W f)"
| "vclu (VSel V t) f = (case vclu V f of None \<Rightarrow> None
     | Some h \<Rightarrow> let p = vtest t in Some (\<lambda>y. Set.filter p (h y)))"
| "vclu (VAgg p V) f = (case f of
     KProj msk \<Rightarrow> if gclu p msk then (case vclu V (KProj (gmask p msk)) of None \<Rightarrow> None
       | Some h \<Rightarrow> Some (\<lambda>key. Set.filter (\<lambda>y. eproj msk y = key) (uagg p (h (gkeep p msk key))))) else None
   | _ \<Rightarrow> None)"
| "vmem (VTab w A) = (let T = iset A in (\<lambda>x. x \<in> T))"
| "vmem (VOr V W) = (let p = vmem V; q = vmem W in (\<lambda>x. p x \<or> q x))"
| "vmem (VSel V t) = (let p = vmem V; q = vtest t in (\<lambda>x. p x \<and> q x))"
| "vmem (VAgg p V) = (let T = uagg p (vset V) in (\<lambda>x. x \<in> T))"
| "vtest (TCmp c) = ueval_constraint c"
| "vtest (TNotIn k V) = (let p = vmem V in (\<lambda>x. \<not> p (vkey k x)))"
| "vtest (TKey f V) = has_key f V (vclu V f)"

lemma vclu_agg: "is_agg f \<Longrightarrow> vclu V f = None"
proof (induct V)
  case (VTab w A)
  have "iclu A f = None" using VTab by (cases "iclu A f") (auto dest: iclu_not_agg)
  then show ?case by simp
qed (auto simp: clu_or_def split: tkey.split)

lemma vclu_vmem_vtest:
  "vclu V f = Some h \<Longrightarrow> h = (\<lambda>y. {x \<in> vset V. kapp f x = Some y})"
  "vmem V = (\<lambda>x. x \<in> vset V)"
  "vtest t = passes t"
proof (induct V f and V and t arbitrary: h and and rule: vclu_vmem_vtest.induct)
  case (2 V W f)
  then show ?case
    by (auto simp: clu_or_def Let_def ibucket_icluster intro!: ext split: option.splits if_splits)
next
  case (4 p V f)
  from 4(2) obtain msk g where f: "f = KProj msk" and G: "gclu p msk" and g: "\<not> fst p" "vclu V (KProj (gmask p msk)) = Some g"
      "h = (\<lambda>key. Set.filter (\<lambda>y. eproj msk y = key) (uagg p (g (gkeep p msk key))))"
    by (cases f) (auto simp: gclu_def split: if_splits option.splits)
  have "h = (\<lambda>key. Set.filter (\<lambda>y. eproj msk y = key) (uagg p {x \<in> vset V. eproj (gmask p msk) x = gkeep p msk key}))"
    using 4(1)[OF f G g(2)] g(3) by simp
  then show ?case unfolding uagg_lookup[OF g(1), symmetric] by (simp add: f)
next
  case (11 f V)
  show ?case
  proof (cases "vclu V f")
    case (Some h)
    then have "\<not> is_agg f" using vclu_agg[of f V] by auto
    then show ?thesis using 11[OF Some] Some by (auto simp: has_key_def fun_eq_iff kimg_iff)
  qed (simp add: has_key_def fun_eq_iff)
qed (auto simp: ibucket_icluster intro!: ext dest!: iclu_cluster split: option.splits)

lemmas vmem_iff = vclu_vmem_vtest(2) and vtest_passes = vclu_vmem_vtest(3)

lemma vclu_Some: "vclu V f = Some h \<Longrightarrow> h y = {x \<in> vset V. kapp f x = Some y}"
  by (drule vclu_vmem_vtest(1)) simp

text \<open>The table of a view.  A difference of tables takes the time of the smaller one.\<close>

lemma vset_code[code]:
  "vset (VTab w A) = iset A"
  "vset (VOr V W) = vset V \<union> vset W"
  "vset (VSel V t) = (case t of TNotIn None (VTab w B) \<Rightarrow> vset V - iset B
     | _ \<Rightarrow> Set.filter (vtest t) (vset V))"
  "vset (VAgg p V) = uagg p (vset V)"
  by (auto simp: vtest_passes split: test.split option.split view.split)

fun vroom_where :: "(event_data tuple \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> view \<Rightarrow> nat" where
  "vroom_where p n (VTab w A) = room_where p n (iset A)"
| "vroom_where p n (VOr V W) = (let m = vroom_where p n V in
     if m = 0 then 0 else let q = vmem V in vroom_where (\<lambda>x. \<not> q x \<and> p x) m W)"
| "vroom_where p n (VSel V t) = (let q = vtest t in vroom_where (\<lambda>x. q x \<and> p x) n V)"
| "vroom_where p n (VAgg q V) = room_where p n (uagg q (vset V))"

text \<open>For the number of an aggregation's tuples, it suffices to count the groups in the tables below it.\<close>

fun vkeys :: "(event_data tuple \<Rightarrow> event_data tuple option) \<Rightarrow> view \<Rightarrow>
    (nat \<times> utable) option \<Rightarrow> (nat \<times> utable) option" where
  "vkeys f (VOr V W) s = vkeys f W (vkeys f V s)"
| "vkeys f (VSel V t) s = (let q = vtest t in vkeys (\<lambda>x. if q x then f x else None) V s)"
| "vkeys f V s = add_keys f (vset V) s"

definition vroom :: "nat \<Rightarrow> view \<Rightarrow> nat" where
  "vroom n V = (if vfin V then (case V of VTab w A \<Rightarrow> room n (iset A)
     | VAgg (False, \<omega>, f, k, pos) W \<Rightarrow> (case vkeys (gkey k pos) W (keys_left n {}) of None \<Rightarrow> 0 | Some (m, _) \<Rightarrow> m)
     | _ \<Rightarrow> vroom_where (\<lambda>_. True) n V) else room n (vset V))"

text \<open>A table's clustering by group columns, if it has one.\<close>

definition igroups :: "eaggp \<Rightarrow> itable \<Rightarrow> eindex option" where
  "igroups p A = (case p of (g0, \<omega>, f, k, pos) \<Rightarrow> case filter (\<lambda>r. case r of
       IReq (KProj msk) _ \<Rightarrow> True \<in> set msk \<and> True \<notin> set (take k msk) | _ \<Rightarrow> False) (ireqs A) of
     [] \<Rightarrow> None | IReq f _ # _ \<Rightarrow> iclu A f)"

text \<open>A bound of the number of a view's tuples like @{const leaves_room}, but in the tables below an
  aggregation (the first argument) it counts the keys of the clustering by group columns.  This takes
  less time than @{const vroom}, which may read all tuples of large groups to find few keys.\<close>

fun groups_room :: "eaggp option \<Rightarrow> nat \<Rightarrow> view \<Rightarrow> nat" where
  "groups_room q n (VTab w A) = (case Option.bind q (\<lambda>p. igroups p A) of
     None \<Rightarrow> room n (iset A) | Some m \<Rightarrow> key_room n m)"
| "groups_room q n (VOr V W) = groups_room q (groups_room q n V) W"
| "groups_room q n (VSel V t) = groups_room q n V"
| "groups_room q n (VAgg p V) = groups_room (Some p) n V"

subsection \<open>Building a view\<close>

definition hits :: "(event_data tuple \<Rightarrow> utable) \<Rightarrow> utable \<Rightarrow> utable" where
  "hits h K = fold (\<lambda>k acc. acc \<union> h k) (csl K) {}"

text \<open>The table that is built keeps its clusterings under the conditions of @{const iunion} and
  @{const iminus}.  An anti-join finds the few tuples that it removes by the clustering.  Two tables
  are subtracted without counting them here, as @{const iminus} counts.\<close>

fun removed :: "itable \<Rightarrow> test \<Rightarrow> utable option" where
  "removed A (TNotIn None (VTab w B)) = Some (iset B)"
| "removed A (TNotIn k V) = (if ibare A \<or> \<not> vfin V \<or> \<not> vfew 4 V (VTab None A) then None
     else case k of None \<Rightarrow> Some (vset V)
     | Some msk \<Rightarrow> map_option (\<lambda>m. hits (ibucket m) (vset V)) (iclu A (KProj msk)))"
| "removed A t = None"

fun imat :: "view \<Rightarrow> itable" where
  "imat (VTab w A) = A"
| "imat (VOr V W) = iunion (imat V) (imat W)"
| "imat (VSel V t) = (let A = imat V in case removed A t of
     Some D \<Rightarrow> iminus A D
   | None \<Rightarrow> itab (vset (VSel (VTab None A) t)))"
| "imat (VAgg p V) = itab (uagg p (vset V))"

definition vbuild :: "view \<Rightarrow> view" where
  "vbuild V = (if vnone V then vtab {} else VTab (origin V) (imat V))"

subsection \<open>The keys of a view\<close>

text \<open>The table of a view's keys is again a view.  For a selection it consists of those keys of the
  tables below that the selection still has.  A comparison becomes a selection unless the table
  has the derived table or no clusterings at all.\<close>

fun vtop :: "view \<Rightarrow> view" where
  "vtop (VSel V t) = vtop V"
| "vtop V = V"

lemma size_vtop: "size (vtop V) \<le> size V"
  by (induct V rule: vtop.induct) auto

lemma vtop_sub: "vset V \<subseteq> vset (vtop V)"
  by (induct V rule: vtop.induct) auto

function vimg :: "tkey \<Rightarrow> view \<Rightarrow> view" where
  "vimg f (VTab w A) = VTab w (iview f A)"
| "vimg f (VOr V W) = VOr (vimg f V) (vimg f W)"
| "vimg f (VSel V t) = (let U = VSel V t in case vclu U f of
     None \<Rightarrow> VTab (origin U) (itab (kimg f (vset U)))
   | Some _ \<Rightarrow> VSel (vimg f (vtop V)) (TKey f U))"
| "vimg f (VAgg p V) = (let U = VAgg p V in VTab (origin U) (itab (kimg f (vset U))))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(_, V). size V)") (auto simp: less_Suc_eq_le intro: le_trans[OF size_vtop])

text \<open>An aggregation is read off a table that has its result.  A selection of such a table has it, too, if
  it removes so few tuples that the table's clusterings are kept (@{text vkept}).  Otherwise it
  is computed if the tables cannot be asked for single groups, and else it is a view.  A table is only
  asked for the aggregation itself (@{text agg_req} below) unless its values have no summaries.  The type
  of the operator tells this for floats (@{text arep}), except for AVG and MED, whose own type is always
  that of floats.  Without a kept result, these are thus computed at once.\<close>

definition arep :: "eaggp \<Rightarrow> bool" where
  "arep p = (case p of (g0, \<omega>, f, k, pos) \<Rightarrow>
     snd \<omega> \<noteq> TFloat \<or> fst \<omega> = Formula.Agg_Cnt \<or> fst \<omega> = Formula.Agg_Avg \<or> fst \<omega> = Formula.Agg_Med)"

fun vkept :: "eaggp \<Rightarrow> view \<Rightarrow> itable option" where
  "vkept p (VTab w A) = (if iderived (KAgg p) A then Some A else None)"
| "vkept p (VSel V t) = (case vkept p V of None \<Rightarrow> None
     | Some A \<Rightarrow> (case removed A t of None \<Rightarrow> None
       | Some D \<Rightarrow> if ikeeps A D then Some (isub D A) else None))"
| "vkept p V = None"

definition vagg :: "eaggp \<Rightarrow> view \<Rightarrow> view" where
  "vagg p V = (case vkept p V of
     Some A \<Rightarrow> VTab (case V of VTab w _ \<Rightarrow> w | _ \<Rightarrow> origin V) (iview (KAgg p) A)
   | None \<Rightarrow> if fst p \<or> (case V of VTab _ A \<Rightarrow> arep p \<or> igroups p A = None | _ \<Rightarrow> vbare V)
       then VTab (origin (VAgg p V)) (itab (uagg p (vset V))) else VAgg p V)"

definition vview :: "tkey \<Rightarrow> view \<Rightarrow> view" where
  "vview f V = (case (f, V) of
     (KSel c, VTab w A) \<Rightarrow> if ibare A \<or> iderived f A then vimg f V else VSel V (TCmp c)
   | (KSel c, _) \<Rightarrow> VSel V (TCmp c)
   | (KAgg p, _) \<Rightarrow> vagg p V
   | _ \<Rightarrow> vimg f V)"

subsection \<open>Joins\<close>

definition probe :: "mrg list \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> utable) \<Rightarrow> utable \<Rightarrow> utable" where
  "probe p lk h A = fold (\<lambda>a acc. acc \<union> emerge p a ` h (eproj lk a)) (csl A) {}"

definition probe_l :: "mrg list \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> utable) \<Rightarrow> utable \<Rightarrow> utable" where
  "probe_l p rk h B = fold (\<lambda>b acc. acc \<union> (\<lambda>a. emerge p a b) ` h (eproj rk b)) (csl B) {}"

text \<open>A look-up in a view with an aggregation computes the groups that it finds.  A join thus asks such a
  view once per key and joins the tuples that it finds as a table.\<close>

fun computes :: "view \<Rightarrow> bool" where
  "computes (VTab w A) = False"
| "computes (VOr V W) = (computes V \<or> computes W)"
| "computes (VSel V t) = computes V"
| "computes (VAgg p V) = True"

definition vpart :: "view \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> utable) option" where
  "vpart V msk = (if computes V then vclu V (KProj msk) else None)"

text \<open>Where both sides contribute columns, a join without a clustering builds an index of the
  smaller side.  An existing clustering is thus always used; if both sides have one, the smaller
  side probes the other.  Where one side only selects tuples of the other, the clustering is used if
  that side has at most a quarter of the tuples: a larger part of the table is cheaper to select by
  reading the table.  An anti-join is a view.\<close>

definition vsemi :: "bool list \<Rightarrow> view \<Rightarrow> view \<Rightarrow> utable" where
  "vsemi msk V W = (case if vfew 4 W V then vclu V (KProj msk) else None of
     Some h \<Rightarrow> hits h (vset W)
   | None \<Rightarrow> let p = vmem W in Set.filter (\<lambda>x. p (eproj msk x)) (vset V))"

fun vjoin_pos :: "ejoin_plan \<Rightarrow> view \<Rightarrow> view \<Rightarrow> view" where
  "vjoin_pos EJEq V W = vtab (if vfew 1 V W then Set.filter (vmem W) (vset V)
     else Set.filter (vmem V) (vset W))"
| "vjoin_pos EJEmp V W = (if vmem W [] then V else vtab {})"
| "vjoin_pos (EJSub msk) V W = vtab (vsemi msk V W)"
| "vjoin_pos (EJSup msk) V W = vtab (vsemi msk W V)"
| "vjoin_pos (EJGen p lk rk) V W = vtab (case vpart V lk of
     Some h \<Rightarrow> let B = vset W in ggen_join p lk rk (hits h (eproj rk ` B)) B
   | None \<Rightarrow> (case vpart W rk of
     Some h \<Rightarrow> let A = vset V in ggen_join p lk rk A (hits h (eproj lk ` A))
   | None \<Rightarrow> (case (vclu V (KProj lk), vclu W (KProj rk)) of
     (Some g, Some h) \<Rightarrow> if vfew 1 V W then probe p lk h (vset V) else probe_l p rk g (vset W)
   | (Some g, None) \<Rightarrow> probe_l p rk g (vset W)
   | (None, Some h) \<Rightarrow> probe p lk h (vset V)
   | (None, None) \<Rightarrow> ggen_join p lk rk (vset V) (vset W))))"

fun vjoin_neg :: "ejoin_plan \<Rightarrow> view \<Rightarrow> view \<Rightarrow> view" where
  "vjoin_neg EJEq V W = VSel V (TNotIn None W)"
| "vjoin_neg EJEmp V W = (if vmem W [] then vtab {} else V)"
| "vjoin_neg (EJSub msk) V W = VSel V (TNotIn (Some msk) W)"
| "vjoin_neg pl V W = V"

definition vjoin :: "ejoin_plan \<Rightarrow> view \<Rightarrow> bool \<Rightarrow> view \<Rightarrow> view" where
  "vjoin pl V pos W = (if vnone V then V
     else if vnone W then (if pos then vtab {} else V)
     else if \<not> pos then vjoin_neg pl V W
     else if vfin V \<and> vfin W then vjoin_pos pl V W
     else vtab (gbin_join pl (vset V) True (vset W)))"

definition vbuckets :: "view \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> event_data tuple list) option" where
  "vbuckets V msk =
     (if vfin V then map_option (\<lambda>h k. csl (h k)) (vclu V (KProj msk)) else None)"

definition vmulti_join :: "join_plan \<Rightarrow> ejoin_plan list \<Rightarrow> view list \<Rightarrow> view" where
  "vmulti_join = multi_join vset (\<lambda>X. vtab X) vroom vmem vjoin vbuckets"

(*<*)
end
(*>*)
