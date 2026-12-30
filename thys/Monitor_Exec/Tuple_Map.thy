(*<*)
theory Tuple_Map
  imports Tuple_Trie Short_Tuples "Monitor_Data_Structures.Mapping_Operations"
begin
(*>*)

section \<open>Maps from tuples\<close>

text \<open>A type of maps from tuples whose code is a hash trie.  Two maps are equal if they map the same
  tuples to the same values, whatever the shapes of their tries.\<close>

subsection \<open>Well-formed tries\<close>

text \<open>In a well-formed trie, each tuple is once and at the place that its code gives.  Its keys are then
  the tuples that are in it.\<close>

fun tks :: "'v ttrie \<Rightarrow> event_data tuple set" where
  "tks TNil = {}"
| "tks (TLeaf g x v r) = Set.insert x (fst ` set r)"
| "tks (TNode a b c d) = tks a \<union> tks b \<union> tks c \<union> tks d"

fun twf :: "(event_data tuple \<Rightarrow> uint) \<Rightarrow> 'v ttrie \<Rightarrow> bool" where
  "twf H TNil = True"
| "twf H (TLeaf g x v r) = (x \<notin> fst ` set r \<and> distinct (map fst r) \<and> H x = g \<and> (\<forall>y \<in> fst ` set r. H y = g))"
| "twf H (TNode a b c d) = (twf (\<lambda>x. udrop2 (H x)) a \<and> twf (\<lambda>x. udrop2 (H x)) b \<and>
     twf (\<lambda>x. udrop2 (H x)) c \<and> twf (\<lambda>x. udrop2 (H x)) d \<and>
     (\<forall>y \<in> tks a. low0 (H y) \<and> low1 (H y)) \<and> (\<forall>y \<in> tks b. low0 (H y) \<and> \<not> low1 (H y)) \<and>
     (\<forall>y \<in> tks c. \<not> low0 (H y) \<and> low1 (H y)) \<and> (\<forall>y \<in> tks d. \<not> low0 (H y) \<and> \<not> low1 (H y)))"

lemma aget_None: "aget k r = None \<longleftrightarrow> k \<notin> fst ` set r"
  by (induct k r rule: aget.induct) (auto simp: teq_def)

lemma tget_None: "twf H t \<Longrightarrow> tget (H k) k t = None \<longleftrightarrow> k \<notin> tks t"
proof (induct H t rule: twf.induct)
  case (3 H a b c d)
  then show ?case by (cases "low0 (H k)"; cases "low1 (H k)") auto
qed (auto simp: teq_def aget_None)

lemma tleaf_simps: "tks (tleaf g r) = fst ` set r"
  "distinct (map fst r) \<Longrightarrow> \<forall>y \<in> fst ` set r. H y = g \<Longrightarrow> twf H (tleaf g r)"
  by (cases r; force simp: tleaf_def)+

lemma tnode_simps: "twf H (tnode a b c d) \<longleftrightarrow> twf H (TNode a b c d)" "tks (tnode a b c d) = tks (TNode a b c d)"
  by (auto simp: tnode_def tnil_iff)

lemma adel_keys: "fst ` set (adel k r) = fst ` set r - {k}"
  by (induct k r rule: adel.induct) (auto simp: teq_def)

lemma distinct_adel: "distinct (map fst r) \<Longrightarrow> distinct (map fst (adel k r))"
proof (induct k r rule: adel.induct)
  case (2 k x v r)
  then show ?case using adel_keys[of k r] by (auto simp: teq_def)
qed simp

lemma twf_tfork:
  assumes "h \<noteq> g" "H k = h" "\<forall>y \<in> S. H y = g"
    "\<And>G. twf G (t (G k))" "\<And>h. tks (t h) = {k}"
    "\<And>G g. \<forall>y \<in> S. G y = g \<Longrightarrow> twf G (u g)" "\<And>g. tks (u g) = S"
  shows "twf H (tfork h t g u) \<and> tks (tfork h t g u) = Set.insert k S"
  using assms
proof (induct h t g u arbitrary: H rule: tfork.induct)
  case (1 h t g u)
  show ?case
  proof (cases "low0 h = low0 g \<and> low1 h = low1 g")
    case True
    then have n: "udrop2 h \<noteq> udrop2 g" using 1(2) uint_split[of h g] by simp
    have "twf (\<lambda>x. udrop2 (H x)) (tfork (udrop2 h) t (udrop2 g) u) \<and>
        tks (tfork (udrop2 h) t (udrop2 g) u) = Set.insert k S"
      by (rule 1(1)[OF 1(2) True n]) (use 1(3-) in auto)
    then show ?thesis
      using True 1(2,3,4) by (subst (1 2) tfork.simps) (auto simp: tone_def)
  next
    case False
    have t: "twf (\<lambda>x. udrop2 (H x)) (t (udrop2 h))" "twf (\<lambda>x. udrop2 (H x)) (u (udrop2 g))"
      using 1(3,4) 1(5)[of "\<lambda>x. udrop2 (H x)"] by (auto intro!: 1(7))
    have e: "tfork h t g u = ttwo h (t (udrop2 h)) g (u (udrop2 g))"
      using False 1(2) by (subst tfork.simps) auto
    note r = t 1(6)[of "udrop2 h"] 1(8)[of "udrop2 g"] 1(3,4) False
    show ?thesis
      unfolding e ttwo_def Let_def
      by (cases "low0 h"; cases "low1 h"; cases "low0 g"; cases "low1 g") (use r in simp_all)
  qed
qed

lemma twf_talter:
  "twf H t \<Longrightarrow> H k = h \<Longrightarrow> twf H (snd (talter f h k t)) \<and>
     tks (snd (talter f h k t)) = (if f (tget h k t) = None then tks t - {k} else Set.insert k (tks t))"
proof (induct f h k t arbitrary: H rule: talter.induct)
  case (1 f h k)
  then show ?case by (auto split: option.split)
next
  case (2 f h k g x v r)
  consider "h \<noteq> g" | "h = g" "k = x" | "h = g" "k \<noteq> x" by blast
  then show ?case
  proof cases
    case 1
    let ?S = "Set.insert x (fst ` set r)"
    have "twf H (tfork h (\<lambda>h. TLeaf h k w []) g (\<lambda>g. TLeaf g x v r)) \<and>
        tks (tfork h (\<lambda>h. TLeaf h k w []) g (\<lambda>g. TLeaf g x v r)) = Set.insert k ?S" for w
      by (rule twf_tfork[where k = k and S = ?S]) (use 1 2 in auto)
    moreover have "k \<notin> ?S" using 1 2 by auto
    ultimately show ?thesis using 1 2 by (auto split: option.split)
  next
    case c: 2
    have "x \<notin> fst ` set r" using 2(1) by simp
    then have "adel x r = r" by (induct r) (auto simp: teq_def)
    then show ?thesis using 2 c by (auto simp: teq_def tleaf_simps split: option.split)
  next
    case 3
    show ?thesis using 2 3 adel_keys[of k r] distinct_adel[of r k]
      by (auto simp: teq_def Let_def split: option.split)
  qed
next
  case (3 f h k a b c d)
  let ?G = "\<lambda>x. udrop2 (H x)"
  have o: "twf ?G a" "twf ?G b" "twf ?G c" "twf ?G d" "?G k = udrop2 h" using 3(5,6) by simp_all
  consider "low0 h" "low1 h" | "low0 h" "\<not> low1 h" | "\<not> low0 h" "low1 h" | "\<not> low0 h" "\<not> low1 h" by blast
  then show ?case
  proof cases
    case 1
    obtain e t where t: "talter f (udrop2 h) k a = (e, t)" by fastforce
    have k: "k \<notin> tks b" "k \<notin> tks c" "k \<notin> tks d" using 3(5,6) 1 by auto
    from 3(1)[OF refl 1 o(1,5)] t have
      T: "twf ?G t" "tks t = (if f (tget (udrop2 h) k a) = None then tks a - {k} else Set.insert k (tks a))"
      by simp_all
    have q: "\<forall>y \<in> tks t. low0 (H y) \<and> low1 (H y)" unfolding T(2) using 3(5,6) 1 by simp
    have s: "snd (talter f h k (TNode a b c d)) = tnode t b c d"
      "tget h k (TNode a b c d) = tget (udrop2 h) k a" using 1 t by (simp_all add: Let_def)
    show ?thesis unfolding s tnode_simps using 3(5) T(1) q k by (simp add: T(2)) blast
  next
    case 2
    obtain e t where t: "talter f (udrop2 h) k b = (e, t)" by fastforce
    have k: "k \<notin> tks a" "k \<notin> tks c" "k \<notin> tks d" using 3(5,6) 2 by auto
    from 3(2)[OF refl 2 o(2,5)] t have
      T: "twf ?G t" "tks t = (if f (tget (udrop2 h) k b) = None then tks b - {k} else Set.insert k (tks b))"
      by simp_all
    have q: "\<forall>y \<in> tks t. low0 (H y) \<and> \<not> low1 (H y)" unfolding T(2) using 3(5,6) 2 by simp
    have s: "snd (talter f h k (TNode a b c d)) = tnode a t c d"
      "tget h k (TNode a b c d) = tget (udrop2 h) k b" using 2 t by (simp_all add: Let_def)
    show ?thesis unfolding s tnode_simps using 3(5) T(1) q k by (simp add: T(2)) blast
  next
    case c: 3
    obtain e t where t: "talter f (udrop2 h) k c = (e, t)" by fastforce
    have k: "k \<notin> tks a" "k \<notin> tks b" "k \<notin> tks d" using 3(5,6) c by auto
    from 3(3)[OF refl c o(3,5)] t have
      T: "twf ?G t" "tks t = (if f (tget (udrop2 h) k c) = None then tks c - {k} else Set.insert k (tks c))"
      by simp_all
    have q: "\<forall>y \<in> tks t. \<not> low0 (H y) \<and> low1 (H y)" unfolding T(2) using 3(5,6) c by simp
    have s: "snd (talter f h k (TNode a b c d)) = tnode a b t d"
      "tget h k (TNode a b c d) = tget (udrop2 h) k c" using c t by (simp_all add: Let_def)
    show ?thesis unfolding s tnode_simps using 3(5) T(1) q k by (simp add: T(2)) blast
  next
    case 4
    obtain e t where t: "talter f (udrop2 h) k d = (e, t)" by fastforce
    have k: "k \<notin> tks a" "k \<notin> tks b" "k \<notin> tks c" using 3(5,6) 4 by auto
    from 3(4)[OF refl 4 o(4,5)] t have
      T: "twf ?G t" "tks t = (if f (tget (udrop2 h) k d) = None then tks d - {k} else Set.insert k (tks d))"
      by simp_all
    have q: "\<forall>y \<in> tks t. \<not> low0 (H y) \<and> \<not> low1 (H y)" unfolding T(2) using 3(5,6) 4 by simp
    have s: "snd (talter f h k (TNode a b c d)) = tnode a b c t"
      "tget h k (TNode a b c d) = tget (udrop2 h) k d" using 4 t by (simp_all add: Let_def)
    show ?thesis unfolding s tnode_simps using 3(5) T(1) q k by (simp add: T(2)) blast
  qed
qed

text \<open>The keys as a list, and how many tuples fewer than \<open>n\<close> there are.\<close>

fun tkeys :: "'v ttrie \<Rightarrow> event_data tuple list \<Rightarrow> event_data tuple list" where
  "tkeys TNil ks = ks"
| "tkeys (TLeaf g x v r) ks = x # map fst r @ ks"
| "tkeys (TNode a b c d) ks = tkeys a (tkeys b (tkeys c (tkeys d ks)))"

lemma set_tkeys: "set (tkeys t ks) = tks t \<union> set ks"
  by (induct t ks rule: tkeys.induct) auto

fun troom :: "nat \<Rightarrow> 'v ttrie \<Rightarrow> nat" where
  "troom n TNil = n"
| "troom n (TLeaf g x v r) = n - 1 - length r"
| "troom n (TNode a b c d) = (if n = 0 then 0 else troom (troom (troom (troom n a) b) c) d)"

lemma finite_tks: "finite (tks t)"
  by (induct t) simp_all

lemma troom: "twf H t \<Longrightarrow> troom n t = n - card (tks t)"
proof (induct H t arbitrary: n rule: twf.induct)
  case (2 H g x v r)
  then have "card (fst ` set r) = length r" by (metis distinct_card length_map list.set_map twf.simps(2))
  then show ?case using 2 by simp
next
  case (3 H a b c d)
  have "tks a \<inter> tks b = {}" "(tks a \<union> tks b) \<inter> tks c = {}" "(tks a \<union> tks b \<union> tks c) \<inter> tks d = {}"
    using 3(5) by auto
  then have "card (tks (TNode a b c d)) = card (tks a) + card (tks b) + card (tks c) + card (tks d)"
    by (simp add: card_Un_disjoint finite_tks)
  then show ?case using 3 by simp
qed simp

text \<open>The tuples that satisfy a predicate.\<close>

fun tfilter :: "(event_data tuple \<Rightarrow> bool) \<Rightarrow> 'v ttrie \<Rightarrow> 'v ttrie" where
  "tfilter P TNil = TNil"
| "tfilter P (TLeaf g x v r) = tleaf g (filter (\<lambda>p. P (fst p)) ((x, v) # r))"
| "tfilter P (TNode a b c d) = tnode (tfilter P a) (tfilter P b) (tfilter P c) (tfilter P d)"

lemma aget_filter: "aget k (filter (\<lambda>p. P (fst p)) r) = (if P k then aget k r else None)"
  by (induct r) (auto simp: teq_def)

lemma tget_tfilter: "tget h k (tfilter P t) = (if P k then tget h k t else None)"
  by (induct P t arbitrary: h rule: tfilter.induct) (auto simp: aget_filter[simplified] teq_def)

lemma twf_tfilter: "twf H t \<Longrightarrow> twf H (tfilter P t) \<and> tks (tfilter P t) = {x \<in> tks t. P x}"
proof (induct H t rule: twf.induct)
  case (2 H g x v r)
  let ?r = "filter (\<lambda>p. P (fst p)) ((x, v) # r)"
  have "distinct (map fst ((x, v) # r))" using 2 by simp
  then have "distinct (map fst ?r)" by (rule distinct_map_filter)
  moreover have "\<forall>y \<in> fst ` set ?r. H y = g" using 2 by auto
  ultimately show ?case unfolding tfilter.simps tleaf_simps(1) by (intro conjI tleaf_simps(2)) auto
next
  case (3 H a b c d)
  then show ?case by (simp add: tnode_simps) blast
qed simp_all

text \<open>The entries as a list.\<close>

fun tentries :: "'v ttrie \<Rightarrow> (event_data tuple \<times> 'v) list \<Rightarrow> (event_data tuple \<times> 'v) list" where
  "tentries TNil es = es"
| "tentries (TLeaf g x v r) es = (x, v) # r @ es"
| "tentries (TNode a b c d) es = tentries a (tentries b (tentries c (tentries d es)))"

lemma keys_tentries: "fst ` set (tentries t es) = tks t \<union> fst ` set es"
  by (induct t es rule: tentries.induct) (auto simp: image_Un)

lemma distinct_tentries: "twf H t \<Longrightarrow> distinct (map fst es) \<Longrightarrow> tks t \<inter> fst ` set es = {} \<Longrightarrow>
  distinct (map fst (tentries t es))"
proof (induct H t arbitrary: es rule: twf.induct)
  case (3 H a b c d)
  have d: "distinct (map fst (tentries d es))" by (rule 3(4)) (use 3(5-) in auto)
  have c: "distinct (map fst (tentries c (tentries d es)))"
    by (rule 3(3)) (use d 3(5-) in \<open>auto simp: keys_tentries\<close>)
  have b: "distinct (map fst (tentries b (tentries c (tentries d es))))"
    by (rule 3(2)) (use c 3(5-) in \<open>auto simp: keys_tentries\<close>)
  show ?case unfolding tentries.simps
    by (rule 3(1)) (use b 3(5-) in \<open>auto simp: keys_tentries\<close>)
qed auto

lemma aget_map_of: "aget k r = map_of r k"
  by (induct k r rule: aget.induct) (auto simp: teq_def)

lemma map_of_tentries: "twf H t \<Longrightarrow> map_of (tentries t es) k =
  (case tget (H k) k t of None \<Rightarrow> map_of es k | Some v \<Rightarrow> Some v)"
proof (induct H t arbitrary: es rule: twf.induct)
  case (2 H g x v r)
  then show ?case by (auto simp: teq_def aget_map_of map_add_def map_of_eq_None_iff split: option.splits)
next
  case (3 H a b c d)
  let ?G = "\<lambda>x. udrop2 (H x)"
  have t: "twf ?G a" "twf ?G b" "twf ?G c" "twf ?G d" using 3(5) by simp_all
  note I = 3(1)[OF t(1)] 3(2)[OF t(1,2)] 3(3)[OF t(1-3)] 3(4)[OF t]
  have n: "tget (?G k) k u = None" if "twf ?G u" "k \<notin> tks u" for u
    using tget_None[OF that(1), of k] that(2) by simp
  consider "low0 (H k)" "low1 (H k)" | "low0 (H k)" "\<not> low1 (H k)" | "\<not> low0 (H k)" "low1 (H k)"
    | "\<not> low0 (H k)" "\<not> low1 (H k)" by blast
  then show ?case
  proof cases
    case 1
    then have "k \<notin> tks b" "k \<notin> tks c" "k \<notin> tks d" using 3(5) by auto
    then show ?thesis using 1 by (simp add: I n t split: option.split)
  next
    case 2
    then have "k \<notin> tks a" "k \<notin> tks c" "k \<notin> tks d" using 3(5) by auto
    then show ?thesis using 2 by (simp add: I n t split: option.split)
  next
    case c: 3
    then have "k \<notin> tks a" "k \<notin> tks b" "k \<notin> tks d" using 3(5) by auto
    then show ?thesis using c by (simp add: I n t split: option.split)
  next
    case 4
    then have "k \<notin> tks a" "k \<notin> tks b" "k \<notin> tks c" using 3(5) by auto
    then show ?thesis using 4 by (simp add: I n t split: option.split)
  qed
qed simp

typedef 'v wtrie = "{t :: 'v ttrie. twf hash_tuple t}" morphisms wtrie_of Abs_wtrie
  by (rule exI[of _ TNil]) simp

setup_lifting type_definition_wtrie

subsection \<open>Maps\<close>

typedef 'v tupmap = "UNIV :: (event_data tuple, 'v) mapping set" morphisms tm_map tm_of ..

definition tm_get :: "'v tupmap \<Rightarrow> event_data tuple \<Rightarrow> 'v option" where
  "tm_get m k = Mapping.lookup (tm_map m) k"

lemma tm_eqI: "(\<And>k. tm_get m k = tm_get n k) \<Longrightarrow> m = n"
  unfolding tm_get_def by (metis mapping_eqI tm_map_inject)

definition tm_empty :: "'v tupmap" where
  "tm_empty = tm_of Mapping.empty"

definition tm_alter :: "('v option \<Rightarrow> 'v option) \<Rightarrow> event_data tuple \<Rightarrow> 'v tupmap \<Rightarrow> 'v option \<times> 'v tupmap" where
  "tm_alter f k m = (let e = tm_get m k in
     (e, tm_of (case f e of None \<Rightarrow> Mapping.delete k (tm_map m) | Some w \<Rightarrow> Mapping.update k w (tm_map m))))"

definition tm_update :: "event_data tuple \<Rightarrow> 'v \<Rightarrow> 'v tupmap \<Rightarrow> 'v tupmap" where
  "tm_update k v m = snd (tm_alter (\<lambda>_. Some v) k m)"

definition tm_delete :: "event_data tuple \<Rightarrow> 'v tupmap \<Rightarrow> 'v tupmap" where
  "tm_delete k m = snd (tm_alter (\<lambda>_. None) k m)"

definition tm_keys :: "'v tupmap \<Rightarrow> event_data tuple set" where
  "tm_keys m = {k. tm_get m k \<noteq> None}"

lemma tm_get_of: "tm_get (tm_of m) k = Mapping.lookup m k"
  by (simp add: tm_get_def tm_of_inverse)

lemma tm_get_alter: "tm_get (snd (tm_alter f k m)) x = (if x = k then f (tm_get m k) else tm_get m x)"
  by (simp add: tm_alter_def Let_def tm_get_of Mapping.lookup_update' lookup_delete split: option.split)
    (simp add: tm_get_def)

lemma tm_simps[simp]:
  "tm_get tm_empty x = None"
  "tm_get (tm_update k v m) x = (if x = k then Some v else tm_get m x)"
  "tm_get (tm_delete k m) x = (if x = k then None else tm_get m x)"
  "x \<in> tm_keys m \<longleftrightarrow> tm_get m x \<noteq> None"
  by (simp_all add: tm_empty_def tm_get_of tm_update_def tm_delete_def tm_get_alter tm_keys_def)

lemma tm_alter: "tm_alter f k m = (tm_get m k,
    case f (tm_get m k) of None \<Rightarrow> tm_delete k m | Some w \<Rightarrow> tm_update k w m)"
proof -
  have "snd (tm_alter f k m) = (case f (tm_get m k) of None \<Rightarrow> tm_delete k m | Some w \<Rightarrow> tm_update k w m)"
    by (rule tm_eqI) (simp add: tm_get_alter split: option.split)
  moreover have "fst (tm_alter f k m) = tm_get m k" by (simp add: tm_alter_def Let_def)
  ultimately show ?thesis by (metis prod.collapse)
qed

subsection \<open>Code\<close>

definition Tm :: "'v wtrie \<Rightarrow> 'v tupmap" where
  "Tm t = tm_of (tmap (wtrie_of t))"

code_datatype Tm

lift_definition wempty :: "'v wtrie" is TNil by simp

text \<open>The result of a change, the old value and the new trie, has a type of its own, so that the code
  computes both in one descent.\<close>

typedef 'v wresult = "{(e :: 'v option, t :: 'v ttrie). twf hash_tuple t}" morphisms wresult_of Abs_wresult
  by (rule exI[of _ "(None, TNil)"]) simp

setup_lifting type_definition_wresult

lift_definition walter :: "('v option \<Rightarrow> 'v option) \<Rightarrow> event_data tuple \<Rightarrow> 'v wtrie \<Rightarrow> 'v wresult" is tupdate
  by (simp add: tupdate_def case_prod_beta twf_talter)

lift_definition wold :: "'v wresult \<Rightarrow> 'v option" is fst .

lift_definition wnew :: "'v wresult \<Rightarrow> 'v wtrie" is snd by auto

lemma tm_get_Tm[code]: "tm_get (Tm t) k = tget (hash_tuple k) k (wtrie_of t)"
  by (simp add: Tm_def tm_get_of lookup_tmap)

lemma tm_empty_code[code]: "tm_empty = Tm wempty"
  by (rule tm_eqI) (simp add: tm_get_Tm wempty.rep_eq)

lemma walter_Tm: "wold (walter f k t) = tm_get (Tm t) k" "snd (tm_alter f k (Tm t)) = Tm (wnew (walter f k t))"
  by (simp add: wold.rep_eq walter.rep_eq tm_get_Tm tupdate_def fst_talter)
    (rule tm_eqI, simp add: tm_get_alter tm_get_Tm wnew.rep_eq walter.rep_eq tupdate_def tget_talter)

lemma tm_alter_code[code]: "tm_alter f k (Tm t) = (let r = walter f k t in (wold r, Tm (wnew r)))"
  unfolding Let_def walter_Tm(1) walter_Tm(2)[symmetric] by (simp add: tm_alter)

lemma tm_update_code[code]: "tm_update k v (Tm t) = Tm (wnew (walter (\<lambda>_. Some v) k t))"
  by (simp add: tm_update_def walter_Tm)

lemma tm_delete_code[code]: "tm_delete k (Tm t) = Tm (wnew (walter (\<lambda>_. None) k t))"
  by (simp add: tm_delete_def walter_Tm)

lemma tm_keys_Tm: "tm_keys (Tm t) = tks (wtrie_of t)"
proof (rule set_eqI)
  fix k
  have t: "twf hash_tuple (wtrie_of t)" using wtrie_of[of t] by simp
  show "k \<in> tm_keys (Tm t) \<longleftrightarrow> k \<in> tks (wtrie_of t)"
    by (simp only: tm_simps(4) tm_get_Tm tget_None[OF t] not_not)
qed

lemma tm_keys_code[code]: "tm_keys (Tm t) = set (tkeys (wtrie_of t) [])"
  by (simp add: tm_keys_Tm set_tkeys)

lemma troom_Tm: "troom n (wtrie_of t) = n - card (tm_keys (Tm t))"
  unfolding tm_keys_Tm by (rule troom) (use wtrie_of[of t] in simp)

subsection \<open>Sets of tuples\<close>

text \<open>A set of tuples enters, leaves, or leaves as far as the tuples have a given value, in which case
  those that leave are collected.\<close>

definition tm_update_set :: "'v \<Rightarrow> event_data tuple set \<Rightarrow> 'v tupmap \<Rightarrow> 'v tupmap" where
  "tm_update_set v X m = tm_of (upd_set (tm_map m) (\<lambda>_. v) X)"

definition tm_delete_set :: "event_data tuple set \<Rightarrow> 'v tupmap \<Rightarrow> 'v tupmap" where
  "tm_delete_set X m = tm_of (mapping_delete_set (tm_map m) X)"

definition tm_expire :: "ts \<times> event_data tuple set \<Rightarrow> ts tupmap \<times> event_data tuple set \<Rightarrow>
    ts tupmap \<times> event_data tuple set" where
  "tm_expire e a = map_prod tm_of id (filter_set e (map_prod tm_map id a))"

definition tm_filter :: "(event_data tuple \<Rightarrow> bool) \<Rightarrow> 'v tupmap \<Rightarrow> 'v tupmap" where
  "tm_filter P m = tm_of (Mapping.filter (\<lambda>k _. P k) (tm_map m))"

lemma tm_get_sets:
  "tm_get (tm_update_set v X m) k = (if k \<in> X then Some v else tm_get m k)"
  "tm_get (tm_delete_set X m) k = (if k \<in> X then None else tm_get m k)"
  "tm_get (tm_filter P m) k = (if P k then tm_get m k else None)"
  by (auto simp: tm_update_set_def tm_delete_set_def tm_filter_def tm_get_of tm_get_def[of m]
      Mapping_lookup_upd_set delete_set_lookup Mapping.lookup_filter split: option.splits)

lemma tm_expire: "tm_expire (t, X) (m, D) =
  (let L = {x \<in> X. tm_get m x = Some t} in (tm_delete_set L m, D \<union> L))"
  by (auto simp: tm_expire_def filter_set.simps Let_def tm_get_def Mapping.keys_dom_lookup
      Mapping.lookup_filter tm_delete_set_def mapping_delete_set_def
      intro!: arg_cong[of _ _ tm_of] mapping_eqI split: option.splits if_splits)

lemma tm_get_fold_update: "tm_get (fold (\<lambda>x. tm_update x v) xs m) k = (if k \<in> set xs then Some v else tm_get m k)"
  by (induct xs arbitrary: m) auto

lemma tm_get_fold_delete: "tm_get (fold tm_delete xs m) k = (if k \<in> set xs then None else tm_get m k)"
  by (induct xs arbitrary: m) auto

lemma tm_update_set_code[code]: "tm_update_set v X m =
  (if finite X then fold (\<lambda>x. tm_update x v) (csl X) m
   else Code.abort (STR ''tm_update_set: infinite'') (\<lambda>_. tm_update_set v X m))"
  by (auto intro!: tm_eqI simp: tm_get_sets tm_get_fold_update set_csl_ed)

lemma tm_delete_set_code[code]: "tm_delete_set X m =
  (if finite X then fold tm_delete (csl X) m
   else Code.abort (STR ''tm_delete_set: infinite'') (\<lambda>_. tm_delete_set X m))"
  by (auto intro!: tm_eqI simp: tm_get_sets tm_get_fold_delete set_csl_ed)

definition tm_expire1 :: "ts \<Rightarrow> event_data tuple \<Rightarrow> ts tupmap \<times> event_data tuple set \<Rightarrow>
    ts tupmap \<times> event_data tuple set" where
  "tm_expire1 t x a = (case tm_get (fst a) x of None \<Rightarrow> a
     | Some u \<Rightarrow> if u = t then (tm_delete x (fst a), Set.insert x (snd a)) else a)"

lemma tm_expire1: "tm_expire1 t x a = tm_expire (t, {x}) a"
proof -
  obtain m D where a: "a = (m, D)" by fastforce
  show ?thesis
    unfolding a tm_expire1_def tm_expire Let_def fst_conv snd_conv
    by (cases "tm_get m x") (auto intro!: tm_eqI simp: tm_get_sets)
qed

lemma fold_tm_expire1: "distinct xs \<Longrightarrow> fold (tm_expire1 t) xs a = tm_expire (t, set xs) a"
proof (induct xs arbitrary: a)
  case Nil
  then show ?case by (cases a) (auto intro!: tm_eqI simp: tm_expire tm_get_sets)
next
  case (Cons x xs)
  obtain m D where a: "a = (m, D)" by fastforce
  show ?case
    using Cons unfolding a
    by (auto intro!: tm_eqI simp: tm_expire1 tm_expire tm_get_sets Let_def split: if_splits)
qed

lemma tm_expire_code[code]: "tm_expire (t, X) a =
  (if finite X then fold (tm_expire1 t) (csl X) a
   else Code.abort (STR ''tm_expire: infinite'') (\<lambda>_. tm_expire (t, X) a))"
  by (simp add: fold_tm_expire1 distinct_csl_edl set_csl_ed)

lift_definition wfilter :: "(event_data tuple \<Rightarrow> bool) \<Rightarrow> 'v wtrie \<Rightarrow> 'v wtrie" is tfilter
  by (simp add: twf_tfilter)

lemma tm_filter_code[code]: "tm_filter P (Tm t) = Tm (wfilter P t)"
  by (rule tm_eqI) (simp add: tm_get_sets tm_get_Tm wfilter.rep_eq tget_tfilter)

text \<open>A map is split into the entries whose keys fail a probe of a set of tuples, and the others.  An
  absent tuple is found by the scan of the map, a present one by the scan of the set.\<close>

definition tm_split :: "bool \<Rightarrow> event_data tuple set \<Rightarrow> 'v tupmap \<Rightarrow> 'v tupmap \<times> 'v tupmap" where
  "tm_split pos Y m = (tm_filter (\<lambda>k. (k \<in> Y) = (\<not> pos)) m, tm_filter (\<lambda>k. (k \<in> Y) = pos) m)"

definition tm_entries :: "'v wtrie \<Rightarrow> (event_data tuple \<times> 'v) list" where
  "tm_entries t = tentries (wtrie_of t) []"

lemma tm_entries: "distinct (map fst (tm_entries t))" "map_of (tm_entries t) k = tm_get (Tm t) k"
proof -
  have t: "twf hash_tuple (wtrie_of t)" using wtrie_of[of t] by simp
  show "distinct (map fst (tm_entries t))" unfolding tm_entries_def by (rule distinct_tentries[OF t]) simp_all
  show "map_of (tm_entries t) k = tm_get (Tm t) k"
    by (simp add: tm_entries_def map_of_tentries[OF t] tm_get_Tm split: option.split)
qed

definition tm_without :: "'w tupmap \<Rightarrow> 'v tupmap \<Rightarrow> 'v tupmap" where
  "tm_without D m = tm_filter (\<lambda>k. tm_get D k = None) m"

lemma tm_without_code[code]: "tm_without (Tm t) m = fold (\<lambda>e. tm_delete (fst e)) (tm_entries t) m"
proof (rule tm_eqI)
  fix k
  have "tm_get (Tm t) k = None \<longleftrightarrow> k \<notin> set (map fst (tm_entries t))"
    unfolding tm_entries(2)[symmetric] by (simp add: map_of_eq_None_iff)
  then show "tm_get (tm_without (Tm t) m) k = tm_get (fold (\<lambda>e. tm_delete (fst e)) (tm_entries t) m) k"
    using tm_get_fold_delete[of "map fst (tm_entries t)" m k]
    by (simp add: tm_without_def tm_get_sets fold_map comp_def)
qed

definition tm_restrict1 :: "'v tupmap \<Rightarrow> event_data tuple \<Rightarrow> 'v tupmap \<Rightarrow> 'v tupmap" where
  "tm_restrict1 m k a = (case tm_get m k of None \<Rightarrow> a | Some v \<Rightarrow> tm_update k v a)"

lemma tm_get_fold_restrict1: "tm_get (fold (tm_restrict1 m) ks a) k =
  (if k \<in> set ks \<and> tm_get m k \<noteq> None then tm_get m k else tm_get a k)"
proof (induct ks arbitrary: a)
  case (Cons x ks)
  then show ?case by (cases "tm_get m x") (auto simp: tm_restrict1_def)
qed simp

lemma tm_split_code[code]: "tm_split pos Y m =
  (if pos then (tm_filter (\<lambda>k. k \<notin> Y) m, tm_filter (\<lambda>k. k \<in> Y) m)
   else if finite Y then let D = fold (tm_restrict1 m) (csl Y) tm_empty in (D, tm_without D m)
   else Code.abort (STR ''tm_split: infinite'') (\<lambda>_. tm_split pos Y m))"
proof -
  have "fold (tm_restrict1 m) (csl Y) tm_empty = tm_filter (\<lambda>k. k \<in> Y) m" if "finite Y"
    by (rule tm_eqI) (simp add: tm_get_fold_restrict1 tm_get_sets set_csl_ed[OF that])
  moreover have "tm_filter (\<lambda>k. k \<notin> Y) m = tm_without (tm_filter (\<lambda>k. k \<in> Y) m) m"
    by (rule tm_eqI) (simp add: tm_without_def tm_get_sets)
  ultimately show ?thesis by (cases pos; cases "finite Y") (simp_all add: tm_split_def Let_def)
qed

(*<*)
end
(*>*)
