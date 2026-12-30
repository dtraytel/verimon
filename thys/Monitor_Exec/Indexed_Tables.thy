(*<*)
theory Indexed_Tables
  imports Efficient_Index Table_Sizes Agg_Summary
begin
(*>*)



section \<open>Tables with indices\<close>

text \<open>A clustering of a table maps a key to the tuples that have this key, where a key is a partial
  function of the tuple.  An index is the clustering by the projection to some columns (@{const
  eidx}).  The other keys are what an operator computes from a tuple: the match of a predicate's
  arguments, a selection, an assignment, and the projection of an existential quantifier.  The keys
  that occur are then the operator's result, and a clustering can keep them as a table of its own,
  the derived table, which again has clusterings.\<close>

type_synonym eindex = "utable tupmap"

definition icluster :: "(event_data tuple \<Rightarrow> event_data tuple option) \<Rightarrow> utable \<Rightarrow> eindex" where
  "icluster f T = tm_of (cluster f T)"

definition obucket :: "utable option \<Rightarrow> utable" where
  "obucket e = (case e of None \<Rightarrow> {} | Some B \<Rightarrow> B)"

definition ibucket :: "eindex \<Rightarrow> event_data tuple \<Rightarrow> utable" where
  "ibucket m k = obucket (tm_get m k)"

lemma obucket_simps[simp]: "obucket None = {}" "obucket (Some B) = B"
  by (simp_all add: obucket_def)

lemma ibucket_icluster: "ibucket (icluster f T) k = {y \<in> T. f y = Some k}"
  by (auto simp: ibucket_def obucket_def icluster_def tm_get_of lookup_cluster image_iff eq_commute)

lemma tm_get_icluster: "tm_get (icluster f T) k =
    (if ibucket (icluster f T) k = {} then None else Some (ibucket (icluster f T) k))"
  by (auto simp: ibucket_def obucket_def icluster_def tm_get_of lookup_cluster image_iff eq_commute)

definition ienter :: "event_data tuple \<Rightarrow> event_data tuple \<Rightarrow> eindex \<Rightarrow> utable option \<times> eindex" where
  "ienter x k m = tm_alter (\<lambda>e. Some (Set.insert x (obucket e))) k m"

lemma ienter: "ienter x k m = (tm_get m k, tm_update k (Set.insert x (ibucket m k)) m)"
  by (simp add: ienter_def tm_alter ibucket_def)

lemma icluster_code[code]: "icluster f T = (if finite T then fold (\<lambda>x m. case f x of None \<Rightarrow> m
     | Some k \<Rightarrow> snd (ienter x k m)) (csl T) tm_empty
   else Code.abort (STR ''icluster: infinite set'') (\<lambda>_. icluster f T))"
proof -
  have F: "tm_get (fold (\<lambda>x m. case f x of None \<Rightarrow> m | Some k \<Rightarrow> snd (ienter x k m)) xs m) k =
      (let B = {x \<in> set xs. f x = Some k} in if B = {} then tm_get m k else Some (ibucket m k \<union> B))" for xs m k
  proof (induct xs arbitrary: m)
    case (Cons x xs)
    show ?case
    proof (cases "f x = Some k")
      case True
      then have "{y \<in> set (x # xs). f y = Some k} = Set.insert x {y \<in> set xs. f y = Some k}" by auto
      then show ?thesis using True by (auto simp: Cons Let_def ienter ibucket_def)
    next
      case False
      then have "{y \<in> set (x # xs). f y = Some k} = {y \<in> set xs. f y = Some k}" by auto
      then show ?thesis using False by (cases "f x") (auto simp: Cons Let_def ienter ibucket_def)
    qed
  qed simp
  show ?thesis
    by (cases "finite T") (auto intro!: tm_eqI simp: F tm_get_icluster ibucket_icluster set_csl_ed Let_def ibucket_def[of tm_empty])
qed

datatype tkey = KProj "bool list" | KMatch "Formula.trm list" cols
  | KSel "Formula.trm \<times> bool \<times> mconstraint \<times> Formula.trm" | KAssign nat Formula.trm | KTail
  | KAgg eaggp

text \<open>An aggregation is treated like such a key, too: its derived table is its result, and in place
  of an index it has the groups' summaries.  No tuple has it as a key.\<close>

fun kapp :: "tkey \<Rightarrow> event_data tuple \<Rightarrow> event_data tuple option" where
  "kapp (KProj msk) x = Some (eproj msk x)"
| "kapp (KMatch tms cs) x = map_option (\<lambda>f. map (\<lambda>c. the (f c)) cs) (umatch tms x)"
| "kapp (KSel c) x = (if ueval_constraint c x then Some x else None)"
| "kapp (KAssign p t) x = Some (uassign1 p t x)"
| "kapp KTail x = Some (tl x)"
| "kapp (KAgg p) x = None"

definition kimg :: "tkey \<Rightarrow> utable \<Rightarrow> utable" where
  "kimg f T = (case f of KAgg p \<Rightarrow> uagg p T | _ \<Rightarrow> Option.these (kapp f ` T))"

definition is_agg :: "tkey \<Rightarrow> bool" where
  "is_agg f = (case f of KAgg _ \<Rightarrow> True | _ \<Rightarrow> False)"

lemma is_agg_simps[simp]: "is_agg (KAgg p)" "\<not> is_agg (KProj msk)" "\<not> is_agg (KMatch tms cs)"
  "\<not> is_agg (KSel c)" "\<not> is_agg (KAssign n t)" "\<not> is_agg KTail"
  by (simp_all add: is_agg_def)

lemma kimg_iff: "\<not> is_agg f \<Longrightarrow> y \<in> kimg f T \<longleftrightarrow> (\<exists>x \<in> T. kapp f x = Some y)"
proof -
  assume "\<not> is_agg f"
  then have "kimg f T = Option.these (kapp f ` T)" by (cases f) (simp_all add: kimg_def)
  then show ?thesis by (force simp: in_these_eq image_iff)
qed

lemma kimg_simps[simp, code]:
  "kimg (KProj msk) T = eproj msk ` T"
  "kimg (KMatch tms cs) T = umatch_table tms cs T"
  "kimg (KSel c) T = Set.filter (ueval_constraint c) T"
  "kimg (KAssign p t) T = uassign p t T"
  "kimg KTail T = tl ` T"
  "kimg (KAgg ag) T = uagg ag T"
proof -
  show "kimg (KMatch tms cs) T = umatch_table tms cs T" by (simp add: kimg_def umatch_table_def)
  show "kimg (KSel c) T = Set.filter (ueval_constraint c) T" by (auto simp: kimg_iff split: if_splits)
qed (auto simp: kimg_iff uassign_def, simp_all add: kimg_def)

lemma keys_icluster_kapp[simp]: "\<not> is_agg f \<Longrightarrow> tm_keys (icluster (kapp f) T) = kimg f T"
  by (auto simp: tm_get_icluster ibucket_icluster kimg_iff split: if_splits)

text \<open>Clusterings and derived tables change cost, not results.  A request names a key and, where
  the derived table is wanted, the requests for that table.\<close>

datatype kstate = KIdx eindex | KSums nat asums

fun kst :: "tkey \<Rightarrow> utable \<Rightarrow> kstate" where
  "kst (KAgg p) T = (case astate p T of (n, m) \<Rightarrow> KSums n m)"
| "kst f T = KIdx (icluster (kapp f) T)"

text \<open>The derived table of a state.  For an aggregation it is the result unless there are tuples
  that the summaries do not represent (@{text kvalid}).\<close>

fun kres :: "tkey \<Rightarrow> kstate \<Rightarrow> utable" where
  "kres (KAgg p) (KSums n m) = ares p m"
| "kres f (KIdx m) = tm_keys m"
| "kres f _ = {}"

fun kvalid :: "kstate \<Rightarrow> bool" where
  "kvalid (KIdx m) = True"
| "kvalid (KSums n m) = (n = 0)"

lemma kst_idx: "\<not> is_agg f \<Longrightarrow> kst f T = KIdx (icluster (kapp f) T)"
  by (cases f) simp_all

lemma kres_kst: "kvalid (kst f T) \<Longrightarrow> kres f (kst f T) = kimg f T"
proof (cases "is_agg f")
  case True
  then obtain p where f: "f = KAgg p" by (cases f) simp_all
  assume "kvalid (kst f T)"
  then show ?thesis using ares_uagg[of p T] by (cases "astate p T") (simp add: f)
qed (cases f; simp)

lemma finite_kres: "finite T \<Longrightarrow> finite (kres f (kst f T))"
proof (cases "is_agg f")
  case True
  then obtain p where f: "f = KAgg p" by (cases f) simp_all
  assume "finite T"
  then show ?thesis using finite_ares[of T p] by (cases "astate p T") (simp add: f)
next
  case False
  assume "finite T"
  moreover have "kimg f T \<subseteq> (\<lambda>x. the (kapp f x)) ` T" by (force simp: kimg_iff[OF False])
  ultimately show ?thesis using False by (cases f) (auto simp: finite_subset)
qed

datatype itb = ITab (tset: utable) (tcls: "icl list")
  and icl = ICl tkey kstate "itb option"

datatype ireq = IReq tkey "ireq list option"

function clu :: "utable \<Rightarrow> ireq \<Rightarrow> icl" where
  "clu T (IReq f q) = (let m = kst f T in
     ICl f m (map_option (\<lambda>q. let K = kres f m in ITab K (map (clu K) q)) q))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(_, r). size r)") (auto simp: less_Suc_eq_le intro!: le_SucI size_list_estimation')

declare clu.simps[simp del]

text \<open>The invariant: every clustering is the one that its request asks for.\<close>

definition iok :: "itb \<Rightarrow> bool" where
  "iok A \<longleftrightarrow> (\<exists>rq. tcls A = map (clu (tset A)) rq)"

typedef itable = "{A. iok A}" morphisms Rep_itable Abs_itable
  by (rule exI[of _ "ITab {} []"]) (simp add: iok_def)

setup_lifting type_definition_itable

lift_definition itab :: "utable \<Rightarrow> itable" is "\<lambda>T. ITab T []" by (simp add: iok_def)

lift_definition iset :: "itable \<Rightarrow> utable" is tset .

lift_definition ibare :: "itable \<Rightarrow> bool" is "\<lambda>A. tcls A = []" .

lemma iset_itab[simp]: "iset (itab T) = T"
  by transfer simp

subsection \<open>Reading\<close>

fun cfind :: "tkey \<Rightarrow> icl list \<Rightarrow> (kstate \<times> itb option) option" where
  "cfind f [] = None"
| "cfind f (ICl g m B # V) = (if g = f then Some (m, B) else cfind f V)"

lemma cfind_clu: "cfind f (map (clu T) rq) = Some (m, B) \<Longrightarrow> \<exists>q. clu T (IReq f q) = ICl f m B"
proof (induct rq)
  case (Cons r rq)
  then show ?case by (cases r) (auto simp: clu.simps Let_def split: if_splits)
qed simp

lift_definition iclu :: "itable \<Rightarrow> tkey \<Rightarrow> eindex option" is
  "\<lambda>A f. case cfind f (tcls A) of Some (KIdx m, _) \<Rightarrow> Some m | _ \<Rightarrow> None" .

lemma iclu_cluster: "iclu A f = Some m \<Longrightarrow> m = icluster (kapp f) (iset A)"
  subgoal premises prems
  proof -
    have "m = icluster (kapp f) (tset B)"
      if "iok B" "(case cfind f (tcls B) of Some (KIdx m, _) \<Rightarrow> Some m | _ \<Rightarrow> None) = Some m" for B
      using that by (cases f)
        (auto simp: iok_def clu.simps Let_def dest!: cfind_clu split: option.splits kstate.splits prod.splits)
    from this[OF Rep_itable[simplified], of A] prems show ?thesis by (simp add: iclu.rep_eq iset.rep_eq)
  qed
  done

lemma iclu_not_agg: "iclu A f = Some m \<Longrightarrow> \<not> is_agg f"
  subgoal premises prems
  proof -
    have "\<not> is_agg f"
      if "iok B" "(case cfind f (tcls B) of Some (KIdx m, _) \<Rightarrow> Some m | _ \<Rightarrow> None) = Some m" for B
      using that by (cases f)
        (auto simp: iok_def clu.simps Let_def dest!: cfind_clu split: option.splits kstate.splits prod.splits)
    from this[OF Rep_itable[simplified], of A] prems show ?thesis by (simp add: iclu.rep_eq)
  qed
  done

text \<open>The table of the keys: the derived table if there is one.\<close>

definition tview :: "tkey \<Rightarrow> itb \<Rightarrow> itb" where
  "tview f A = (case cfind f (tcls A) of Some (m, Some B) \<Rightarrow> if kvalid m then B else ITab (kimg f (tset A)) []
     | _ \<Rightarrow> ITab (kimg f (tset A)) [])"

lemma tview_ok:
  assumes "iok A"
  shows "iok (tview f A)" "tset (tview f A) = kimg f (tset A)"
  using assms by (auto simp: tview_def iok_def clu.simps Let_def kres_kst simp del: map_map
      dest!: cfind_clu split: option.split) blast+

lift_definition iview :: "tkey \<Rightarrow> itable \<Rightarrow> itable" is tview by (rule tview_ok)

lift_definition iderived :: "tkey \<Rightarrow> itable \<Rightarrow> bool" is
  "\<lambda>f A. case cfind f (tcls A) of Some (m, Some _) \<Rightarrow> kvalid m | _ \<Rightarrow> False" .

lemma iset_iview[simp]: "iset (iview f A) = kimg f (iset A)"
  by transfer (rule tview_ok)

subsection \<open>Requests\<close>

text \<open>Requests for one table are merged, so that every key occurs once.\<close>

definition req_list :: "ireq list option \<Rightarrow> ireq list" where
  "req_list rq = (case rq of None \<Rightarrow> [] | Some q \<Rightarrow> q)"

function req_ins :: "ireq \<Rightarrow> ireq list \<Rightarrow> ireq list" where
  "req_ins r [] = [r]"
| "req_ins (IReq f q) (IReq g p # rq) = (if g \<noteq> f then IReq g p # req_ins (IReq f q) rq
     else IReq g (case q of None \<Rightarrow> p | Some q \<Rightarrow> Some (fold req_ins q (req_list p))) # rq)"
  by pat_completeness auto
termination
  by (relation "measures [\<lambda>(r, _). size r, \<lambda>(_, rq). length rq]")
    (auto simp: less_Suc_eq_le not_less intro!: le_SucI size_list_estimation')

text \<open>A table gets exactly the clusterings that are asked for (@{text iensure}), or it gets them in
  addition to those that it has (@{text iextend}).  Those that it has already are kept, the others are
  built.\<close>

function cfit :: "utable \<Rightarrow> icl list \<Rightarrow> ireq \<Rightarrow> icl" where
  "cfit T V (IReq f q) = (case cfind f V of
     None \<Rightarrow> clu T (IReq f q)
   | Some (m, B) \<Rightarrow> ICl f m (map_option (\<lambda>q.
       let (K, W) = (case B of None \<Rightarrow> (kres f m, []) | Some B \<Rightarrow> (tset B, tcls B))
       in ITab K (map (cfit K W) q)) q))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(_, _, r). size r)") (auto simp: less_Suc_eq_le intro!: le_SucI size_list_estimation')

declare cfit.simps[simp del]

lemma cfit_clu: "cfit T (map (clu T) rq) = clu T"
proof (rule ext)
  show "cfit T (map (clu T) rq) r = clu T r" for r
  proof (induct r arbitrary: T rq)
    case (IReq f q)
    let ?m = "kst f T"
    show ?case
    proof (cases "cfind f (map (clu T) rq)")
      case (Some mB)
      then obtain m B p where mB: "mB = (m, B)" and c: "clu T (IReq f p) = ICl f m B"
        by (metis cfind_clu surj_pair)
      have m: "m = ?m" and B: "B = map_option (\<lambda>q. ITab (kres f ?m) (map (clu (kres f ?m)) q)) p"
        using c by (auto simp: clu.simps Let_def)
      show ?thesis
      proof (cases q)
        case None
        then show ?thesis by (simp add: cfit.simps clu.simps Some mB m)
      next
        case q: (Some q')
        have IH: "cfit K (map (clu K) p) x = clu K x" if "x \<in> set q'" for p K x
          using IReq that q by simp
        show ?thesis
          by (cases p) (simp_all add: cfit.simps clu.simps Some mB m B q Let_def IH IH[where p = "[]", simplified])
      qed
    qed (simp add: cfit.simps)
  qed
qed

lift_definition iensure :: "ireq list \<Rightarrow> itable \<Rightarrow> itable" is
  "\<lambda>rq A. ITab (tset A) (map (cfit (tset A) (tcls A)) rq)"
  by (auto simp: iok_def cfit_clu)

lemma iset_iensure[simp]: "iset (iensure rq A) = iset A"
  by transfer simp

fun itb_reqs :: "itb \<Rightarrow> ireq list" and icl_req :: "icl \<Rightarrow> ireq" where
  "itb_reqs (ITab T V) = map icl_req V"
| "icl_req (ICl f m B) = IReq f (map_option itb_reqs B)"

lift_definition ireqs :: "itable \<Rightarrow> ireq list" is itb_reqs .

definition iextend :: "ireq list \<Rightarrow> itable \<Rightarrow> itable" where
  "iextend rq A = (if rq = [] then A else iensure (fold req_ins rq (ireqs A)) A)"

lemma iset_iextend[simp]: "iset (iextend rq A) = iset A"
  by (simp add: iextend_def)

subsection \<open>Updates\<close>

text \<open>A tuple that enters or leaves the table changes one entry of each clustering, or one group's
  summary.  The derived table changes if a key appears or disappears, or if the group's value changes.
  Its changes update its own clusterings.\<close>

fun kstep :: "tkey \<Rightarrow> change \<Rightarrow> kstate \<Rightarrow> kstate \<times> change list" where
  "kstep f (x, b) (KIdx m) = (case kapp f x of
     None \<Rightarrow> (KIdx m, [])
   | Some k \<Rightarrow> (let B = ibucket m k in
       if b then (KIdx (tm_update k (Set.insert x B) m), if Set.is_empty B then [(k, True)] else [])
       else (let B = Set.remove x B in
         if Set.is_empty B then (KIdx (tm_delete k m), [(k, False)]) else (KIdx (tm_update k B m), []))))"
| "kstep f c (KSums n m) = (case f of KAgg p \<Rightarrow> (case astep p c (n, m) of ((n, m), ds) \<Rightarrow> (KSums n m, ds)) | _ \<Rightarrow> (KSums n m, []))"

text \<open>The code looks an entering tuple's entry up and changes it in one descent.\<close>

lemma kstep_code[code]:
  "kstep f (x, b) (KIdx m) = (case kapp f x of
     None \<Rightarrow> (KIdx m, [])
   | Some k \<Rightarrow>
       if b then (case ienter x k m of (e, m) \<Rightarrow> (KIdx m, if Set.is_empty (obucket e) then [(k, True)] else []))
       else (let B = Set.remove x (ibucket m k) in
         if Set.is_empty B then (KIdx (tm_delete k m), [(k, False)]) else (KIdx (tm_update k B m), [])))"
  "kstep f c (KSums n l) = (case f of KAgg p \<Rightarrow> (case astep p c (n, l) of ((n, l), ds) \<Rightarrow> (KSums n l, ds)) | _ \<Rightarrow> (KSums n l, []))"
  by (simp_all add: ienter ibucket_def split: option.split)

fun tupd :: "change list \<Rightarrow> itb \<Rightarrow> itb" and clu_upd :: "change list \<Rightarrow> icl \<Rightarrow> icl" where
  "tupd cs (ITab T V) = ITab (chgs cs T) (map (clu_upd cs) V)"
| "clu_upd cs (ICl f m B) = (let (m, ds) = crun (kstep f) cs m in ICl f m (map_option (tupd ds) B))"

lemma remove_Diff: "Set.remove x A = A - {x}"
  by auto

lemma follows_kstep: "follows (kstep f) (kst f) (\<lambda>T. kres f (kst f T))"
proof (cases "is_agg f")
  case True
  then obtain p where f: "f = KAgg p" by (cases f) simp_all
  show ?thesis
  proof (rule followsI)
    fix T :: utable and x b
    assume "finite T" "(x \<in> T) = (\<not> b)"
    then obtain ds where "astep p (x, b) (astate p T) = (astate p (chg (x, b) T), ds)"
      "exact ds (ares p (snd (astate p T)))"
      "chgs ds (ares p (snd (astate p T))) = ares p (snd (astate p (chg (x, b) T)))"
      using follows_astep[of p] unfolding follows_def by blast
    then show "\<exists>ds. kstep f (x, b) (kst f T) = (kst f (chg (x, b) T), ds) \<and>
        exact ds (kres f (kst f T)) \<and> chgs ds (kres f (kst f T)) = kres f (kst f (chg (x, b) T))"
      by (cases "astate p T"; cases "astate p (chg (x, b) T)") (simp add: f del: chg.simps)
  qed
next
  case False
  show ?thesis
  proof (rule followsI)
    fix T :: utable and x b
    assume b: "(x \<in> T) = (\<not> b)"
    let ?c = "\<lambda>T. icluster (kapp f) T"
    note l = tm_get_icluster[of "kapp f"]
    have k: "kimg f X = {k. ibucket (?c X) k \<noteq> {}}" for X
      by (auto simp: ibucket_icluster kimg_iff[OF False])
    show "\<exists>ds. kstep f (x, b) (kst f T) = (kst f (chg (x, b) T), ds) \<and>
        exact ds (kres f (kst f T)) \<and> chgs ds (kres f (kst f T)) = kres f (kst f (chg (x, b) T))"
    proof (cases "kapp f x")
      case None
      then have "ibucket (?c (chg (x, b) T)) k = ibucket (?c T) k" for k by (auto simp: ibucket_icluster)
      then have "?c (chg (x, b) T) = ?c T" by (intro tm_eqI) (simp add: l)
      then show ?thesis using None by (simp add: kst_idx[OF False] del: chg.simps)
    next
      case (Some k)
      let ?B = "ibucket (?c T) k" and ?B' = "ibucket (?c (chg (x, b) T)) k"
      have B: "?B' = chg (x, b) ?B" "(x \<in> ?B) = (\<not> b)" using Some b by (auto simp: ibucket_icluster)
      have o: "h \<noteq> k \<Longrightarrow> ibucket (?c (chg (x, b) T)) h = ibucket (?c T) h" for h
        using Some by (auto simp: ibucket_icluster)
      have c: "?c (chg (x, b) T) = (if ?B' = {} then tm_delete k (?c T) else tm_update k ?B' (?c T))"
        by (rule tm_eqI) (auto simp: l o simp del: chg.simps)
      have i: "kimg f (chg (x, b) T) = (if ?B' = {} then kimg f T - {k} else Set.insert k (kimg f T))"
        unfolding k by (rule set_eqI, case_tac "xa = k") (simp_all add: o del: chg.simps)
      have m: "k \<in> kimg f T \<longleftrightarrow> ?B \<noteq> {}" by (simp add: k)
      have r: "kst f X = KIdx (?c X)" "kres f (kst f X) = kimg f X" for X by (simp_all add: kst_idx[OF False] False kres_kst)
      show ?thesis
      proof (cases b)
        case True
        then have B': "?B' = Set.insert x ?B" using B(1) by simp
        have "kstep f (x, b) (kst f T) = (kst f (chg (x, b) T), if ?B = {} then [(k, True)] else [])"
          using Some True c[unfolded B'] by (simp add: r(1) Set.is_empty_iff del: chg.simps)
        then show ?thesis using i m B' unfolding r(2) by (simp add: insert_absorb del: chg.simps) (simp add: insert_absorb)
      next
        case False
        then have B': "?B' = ?B - {x}" and "?B \<noteq> {}" using B by auto
        have "kstep f (x, b) (kst f T) = (kst f (chg (x, b) T), if ?B - {x} = {} then [(k, False)] else [])"
          using Some False c[unfolded B'] by (simp add: r(1) Set.is_empty_iff remove_Diff Let_def del: chg.simps)
        moreover have "k \<in> kimg f T" using m \<open>?B \<noteq> {}\<close> by simp
        ultimately show ?thesis using i unfolding r(2) B' by (cases "?B - {x} = {}") (simp_all add: insert_absorb del: chg.simps, simp_all)
      qed
    qed
  qed
qed

theorem clu_upd_clu: "finite T \<Longrightarrow> exact cs T \<Longrightarrow> clu_upd cs (clu T r) = clu (chgs cs T) r"
proof (induct r arbitrary: cs T)
  case (IReq f q)
  let ?K = "\<lambda>T. kres f (kst f T)"
  obtain ds where ds: "crun (kstep f) cs (kst f T) = (kst f (chgs cs T), ds)" "exact ds (?K T)" "chgs ds (?K T) = ?K (chgs cs T)"
    using crun_follows[OF follows_kstep IReq(2,3)] by blast
  have "finite (?K T)" by (rule finite_kres[OF IReq(2)])
  then show ?case
    using IReq(1)[OF _ _ _ ds(2)] ds by (auto simp: clu.simps Let_def option.map_comp intro!: option.map_cong0)
qed

lemma upd_Nil: "tupd [] A = A" "clu_upd [] C = C"
proof (induct A and C)
  case (ITab T V)
  then show ?case by (simp add: map_idI)
next
  case (ICl f m B)
  then show ?case by (cases B) simp_all
qed

text \<open>Only an aggregation needs to know which of the tuples that enter were in the table already, or which
  of those that leave were not (@{const exact}).  For the other clusterings, the look-ups in the table are
  saved: their update is right for any list of changes.\<close>

fun tab_agg :: "itb \<Rightarrow> bool" and clu_agg :: "icl \<Rightarrow> bool" where
  "tab_agg (ITab T V) = list_ex clu_agg V"
| "clu_agg (ICl f m B) = (is_agg f \<or> (case B of None \<Rightarrow> False | Some B \<Rightarrow> tab_agg B))"

lemma clu_upd_member:
  assumes "\<not> clu_agg (clu T r)" "x \<in> T"
  shows "clu_upd [(x, True)] (clu T r) = clu T r"
proof (cases r)
  case (IReq f q)
  have f: "\<not> is_agg f" using assms(1) by (simp add: IReq clu.simps Let_def)
  let ?c = "icluster (kapp f) T"
  note l = tm_get_icluster[of "kapp f" T]
  have "tm_update k (Set.insert x (ibucket ?c k)) ?c = ?c" "ibucket ?c k \<noteq> {}" if "kapp f x = Some k" for k
  proof -
    have x: "x \<in> ibucket ?c k" using assms(2) that by (simp add: ibucket_icluster)
    then show "ibucket ?c k \<noteq> {}" by blast
    with x show "tm_update k (Set.insert x (ibucket ?c k)) ?c = ?c"
      by (intro tm_eqI) (auto simp: l insert_absorb)
  qed
  then have "kstep f (x, True) (KIdx ?c) = (KIdx ?c, [])"
    by (auto simp: Let_def Set.is_empty_iff split: option.split)
  then show ?thesis
    by (cases q) (simp_all add: IReq clu.simps Let_def kst_idx[OF f] upd_Nil del: kstep.simps)
qed

lemma clu_upd_no_member:
  "\<not> clu_agg (clu T r) \<Longrightarrow> x \<notin> T \<Longrightarrow> clu_upd [(x, False)] (clu T r) = clu T r"
proof (induct r arbitrary: x T)
  case (IReq f q)
  have f: "\<not> is_agg f" using IReq(2) by (simp add: clu.simps Let_def)
  let ?c = "icluster (kapp f) T"
  have b: "ibucket ?c k - {x} = ibucket ?c k" "ibucket ?c k \<subseteq> {x} \<longleftrightarrow> ibucket ?c k = {}" for k
    using IReq(3) by (auto simp: ibucket_icluster)
  note l = tm_get_icluster[of "kapp f" T]
  have "tm_update k (ibucket ?c k) ?c = ?c" if "ibucket ?c k \<noteq> {}" for k
    using that by (intro tm_eqI) (auto simp: l)
  moreover have "tm_delete k ?c = ?c" if "ibucket ?c k = {}" for k
    using that by (intro tm_eqI) (auto simp: l)
  ultimately have s: "kstep f (x, False) (KIdx ?c) = (KIdx ?c, case kapp f x of None \<Rightarrow> []
      | Some k \<Rightarrow> if ibucket ?c k = {} then [(k, False)] else [])"
    by (simp add: b remove_Diff Let_def Set.is_empty_iff split: option.split)
  have "tupd [(k, False)] (ITab (kres f (KIdx ?c)) (map (clu (kres f (KIdx ?c))) p)) = ITab (kres f (KIdx ?c)) (map (clu (kres f (KIdx ?c))) p)"
    if "ibucket ?c k = {}" "q = Some p" for k p
  proof -
    have k: "k \<notin> kres f (KIdx ?c)" using f that(1) l[of k] by (cases f) (simp_all del: keys_icluster_kapp)
    moreover have "\<not> clu_agg (clu (kres f (KIdx ?c)) r)" if "r \<in> set p" for r
      using IReq(2) \<open>q = Some p\<close> that by (auto simp: clu.simps Let_def kst_idx[OF f] list_ex_iff)
    ultimately show ?thesis using IReq(1)[of p] \<open>q = Some p\<close> by simp
  qed
  then show ?case using s
    by (cases q) (auto simp: clu.simps Let_def kst_idx[OF f] upd_Nil simp del: kstep.simps split: option.split)
qed

lemma clu_agg_clu: "clu_agg (clu T r) = clu_agg (clu T' r)"
proof (induct r arbitrary: T T')
  case (IReq f q)
  show ?case
  proof (cases q)
    case (Some p)
    have "(\<exists>r \<in> set p. clu_agg (clu K r)) = (\<exists>r \<in> set p. clu_agg (clu K' r))" for K K'
      by (intro bex_cong refl IReq) (simp_all add: Some)
    from this[of "kres f (kst f T)" "kres f (kst f T')"] show ?thesis
      by (simp add: Some clu.simps Let_def list_ex_iff)
  qed (simp add: clu.simps Let_def)
qed

lemma crun_append: "crun s (cs @ ds) m = (case crun s cs m of (m, es) \<Rightarrow> case crun s ds m of (m, fs) \<Rightarrow> (m, es @ fs))"
  by (induct cs arbitrary: m) (simp_all split: prod.split)

lemma upd_append: "tupd (cs @ ds) A = tupd ds (tupd cs A)" "clu_upd (cs @ ds) C = clu_upd ds (clu_upd cs C)"
proof (induct A and C arbitrary: cs ds and cs ds)
  case (ICl f m B)
  then show ?case by (cases B) (simp_all add: crun_append split: prod.split)
qed simp_all

lemma clu_upd_changes:
  assumes "finite T" "\<not> clu_agg (clu T r)"
  shows "clu_upd cs (clu T r) = clu (chgs cs T) r"
  using assms
proof (induct cs arbitrary: T)
  case (Cons c cs)
  obtain x b where c: "c = (x, b)" by fastforce
  have "clu_upd [c] (clu T r) = clu (chg c T) r"
    using clu_upd_clu[OF Cons(2), of "[c]" r] clu_upd_member[OF Cons(3), of x] clu_upd_no_member[OF Cons(3), of x]
    by (cases "(x \<in> T) = b"; cases b) (simp_all add: c insert_absorb)
  moreover have "finite (chg c T)" using Cons(2) by (simp add: c)
  moreover have "\<not> clu_agg (clu (chg c T) r)" using Cons(3) clu_agg_clu[of T r] by blast
  ultimately show ?case using Cons(1)[of "chg c T"] upd_append(2)[of "[c]" cs] by simp
qed (simp add: upd_Nil)

lemma chgs_all: "chgs (map (\<lambda>x. (x, True)) xs) T = T \<union> set xs" "chgs (map (\<lambda>x. (x, False)) xs) T = T - set xs"
  by (induct xs arbitrary: T) auto

lemma map_clu_upd: "finite T \<Longrightarrow> exact cs T \<or> \<not> tab_agg (ITab T (map (clu T) rq)) \<Longrightarrow>
    map (clu_upd cs) (map (clu T) rq) = map (clu (chgs cs T)) rq"
  by (auto simp: clu_upd_clu clu_upd_changes list_ex_iff)

text \<open>The clusterings of an infinite table, which does not occur, are dropped.\<close>

fun tins :: "event_data tuple \<Rightarrow> itb \<Rightarrow> itb" where
  "tins x (ITab T V) = (if V = [] \<or> infinite T then ITab (Set.insert x T) []
     else if tab_agg (ITab T V) \<and> x \<in> T then ITab T V else tupd [(x, True)] (ITab T V))"

fun tdel :: "event_data tuple \<Rightarrow> itb \<Rightarrow> itb" where
  "tdel x (ITab T V) = (if V = [] \<or> infinite T then ITab (Set.remove x T) []
     else if tab_agg (ITab T V) \<and> x \<notin> T then ITab T V else tupd [(x, False)] (ITab T V))"

fun tadd :: "utable \<Rightarrow> itb \<Rightarrow> itb" where
  "tadd X (ITab T V) = ITab (T \<union> X) (if V = [] \<or> infinite T \<or> infinite X then []
     else let cs = map (\<lambda>x. (x, True)) (csl (if tab_agg (ITab T V) then X - T else X)) in map (clu_upd cs) V)"

fun tsub :: "utable \<Rightarrow> itb \<Rightarrow> itb" where
  "tsub D (ITab T V) = (if V = [] then ITab (T - D) []
     else let D = (if tab_agg (ITab T V) \<or> infinite T \<or> infinite D then D \<inter> T else D) in
       if Set.is_empty D then ITab T V else ITab (T - D) (if infinite T then []
         else let cs = map (\<lambda>x. (x, False)) (csl D) in map (clu_upd cs) V))"

lemma exact_csl:
  "finite X \<Longrightarrow> exact (map (\<lambda>x. (x, True)) (csl (X - T))) T"
  "finite T \<Longrightarrow> exact (map (\<lambda>x. (x, False)) (csl (X \<inter> T))) T"
  using exact_ins[OF distinct_csl_edl, of "X - T" T] exact_del[OF distinct_csl_edl, of "X \<inter> T" T]
  by (auto simp: set_csl_ed)

lemma tupd_eqs:
  "tins x (ITab T (map (clu T) rq)) = ITab (Set.insert x T) (map (clu (Set.insert x T)) (if finite T then rq else []))"
  "tdel x (ITab T (map (clu T) rq)) = ITab (T - {x}) (map (clu (T - {x})) (if finite T then rq else []))"
  "tadd X (ITab T (map (clu T) rq)) = ITab (T \<union> X) (map (clu (T \<union> X)) (if finite T \<and> finite X then rq else []))"
  "tsub D (ITab T (map (clu T) rq)) = ITab (T - D) (map (clu (T - D)) (if finite T \<or> D \<inter> T = {} then rq else []))"
  subgoal using map_clu_upd[of T "[(x, True)]" rq] by (auto simp: insert_absorb simp del: map_map tab_agg.simps)
  subgoal using map_clu_upd[of T "[(x, False)]" rq] by (auto simp: remove_Diff simp del: map_map tab_agg.simps)
  subgoal using map_clu_upd[of T "map (\<lambda>x. (x, True)) (csl (X - T))" rq] map_clu_upd[of T "map (\<lambda>x. (x, True)) (csl X)" rq]
      exact_csl(1)[of X T]
    by (auto simp: Let_def chgs_all set_csl_ed simp del: map_map tab_agg.simps)
  subgoal using map_clu_upd[of T "map (\<lambda>x. (x, False)) (csl (D \<inter> T))" rq] map_clu_upd[of T "map (\<lambda>x. (x, False)) (csl D)" rq]
      exact_csl(2)[of T D]
    by (auto simp: Let_def chgs_all set_csl_ed Set.is_empty_iff Diff_triv Int_commute Diff_Int simp del: map_map tab_agg.simps)
  done

lemma iokE: "iok A \<Longrightarrow> (\<And>T rq. A = ITab T (map (clu T) rq) \<Longrightarrow> thesis) \<Longrightarrow> thesis"
  by (cases A) (auto simp: iok_def)

lemma iokI: "iok (ITab T (map (clu T) rq))"
  by (auto simp: iok_def)

lift_definition iins :: "event_data tuple \<Rightarrow> itable \<Rightarrow> itable" is tins
  by (erule iokE) (simp only: tupd_eqs iokI)

lift_definition idel :: "event_data tuple \<Rightarrow> itable \<Rightarrow> itable" is tdel
  by (erule iokE) (simp only: tupd_eqs iokI)

lift_definition iadd :: "utable \<Rightarrow> itable \<Rightarrow> itable" is tadd
  by (erule iokE) (simp only: tupd_eqs iokI)

lift_definition isub :: "utable \<Rightarrow> itable \<Rightarrow> itable" is tsub
  by (erule iokE) (simp only: tupd_eqs iokI)

lemma iset_iins[simp]: "iset (iins x A) = Set.insert x (iset A)"
  by transfer (erule iokE, simp only: tupd_eqs itb.sel)

lemma iset_idel[simp]: "iset (idel x A) = Set.remove x (iset A)"
  by transfer (erule iokE, simp only: tupd_eqs itb.sel remove_Diff)

lemma iset_iadd[simp]: "iset (iadd X A) = iset A \<union> X"
  by transfer (erule iokE, simp only: tupd_eqs itb.sel)

lemma iset_isub[simp]: "iset (isub D A) = iset A - D"
  by transfer (erule iokE, simp only: tupd_eqs itb.sel)

lemma isub_isub: "isub D2 (isub D1 A) = isub (D1 \<union> D2) A"
proof transfer
  fix D1 D2 A
  assume "iok A"
  then obtain T rq where A: "A = ITab T (map (clu T) rq)" by (rule iokE)
  have e: "T - D1 - D2 = T - (D1 \<union> D2)" by blast
  have "(if finite (T - D1) \<or> D2 \<inter> (T - D1) = {} then if finite T \<or> D1 \<inter> T = {} then rq else [] else []) =
      (if finite T \<or> (D1 \<union> D2) \<inter> T = {} then rq else [])"
    by (cases "D1 \<inter> T = {}") (auto simp: Diff_triv Int_commute Int_Un_distrib2)
  then show "tsub D2 (tsub D1 A) = tsub (D1 \<union> D2) A" by (simp only: A tupd_eqs e)
qed

lemma isub_empty[simp]: "isub {} A = A"
  by transfer (erule iokE, simp only: tupd_eqs, simp)

text \<open>The clusterings outlive a union or a difference that changes at most a sixteenth of the table.
  Their update then costs less than the scan of the table that they save a later join.  For a
  larger change they are dropped.  Without clusterings, nothing is compared.\<close>

definition iunion :: "itable \<Rightarrow> itable \<Rightarrow> itable" where
  "iunion A B = (if \<not> ibare A \<and> few 16 (\<lambda>n. room n (iset B)) (\<lambda>n. room n (iset A)) then iadd (iset B) A
     else if \<not> ibare B \<and> few 16 (\<lambda>n. room n (iset A)) (\<lambda>n. room n (iset B)) then iadd (iset A) B
     else itab (iset A \<union> iset B))"

definition ikeeps :: "itable \<Rightarrow> utable \<Rightarrow> bool" where
  "ikeeps A D \<longleftrightarrow> \<not> ibare A \<and> few 16 (\<lambda>n. room n D) (\<lambda>n. room n (iset A))"

definition iminus :: "itable \<Rightarrow> utable \<Rightarrow> itable" where
  "iminus A D = (if ikeeps A D then isub D A else itab (iset A - D))"

lemma iset_iunion[simp]: "iset (iunion A B) = iset A \<union> iset B"
  by (auto simp: iunion_def)

lemma iset_iminus[simp]: "iset (iminus A D) = iset A - D"
  by (simp add: iminus_def)

(*<*)
end
(*>*)
