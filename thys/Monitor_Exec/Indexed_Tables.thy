(*<*)
theory Indexed_Tables
  imports Efficient_Index Table_Sizes
begin
(*>*)



section \<open>Tables with indices\<close>

text \<open>A clustering of a table maps a key to the tuples that have this key, where a key is a partial
  function of the tuple.  An index is the clustering by the projection to some columns (@{const
  eidx}).  The other keys are what an operator computes from a tuple: the match of a predicate's
  arguments, a selection, an assignment, and the projection of an existential quantifier.  The keys
  that occur are then the operator's result, and a clustering can keep them as a table of its own,
  the derived table, which again has clusterings.\<close>

type_synonym eindex = "(event_data tuple, utable) mapping"

datatype tkey = KProj "bool list" | KMatch "Formula.trm list" cols
  | KSel "Formula.trm \<times> bool \<times> mconstraint \<times> Formula.trm" | KAssign nat Formula.trm | KTail

fun kapp :: "tkey \<Rightarrow> event_data tuple \<Rightarrow> event_data tuple option" where
  "kapp (KProj msk) x = Some (eproj msk x)"
| "kapp (KMatch tms cs) x = map_option (\<lambda>f. map (\<lambda>c. the (f c)) cs) (umatch tms x)"
| "kapp (KSel c) x = (if ueval_constraint c x then Some x else None)"
| "kapp (KAssign p t) x = Some (uassign1 p t x)"
| "kapp KTail x = Some (tl x)"

definition kimg :: "tkey \<Rightarrow> utable \<Rightarrow> utable" where
  "kimg f T = Option.these (kapp f ` T)"

lemma kimg_iff: "y \<in> kimg f T \<longleftrightarrow> (\<exists>x \<in> T. kapp f x = Some y)"
  by (force simp: kimg_def in_these_eq image_iff)

lemma kimg_simps[simp, code]:
  "kimg (KProj msk) T = eproj msk ` T"
  "kimg (KMatch tms cs) T = umatch_table tms cs T"
  "kimg (KSel c) T = Set.filter (ueval_constraint c) T"
  "kimg (KAssign p t) T = uassign p t T"
  "kimg KTail T = tl ` T"
proof -
  show "kimg (KMatch tms cs) T = umatch_table tms cs T" by (simp add: kimg_def umatch_table_def)
  show "kimg (KSel c) T = Set.filter (ueval_constraint c) T" by (auto simp: kimg_iff split: if_splits)
qed (auto simp: kimg_iff uassign_def)

lemma keys_cluster_kapp[simp]: "Mapping.keys (cluster (kapp f) T) = kimg f T"
  by (auto simp: Mapping.keys_dom_lookup lookup_cluster kimg_iff dom_def image_iff eq_commute
      split: if_splits)

lemma cluster_KProj: "cluster (kapp (KProj msk)) T = eidx msk T"
  unfolding eidx_def by (rule arg_cong2[of _ _ _ _ cluster]) auto

text \<open>Clusterings and derived tables change cost, not results.  A request names a key and, where
  the derived table is wanted, the requests for that table.\<close>

datatype itb = ITab (tset: utable) (tcls: "icl list")
  and icl = ICl tkey eindex "itb option"

datatype ireq = IReq tkey "ireq list option"

function clu :: "utable \<Rightarrow> ireq \<Rightarrow> icl" where
  "clu T (IReq f q) = (let m = cluster (kapp f) T in
     ICl f m (map_option (\<lambda>q. let K = Mapping.keys m in ITab K (map (clu K) q)) q))"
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

fun cfind :: "tkey \<Rightarrow> icl list \<Rightarrow> (eindex \<times> itb option) option" where
  "cfind f [] = None"
| "cfind f (ICl g m B # V) = (if g = f then Some (m, B) else cfind f V)"

lemma cfind_clu: "cfind f (map (clu T) rq) = Some (m, B) \<Longrightarrow> \<exists>q. clu T (IReq f q) = ICl f m B"
proof (induct rq)
  case (Cons r rq)
  then show ?case by (cases r) (auto simp: clu.simps Let_def split: if_splits)
qed simp

lift_definition iclu :: "itable \<Rightarrow> tkey \<Rightarrow> eindex option" is
  "\<lambda>A f. map_option fst (cfind f (tcls A))" .

lemma iclu_cluster: "iclu A f = Some m \<Longrightarrow> m = cluster (kapp f) (iset A)"
  by transfer (auto simp: iok_def clu.simps Let_def dest!: cfind_clu)

text \<open>The table of the keys: the derived table if there is one.\<close>

definition tview :: "tkey \<Rightarrow> itb \<Rightarrow> itb" where
  "tview f A = (case cfind f (tcls A) of Some (_, Some B) \<Rightarrow> B | _ \<Rightarrow> ITab (kimg f (tset A)) [])"

lemma tview_ok:
  assumes "iok A"
  shows "iok (tview f A)" "tset (tview f A) = kimg f (tset A)"
  using assms by (auto simp: tview_def iok_def clu.simps Let_def simp del: map_map
      dest!: cfind_clu split: option.split) blast+

lift_definition iview :: "tkey \<Rightarrow> itable \<Rightarrow> itable" is tview by (rule tview_ok)

lift_definition iderived :: "tkey \<Rightarrow> itable \<Rightarrow> bool" is
  "\<lambda>f A. case cfind f (tcls A) of Some (_, Some _) \<Rightarrow> True | _ \<Rightarrow> False" .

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
       let (K, W) = (case B of None \<Rightarrow> (Mapping.keys m, []) | Some B \<Rightarrow> (tset B, tcls B))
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
    let ?m = "cluster (kapp f) T"
    show ?case
    proof (cases "cfind f (map (clu T) rq)")
      case (Some mB)
      then obtain m B p where mB: "mB = (m, B)" and c: "clu T (IReq f p) = ICl f m B"
        by (metis cfind_clu surj_pair)
      have m: "m = ?m" and B: "B = map_option (\<lambda>q. ITab (kimg f T) (map (clu (kimg f T)) q)) p"
        using c by (simp_all add: clu.simps Let_def)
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

text \<open>A tuple that enters or leaves the table changes one entry of each clustering.  The derived
  table changes if a key appears or disappears.\<close>

fun tins :: "event_data tuple \<Rightarrow> itb \<Rightarrow> itb" and clu_ins :: "event_data tuple \<Rightarrow> icl \<Rightarrow> icl" where
  "tins x (ITab T V) = ITab (Set.insert x T) (map (clu_ins x) V)"
| "clu_ins x (ICl f m B) = (case kapp f x of
     None \<Rightarrow> ICl f m B
   | Some k \<Rightarrow> ICl f (Mapping.update k (Set.insert x (ebucket m k)) m) (map_option (tins k) B))"

fun tdel :: "event_data tuple \<Rightarrow> itb \<Rightarrow> itb" and clu_del :: "event_data tuple \<Rightarrow> icl \<Rightarrow> icl" where
  "tdel x (ITab T V) = ITab (Set.remove x T) (map (clu_del x) V)"
| "clu_del x (ICl f m B) = (case kapp f x of
     None \<Rightarrow> ICl f m B
   | Some k \<Rightarrow> (let b = Set.remove x (ebucket m k) in
       if Set.is_empty b then ICl f (Mapping.delete k m) (map_option (tdel k) B)
       else ICl f (Mapping.update k b m) B))"

lemma ebucket_cluster: "ebucket (cluster f T) k = {y \<in> T. f y = Some k}"
  by (auto simp: ebucket_def lookup_cluster image_iff eq_commute)

lemma cluster_insert: "cluster f (Set.insert x T) = (case f x of None \<Rightarrow> cluster f T
    | Some k \<Rightarrow> Mapping.update k (Set.insert x (ebucket (cluster f T) k)) (cluster f T))"
  by (rule mapping_eqI)
    (auto simp: lookup_cluster ebucket_cluster Mapping.lookup_update' image_iff split: option.split)

lemma cluster_remove: "cluster f (T - {x}) = (case f x of None \<Rightarrow> cluster f T
    | Some k \<Rightarrow> (let b = ebucket (cluster f T) k - {x} in
        if b = {} then Mapping.delete k (cluster f T) else Mapping.update k b (cluster f T)))"
proof (rule mapping_eqI)
  fix k
  have l: "Mapping.lookup (cluster f X) k =
      (if {y \<in> X. f y = Some k} = {} then None else Some {y \<in> X. f y = Some k})" for X
    by (auto simp: lookup_cluster image_iff eq_commute)
  have "f x \<noteq> Some k \<Longrightarrow> {y \<in> T - {x}. f y = Some k} = {y \<in> T. f y = Some k}"
    and "{y \<in> T - {x}. f y = Some k} = {y \<in> T. f y = Some k} - {x}" by auto
  then show "Mapping.lookup (cluster f (T - {x})) k = Mapping.lookup (case f x of None \<Rightarrow> cluster f T
    | Some k \<Rightarrow> (let b = ebucket (cluster f T) k - {x} in
        if b = {} then Mapping.delete k (cluster f T) else Mapping.update k b (cluster f T))) k"
    by (cases "f x"; cases "f x = Some k")
      (simp_all add: l ebucket_cluster Let_def Mapping.lookup_update' Mapping_lookup_delete
        del: Collect_empty_eq Diff_eq_empty_iff)
qed

lemma clu_ins_clu: "clu_ins x (clu T r) = clu (Set.insert x T) r"
proof (induct r arbitrary: x T)
  case (IReq f q)
  have "kimg f (Set.insert x T) = (case kapp f x of None \<Rightarrow> kimg f T | Some k \<Rightarrow> Set.insert k (kimg f T))"
    by (auto simp: kimg_iff split: option.split)
  then show ?case
    using IReq by (auto simp: clu.simps Let_def cluster_insert option.map_comp intro!: option.map_cong0
        split: option.split)
qed

lemma clu_del_clu: "clu_del x (clu T r) = clu (T - {x}) r"
proof (induct r arbitrary: x T)
  case (IReq f q)
  have k: "kimg f (T - {x}) = (case kapp f x of None \<Rightarrow> kimg f T
      | Some k \<Rightarrow> if ebucket (cluster (kapp f) T) k - {x} = {} then kimg f T - {k} else kimg f T)"
  proof (cases "kapp f x")
    case None
    then show ?thesis by (force simp: kimg_iff)
  next
    case (Some k)
    show ?thesis
    proof (cases "ebucket (cluster (kapp f) T) k - {x} = {}")
      case True
      then have "\<forall>y \<in> T. y \<noteq> x \<longrightarrow> kapp f y \<noteq> Some k" by (auto simp: ebucket_cluster)
      then have "kimg f (T - {x}) = kimg f T - {k}"
        unfolding set_eq_iff kimg_iff Diff_iff using Some by (metis DiffE DiffI option.inject singleton_iff)
      with True Some show ?thesis by simp
    next
      case False
      then obtain y where "y \<in> T - {x}" "kapp f y = Some k" by (auto simp: ebucket_cluster)
      then have "kimg f (T - {x}) = kimg f T"
        unfolding set_eq_iff kimg_iff using Some by (metis DiffE DiffI option.inject singleton_iff)
      with False Some show ?thesis by simp
    qed
  qed
  show ?case
    using IReq unfolding clu.simps Let_def keys_cluster_kapp k
    by (auto simp: Let_def cluster_remove option.map_comp intro!: option.map_cong0 split: option.split)
qed

lift_definition iins :: "event_data tuple \<Rightarrow> itable \<Rightarrow> itable" is tins
  subgoal for x A by (cases A) (auto simp: iok_def comp_def clu_ins_clu)
  done

lift_definition idel :: "event_data tuple \<Rightarrow> itable \<Rightarrow> itable" is tdel
  subgoal for x A by (cases A) (auto simp: iok_def comp_def clu_del_clu)
  done

lemma iset_iins[simp]: "iset (iins x A) = Set.insert x (iset A)"
  by transfer (metis itb.exhaust itb.sel(1) tins.simps)

lemma iset_idel[simp]: "iset (idel x A) = Set.remove x (iset A)"
  by transfer (metis itb.exhaust itb.sel(1) tdel.simps)

definition cls_upd :: "(event_data tuple \<Rightarrow> icl \<Rightarrow> icl) \<Rightarrow> utable \<Rightarrow> icl list \<Rightarrow> icl list" where
  "cls_upd f X V = (if V = [] \<or> \<not> finite X then [] else let xs = csl X in map (fold f xs) V)"

lemma cls_upd_ins: "finite X \<Longrightarrow> cls_upd clu_ins X (map (clu T) rq) = map (clu (T \<union> X)) rq"
proof -
  have "fold clu_ins xs (clu T r) = clu (T \<union> set xs) r" for xs r
    by (induct xs arbitrary: T) (simp_all add: clu_ins_clu)
  then show "finite X \<Longrightarrow> ?thesis"
    by (auto simp: cls_upd_def set_csl_ed)
qed

lemma cls_upd_del: "finite D \<Longrightarrow> cls_upd clu_del D (map (clu T) rq) = map (clu (T - D)) rq"
proof -
  have "fold clu_del xs (clu T r) = clu (T - set xs) r" for xs r
    by (induct xs arbitrary: T) (simp_all add: clu_del_clu Diff_insert2[symmetric])
  then show "finite D \<Longrightarrow> ?thesis"
    by (auto simp: cls_upd_def set_csl_ed)
qed

lemma cls_upd_infinite: "\<not> finite X \<Longrightarrow> cls_upd f X V = []"
  by (simp add: cls_upd_def)

lift_definition iadd :: "utable \<Rightarrow> itable \<Rightarrow> itable" is
  "\<lambda>X A. ITab (tset A \<union> X) (cls_upd clu_ins X (tcls A))"
  subgoal for X A by (cases "finite X") (auto simp: iok_def cls_upd_ins cls_upd_infinite)
  done

lift_definition isub :: "utable \<Rightarrow> itable \<Rightarrow> itable" is
  "\<lambda>D A. ITab (tset A - D) (cls_upd clu_del D (tcls A))"
  subgoal for D A by (cases "finite D") (auto simp: iok_def cls_upd_del cls_upd_infinite)
  done

lemma iset_iadd[simp]: "iset (iadd X A) = iset A \<union> X"
  by transfer simp

lemma iset_isub[simp]: "iset (isub D A) = iset A - D"
  by transfer simp

lemma isub_isub: "isub D2 (isub D1 A) = isub (D1 \<union> D2) A"
proof (transfer, goal_cases)
  case (1 D2 D1 A)
  then obtain rq where "tcls A = map (clu (tset A)) rq" by (auto simp: iok_def)
  then show ?case
    by (cases "finite D1"; cases "finite D2") (simp_all add: cls_upd_del cls_upd_infinite Diff_Un Diff_Int2 Diff_Diff_Int
      Diff_eq Int_ac, simp_all add: cls_upd_def)
qed

lemma isub_empty[simp]: "isub {} A = A"
proof (transfer, goal_cases)
  case (1 A)
  then obtain rq where "tcls A = map (clu (tset A)) rq" by (auto simp: iok_def)
  then show ?case by (cases A) (simp add: cls_upd_del)
qed

text \<open>The clusterings outlive a union or a difference that changes at most a sixteenth of the table.
  Their update then costs less than the scan of the table that they save a later join.  For a
  larger change they are dropped.  Without clusterings, nothing is compared.\<close>

definition iunion :: "itable \<Rightarrow> itable \<Rightarrow> itable" where
  "iunion A B = (if \<not> ibare A \<and> few 16 (\<lambda>n. room n (iset B)) (\<lambda>n. room n (iset A)) then iadd (iset B) A
     else if \<not> ibare B \<and> few 16 (\<lambda>n. room n (iset A)) (\<lambda>n. room n (iset B)) then iadd (iset A) B
     else itab (iset A \<union> iset B))"

definition iminus :: "itable \<Rightarrow> utable \<Rightarrow> itable" where
  "iminus A D = (if \<not> ibare A \<and> few 16 (\<lambda>n. room n D) (\<lambda>n. room n (iset A)) then isub D A else itab (iset A - D))"

lemma iset_iunion[simp]: "iset (iunion A B) = iset A \<union> iset B"
  by (auto simp: iunion_def)

lemma iset_iminus[simp]: "iset (iminus A D) = iset A - D"
  by (simp add: iminus_def)

(*<*)
end
(*>*)
