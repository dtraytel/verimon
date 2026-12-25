(*<*)
theory Indexed_Eval
  imports Exec_Eval Indexed_Windows
begin
(*>*)



section \<open>Evaluation over indexed tables\<close>

text \<open>@{const eeval} over indexed tables: a join probes an operand's index (@{const ijoin}), and the
  operators that compute a table from another one keep its clusterings.  Forgetting them
  (@{text eabs}) yields the runs of @{const eeval}.\<close>

subsection \<open>Indexed formulas\<close>

type_synonym ibuf2 = "itable mbuf_t \<times> itable mbuf_t"
type_synonym ibufn = "itable mbuf_t list"

text \<open>Some nodes carry requests for the tables they keep.  A window's table and the last table of a
  @{text "LET PAST"} get the clusterings that their consumers ask for, and a table that enters the
  buffer of a pinned join operand gets the index its join probes (@{text ipin}).\<close>

type_synonym iebuf2 = "(ireq list \<times> ireq list) \<times> ibuf2"
type_synonym iebufn = "ireq list list \<times> ibufn"
type_synonym ieformula =
  "(iebuf2, iebufn, event_data table mbuf_t \<times> event_data table option mbuf_t, ireq list \<times> iudsaux_x,
    ireq list \<times> iuduaux_x, itable mbuf_t, ireq list \<times> itable option, eformula) geformula"

lift_definition mbuf_t_map :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a mbuf_t \<Rightarrow> 'b mbuf_t" is map .

lemma Rep_mbuf_t_map[simp]: "Rep_mbuf_t (mbuf_t_map f b) = map f (Rep_mbuf_t b)"
  by transfer simp

lemma mbuf_t_map_comp[simp]: "mbuf_t_map f (mbuf_t_map g b) = mbuf_t_map (f \<circ> g) b"
  by transfer simp

lemma mbuf_t_map_id[simp]: "mbuf_t_map (\<lambda>x. x) b = b" "mbuf_t_map id b = b"
  by (transfer, simp)+

definition ib2 :: "ibuf2 \<Rightarrow> uebuf2" where
  "ib2 = map_prod (mbuf_t_map iset) (mbuf_t_map iset)"

definition eb2 :: "uebuf2 \<Rightarrow> ibuf2" where
  "eb2 = map_prod (mbuf_t_map itab) (mbuf_t_map itab)"

lemma ib2_eb2[simp]: "ib2 (eb2 b) = b"
  by (cases b) (simp add: ib2_def eb2_def comp_def)

definition ibn :: "ibufn \<Rightarrow> uebufn" where
  "ibn = map (mbuf_t_map iset)"

definition ebn :: "uebufn \<Rightarrow> ibufn" where
  "ebn = map (mbuf_t_map itab)"

lemma ibn_ebn[simp]: "ibn (ebn b) = b"
  by (simp add: ibn_def ebn_def comp_def map_idI)

text \<open>The freeze is run by @{const eeval}, kept plain (@{text EPlain}).  A recursive definition's body
  is evaluated over indexed tables like the formula after @{text IN}, each round from the same
  state: its windows keep their indices across the rounds and the time points.\<close>

fun eabs :: "ieformula \<Rightarrow> eformula" where
  "eabs EFail = EFail"
| "eabs (ERel rel) = ERel rel"
| "eabs (EPredS e1 a1) = EPredS e1 a1"
| "eabs (EPredM e2 a2 tms cs) = EPredM e2 a2 tms cs"
| "eabs (EAndRel \<phi> conf) = EAndRel (eabs \<phi>) conf"
| "eabs (ENeg \<phi>) = ENeg (eabs \<phi>)"
| "eabs (EExists \<phi> b) = EExists (eabs \<phi>) b"
| "eabs (EAgg g0 \<omega> f k n \<phi>) = EAgg g0 \<omega> f k n (eabs \<phi>)"
| "eabs (EOr \<phi> \<psi> buf) = EOr (eabs \<phi>) (eabs \<psi>) (ib2 (snd buf))"
| "eabs (EAnd pl \<phi> pos \<psi> buf) = EAnd pl (eabs \<phi>) pos (eabs \<psi>) (ib2 (snd buf))"
| "eabs (EPrev I1 \<phi> fst1 pbuf nts1) = EPrev I1 (eabs \<phi>) fst1 (mbuf_t_map iset pbuf) nts1"
| "eabs (ENext I2 \<phi> fst2 nts2) = ENext I2 (eabs \<phi>) fst2 nts2"
| "eabs (EAnds ps ns Ld dbuf) = EAnds ps ns (map eabs Ld) (ibn (snd dbuf))"
| "eabs (ESince dags1 \<phi> \<psi> sbuf aux1) = ESince dags1 (eabs \<phi>) (eabs \<psi>) sbuf (riu (snd aux1))"
| "eabs (EUntil dags2 msk2 \<phi> \<psi> ubuf nts3 t3 aux3) = EUntil dags2 msk2 (eabs \<phi>) (eabs \<psi>) ubuf nts3 t3 (riud (snd aux3))"
| "eabs (EAndAssign p4 trm \<phi>) = EAndAssign p4 trm (eabs \<phi>)"
| "eabs (ETP mt5 i5) = ETP mt5 i5"
| "eabs (ETS mt6) = ETS mt6"
| "eabs (ELet p7 m7 \<phi> \<psi>) = ELet p7 m7 (eabs \<phi>) (eabs \<psi>)"
| "eabs (EFrz p13 m13 \<phi> \<psi> a13 b13 c13 d13 \<chi>1 e13 f13 g13 h13 i13 j13 k13 l13 \<chi>2 n13 o13 \<chi>3 \<chi>4) = EFrz p13 m13 (eabs \<phi>) (eabs \<psi>) a13 b13 c13 d13 (eabs \<chi>1) e13 f13 g13 h13 i13 j13 k13 l13 (eabs \<chi>2) n13 o13 (eabs \<chi>3) (eabs \<chi>4)"
| "eabs (ELetPast p14 m14 \<phi> \<psi> i14 buf14) = ELetPast p14 m14 (eabs \<phi>) (eabs \<psi>) i14 (map_option iset (snd buf14))"
| "eabs (ETrigger dags8 pls8 \<phi> \<psi> tbuf8 nts8 aux8) = ETrigger dags8 pls8 (eabs \<phi>) (eabs \<psi>) tbuf8 nts8 aux8"
| "eabs (ERelease dags9 msk9 \<phi> \<psi> rbuf nts9 t9 aux9) = ERelease dags9 msk9 (eabs \<phi>) (eabs \<psi>) rbuf nts9 t9 aux9"
| "eabs (EAndTrigger pl10 \<alpha> abuf dags10 \<phi> \<psi> tbuf10 nts10 aux10) = EAndTrigger pl10 (eabs \<alpha>) abuf dags10 (eabs \<phi>) (eabs \<psi>) tbuf10 nts10 aux10"
| "eabs (EMatchP m11 I11 mr11 mrs11 pls11 Ld11 nbuf11 nts11 aux11) = EMatchP m11 I11 mr11 mrs11 pls11 (map eabs Ld11) nbuf11 nts11 aux11"
| "eabs (EMatchF m12 I12 mr12 mrs12 pls12 Ld12 nbuf12 nts12 t12 aux12) = EMatchF m12 I12 mr12 mrs12 pls12 (map eabs Ld12) nbuf12 nts12 t12 aux12"
| "eabs (EPlain x) = x"
| "eabs (EKernel n15 ks15 cs15 \<chi>15) = EKernel n15 ks15 cs15 \<chi>15"
| "eabs (ELetRec p16 m16 l16 \<phi> \<psi> i16 b16) = ELetRec p16 m16 l16 (eabs \<phi>) (eabs \<psi>) i16 b16"
| "eabs (EAndRelease pl17 \<alpha> abuf dags17 \<phi> \<psi> rbuf17 nts17 t17 aux17) = EAndRelease pl17 (eabs \<alpha>) abuf dags17 (eabs \<phi>) (eabs \<psi>) rbuf17 nts17 t17 aux17"

text \<open>The rounds of a recursive definition compare a body's size before and after an evaluation
  (@{const letrec_meval0}).  For a body with indices the size is that of the formula without them
  (@{text "size (eabs \<phi>)"}), so that the comparison is the one @{const eeval} makes; the rounds
  run on a wrapper whose size is this one.\<close>

fun isize :: "ieformula \<Rightarrow> nat" where
  "isize EFail = Suc 0"
| "isize (ERel rel) = Suc 0"
| "isize (EPredS e1 a1) = Suc 0"
| "isize (EPredM e2 a2 tms cs) = Suc 0"
| "isize (EAndRel \<phi> conf) = isize \<phi> + Suc 0"
| "isize (ENeg \<phi>) = isize \<phi> + Suc 0"
| "isize (EExists \<phi> b) = isize \<phi> + Suc 0"
| "isize (EAgg g0 \<omega> f k n \<phi>) = isize \<phi> + Suc 0"
| "isize (EOr \<phi> \<psi> buf) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (EAnd pl \<phi> pos \<psi> buf) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (EPrev I1 \<phi> fst1 pbuf nts1) = isize \<phi> + Suc 0"
| "isize (ENext I2 \<phi> fst2 nts2) = isize \<phi> + Suc 0"
| "isize (EAnds ps ns Ld dbuf) = sum_list (map (\<lambda>x. Suc (isize x)) Ld) + Suc 0"
| "isize (ESince dags1 \<phi> \<psi> sbuf aux1) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (EUntil dags2 msk2 \<phi> \<psi> ubuf nts3 t3 aux3) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (EAndAssign p4 trm \<phi>) = isize \<phi> + Suc 0"
| "isize (ETP mt5 i5) = Suc 0"
| "isize (ETS mt6) = Suc 0"
| "isize (ELet p7 m7 \<phi> \<psi>) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (EFrz p13 m13 \<phi> \<psi> a13 b13 c13 d13 \<chi>1 e13 f13 g13 h13 i13 j13 k13 l13 \<chi>2 n13 o13 \<chi>3 \<chi>4) =
     isize \<phi> + isize \<psi> + isize \<chi>1 + isize \<chi>2 + isize \<chi>3 + isize \<chi>4 + Suc 0"
| "isize (ELetPast p14 m14 \<phi> \<psi> i14 buf14) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (ETrigger dags8 pls8 \<phi> \<psi> tbuf8 nts8 aux8) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (ERelease dags9 msk9 \<phi> \<psi> rbuf nts9 t9 aux9) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (EAndTrigger pl10 \<alpha> abuf dags10 \<phi> \<psi> tbuf10 nts10 aux10) = isize \<alpha> + isize \<phi> + isize \<psi> + Suc 0"
| "isize (EMatchP m11 I11 mr11 mrs11 pls11 Ld11 nbuf11 nts11 aux11) = sum_list (map (\<lambda>x. Suc (isize x)) Ld11) + Suc 0"
| "isize (EMatchF m12 I12 mr12 mrs12 pls12 Ld12 nbuf12 nts12 t12 aux12) = sum_list (map (\<lambda>x. Suc (isize x)) Ld12) + Suc 0"
| "isize (EPlain x) = size x"
| "isize (EKernel n15 ks15 cs15 \<chi>15) = Suc 0"
| "isize (ELetRec p16 m16 l16 \<phi> \<psi> i16 b16) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (EAndRelease pl17 \<alpha> abuf dags17 \<phi> \<psi> rbuf17 nts17 t17 aux17) = isize \<alpha> + isize \<phi> + isize \<psi> + Suc 0"

lemma size_list_sum_list: "size_list f xs = sum_list (map (\<lambda>x. Suc (f x)) xs)"
  by (induct xs) simp_all

lemma isize_eabs: "isize \<phi> = size (eabs \<phi>)"
  by (induct \<phi> rule: isize.induct) (simp_all add: size_list_sum_list cong: map_cong)

lemma isize_mem: "x \<in> set Ld \<Longrightarrow> isize x < Suc (sum_list (map (\<lambda>x. Suc (isize x)) Ld))"
  by (induct Ld) auto

datatype (plugins del: size) iwrap = IWrap (unwrap: ieformula)

instantiation iwrap :: size
begin

definition size_iwrap :: "iwrap \<Rightarrow> nat" where
  "size_iwrap w = isize (unwrap w)"

instance ..

end

subsection \<open>Index requests\<close>

text \<open>What a node's consumer asks of its table is an \<open>ireq list option\<close>.  With @{const None} it
  reads the whole table.  Otherwise it only looks up tuples, in the table itself and in the
  clusterings that it lists.  A join asks both operands, an operator that computes a table by a key
  asks for the clustering by that key with its derived table, and an operator that keeps most of a
  table passes on what it is asked.\<close>

definition mask_req :: "bool list list \<Rightarrow> ireq list" where
  "mask_req = map (\<lambda>msk. IReq (KProj msk) None)"

definition key_req :: "tkey \<Rightarrow> ireq list option \<Rightarrow> ireq list option" where
  "key_req f = map_option (\<lambda>q. [IReq f (Some q)])"

definition req_list :: "ireq list option \<Rightarrow> ireq list" where
  "req_list rq = (case rq of None \<Rightarrow> [] | Some q \<Rightarrow> q)"

fun req_l :: "ejoin_plan \<Rightarrow> bool \<Rightarrow> ireq list option \<Rightarrow> ireq list option" where
  "req_l EJEmp pos rq = rq"
| "req_l pl True rq = Some (mask_req (jreq_l pl))"
| "req_l (EJSub msk) False rq = Some (mask_req [msk] @ req_list rq)"
| "req_l pl False rq = rq"

definition req_r :: "ejoin_plan \<Rightarrow> ireq list option" where
  "req_r pl = Some (mask_req (jreq_r pl))"

text \<open>A single positive operand is the result of the join up to the tuples that the negated ones
  remove.\<close>

definition ands_req :: "join_plan \<Rightarrow> ejoin_plan list \<Rightarrow> ireq list option \<Rightarrow> nat \<Rightarrow> ireq list option list" where
  "ands_req ps ns rq n = take n ((case fst ps of
       [_] \<Rightarrow> [fold (\<lambda>pl. req_l pl False) ns rq]
     | qs \<Rightarrow> map (Some \<circ> mask_req) qs) @ map req_r ns @ replicate n None)"

lemma length_ands_req[simp]: "length (ands_req ps ns rq n) = n"
  by (simp add: ands_req_def)

text \<open>Requests for one table are merged, so that every key occurs once.\<close>

function req_ins :: "ireq \<Rightarrow> ireq list \<Rightarrow> ireq list" where
  "req_ins r [] = [r]"
| "req_ins (IReq f q) (IReq g p # rq) = (if g \<noteq> f then IReq g p # req_ins (IReq f q) rq
     else IReq g (case q of None \<Rightarrow> p | Some q \<Rightarrow> Some (fold req_ins q (req_list p))) # rq)"
  by pat_completeness auto
termination
  by (relation "measures [\<lambda>(r, _). size r, \<lambda>(_, rq). length rq]")
    (auto simp: less_Suc_eq_le not_less intro!: le_SucI size_list_estimation')

type_synonym req_env = "((Formula.name \<times> nat) \<times> ireq list) list"

fun env_ins :: "(Formula.name \<times> nat) \<times> ireq list \<Rightarrow> req_env \<Rightarrow> req_env" where
  "env_ins e [] = [e]"
| "env_ins (p, q) ((p', q') # E) =
     (if p' = p then (p', fold req_ins q q') # E else (p', q') # env_ins (p, q) E)"

definition env_merge :: "req_env \<Rightarrow> req_env \<Rightarrow> req_env" where
  "env_merge E1 E2 = fold env_ins E1 E2"

text \<open>A use of a predicate asks for the first 16 of the clusterings that are wanted of it, counting
  nested ones.  Within a formula their number is bounded by its size, but nested lets could
  otherwise ask for exponentially many, as each use in the definition of a let passes on
  what the let's own predicate is asked for.\<close>

fun req_take :: "nat \<Rightarrow> ireq list \<Rightarrow> ireq list \<times> nat" where
  "req_take n [] = ([], n)"
| "req_take n (IReq f q # rq) = (if n = 0 then ([], 0) else
     let (q', m) = (case q of None \<Rightarrow> (None, n - 1) | Some q \<Rightarrow> map_prod Some id (req_take (n - 1) q))
     in map_prod ((#) (IReq f q')) id (req_take m rq))"

definition pred_req :: "Formula.name \<times> nat \<Rightarrow> ireq list option \<Rightarrow> req_env" where
  "pred_req p rq = (case rq of None \<Rightarrow> [] | Some q \<Rightarrow> [(p, fst (req_take 16 q))])"

text \<open>What a formula whose table is asked for @{term rq} asks of the tables of its predicates.
  For the operands of a node, @{text eemb} below must use the same requests.  If the two disagreed,
  the definition of a let would keep the wrong clusterings, which costs time but changes no table.\<close>

function (sequential) reqs :: "ireq list option \<Rightarrow>
    ('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl, 'p) geformula \<Rightarrow> req_env" where
  "reqs rq (EPredS e ar) = pred_req (e, ar) rq"
| "reqs rq (EPredM e ar tms cs) = pred_req (e, ar) (key_req (KMatch tms cs) rq)"
| "reqs rq (EAndRel \<phi> conf) = reqs (key_req (KSel conf) rq) \<phi>"
| "reqs rq (ENeg \<phi>) = reqs None \<phi>"
| "reqs rq (EExists \<phi> b) = reqs (if b then key_req KTail rq else rq) \<phi>"
| "reqs rq (EAgg g0 \<omega> f k n \<phi>) = reqs None \<phi>"
| "reqs rq (EOr \<phi> \<psi> buf) = env_merge (reqs rq \<phi>) (reqs rq \<psi>)"
| "reqs rq (EAnd pl \<phi> pos \<psi> buf) = env_merge (reqs (req_l pl pos rq) \<phi>) (reqs (req_r pl) \<psi>)"
| "reqs rq (EPrev I \<phi> first buf nts) = reqs rq \<phi>"
| "reqs rq (ENext I \<phi> first nts) = reqs rq \<phi>"
| "reqs rq (EAnds ps ns Ld buf) = fold env_merge
     (map (\<lambda>(q, \<phi>). reqs q \<phi>) (zip (ands_req ps ns rq (length Ld)) Ld)) []"
| "reqs rq (ESince dags \<phi> \<psi> buf aux) = env_merge (reqs None \<phi>) (reqs None \<psi>)"
| "reqs rq (EUntil dags msk \<phi> \<psi> buf nts t aux) = env_merge (reqs None \<phi>) (reqs None \<psi>)"
| "reqs rq (EAndAssign p t \<phi>) = reqs (key_req (KAssign p t) rq) \<phi>"
| "reqs rq (ETrigger dags pl \<phi> \<psi> buf nts aux) = env_merge (reqs None \<phi>) (reqs None \<psi>)"
| "reqs rq (ERelease dags msk \<phi> \<psi> buf nts t aux) = env_merge (reqs None \<phi>) (reqs None \<psi>)"
| "reqs rq (EAndTrigger pl \<alpha> abuf dags \<phi> \<psi> buf nts aux) =
     env_merge (reqs None \<alpha>) (env_merge (reqs None \<phi>) (reqs None \<psi>))"
| "reqs rq (EAndRelease pl \<alpha> abuf dags \<phi> \<psi> buf nts t aux) =
     env_merge (reqs None \<alpha>) (env_merge (reqs None \<phi>) (reqs None \<psi>))"
| "reqs rq (EMatchP m I mr mrs pls Ld buf nts aux) = fold env_merge (map (reqs None) Ld) []"
| "reqs rq (EMatchF m I mr mrs pls Ld buf nts t aux) = fold env_merge (map (reqs None) Ld) []"
| "reqs rq (ELet p m \<phi> \<psi>) = (let E = reqs rq \<psi> in
     env_merge (reqs (map_of E (p, m)) \<phi>) (filter (\<lambda>e. fst e \<noteq> (p, m)) E))"
| "reqs rq (ELetPast p m \<phi> \<psi> i buf) = (let E = reqs rq \<psi> in
     filter (\<lambda>e. fst e \<noteq> (p, m)) (env_merge (reqs (map_of E (p, m)) \<phi>) E))"
| "reqs rq (ELetRec p m lin \<phi> \<psi> i buf) =
     filter (\<lambda>e. fst e \<noteq> (p, m)) (env_merge (reqs None \<phi>) (reqs rq \<psi>))"
| "reqs rq \<phi> = []"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(_, \<phi>). size \<phi>)")
    (auto dest!: set_zip_rightD intro: size_list_estimation' simp: less_Suc_eq_le)

definition ibuckets :: "itable \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> event_data tuple list) option" where
  "ibuckets A msk =
     (if finite (iset A) then map_option (\<lambda>m k. csl (ebucket m k)) (iidx A msk) else None)"

definition igmulti_join :: "join_plan \<Rightarrow> ejoin_plan list \<Rightarrow> itable list \<Rightarrow> itable" where
  "igmulti_join = multi_join iset itab ijoin ibuckets"

function imebufn_take :: "(itable list \<Rightarrow> 'b \<Rightarrow> 'b) \<Rightarrow> 'b \<Rightarrow> ibufn \<Rightarrow> 'b \<times> ibufn" where
  "imebufn_take f z buf = (if buf = [] \<or> (\<exists>x \<in> set buf. mbuf_t_is_empty x) then (z, buf)
    else imebufn_take f (f (map (the \<circ> fst \<circ> mbuf_t_cases) buf) z) (map (snd \<circ> mbuf_t_cases) buf))"
  by pat_completeness auto
termination
  using size_list_snd_mbuf_t_cases
  by (relation "measure (\<lambda>(_, _, buf). size_list size buf)") (auto simp: comp_def Suc_le_eq size_list_length_diff1)

declare imebufn_take.simps[simp del]

type_synonym idatabase = "(Formula.name \<times> nat, itable list) mapping"

definition dabs :: "idatabase \<Rightarrow> database" where
  "dabs db = Mapping.map_values (\<lambda>_. map iset) db"

definition demb :: "database \<Rightarrow> idatabase" where
  "demb db = Mapping.map_values (\<lambda>_. map itab) db"

subsection \<open>Pins\<close>

text \<open>In a recursive definition's body, a join operand whose tables come only with new time points
  waits in the join's buffer and is joined in every round.  Such an operand is pinned: its table
  gets the index its join probes once, when it enters the buffer.  @{text "emen S \<phi>"} tells
  whether @{term \<phi>} may read one of the predicates in @{term S} (the recursive predicate and the
  names a let binds to formulas that read it); where it does not, its tables come only with new
  time points.  The answer affects only which operands are indexed.\<close>

fun emen :: "(Formula.name \<times> nat) list \<Rightarrow> ('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl, 'p) geformula \<Rightarrow> bool" where
  "emen S EFail = False"
| "emen S (ERel rel) = False"
| "emen S (ETP mt i) = False"
| "emen S (ETS mt) = False"
| "emen S (EPredS e ar) = ((e, ar) \<in> set S)"
| "emen S (EPredM e ar tms cs) = ((e, ar) \<in> set S)"
| "emen S (EAndRel \<phi> conf) = emen S \<phi>"
| "emen S (ENeg \<phi>) = emen S \<phi>"
| "emen S (EExists \<phi> b) = emen S \<phi>"
| "emen S (EAgg g0 \<omega> f k n \<phi>) = emen S \<phi>"
| "emen S (EAndAssign p t \<phi>) = emen S \<phi>"
| "emen S (EPrev I \<phi> f buf nts) = emen S \<phi>"
| "emen S (ENext I \<phi> f nts) = emen S \<phi>"
| "emen S (EOr \<phi> \<psi> buf) = (emen S \<phi> \<or> emen S \<psi>)"
| "emen S (EAnd pl \<phi> pos \<psi> buf) = (emen S \<phi> \<or> emen S \<psi>)"
| "emen S (ESince a \<phi> \<psi> buf aux) = (emen S \<phi> \<or> emen S \<psi>)"
| "emen S (EUntil a msk \<phi> \<psi> buf nts t aux) = (emen S \<phi> \<or> emen S \<psi>)"
| "emen S (EAnds ps ns Ld b) = list_ex (emen S) Ld"
| "emen S (ELet p m \<phi> \<psi>) =
     (emen S \<phi> \<or> emen (if emen S \<phi> then (p, m) # S else removeAll (p, m) S) \<psi>)"
| "emen S \<phi> = True"

text \<open>A positive operand of a multi-way join is pinned if it does not read the predicates but
  another one does.\<close>

definition eands_pins :: "(Formula.name \<times> nat) list \<Rightarrow> ireq list option list \<Rightarrow> nat \<Rightarrow>
    ieformula list \<Rightarrow> ireq list list" where
  "eands_pins S rqs npos Ld = (let M = map (emen S) Ld in
     map (\<lambda>k. if k < npos \<and> \<not> M ! k \<and> list_ex id (take npos M) then req_list (rqs ! k) else [])
       [0..<length Ld])"

fun ipin :: "(Formula.name \<times> nat) list \<Rightarrow> ieformula \<Rightarrow> ieformula" where
  "ipin S (EAnd pl \<phi> pos \<psi> (q, buf)) = EAnd pl (ipin S \<phi>) pos (ipin S \<psi>)
     ((if \<not> emen S \<phi> \<and> emen S \<psi> then req_list (req_l pl pos None) else [],
       if emen S \<phi> \<and> \<not> emen S \<psi> then req_list (req_r pl) else []), buf)"
| "ipin S (EAnds ps ns Ld (q, dbuf)) = EAnds ps ns (map (ipin S) Ld)
     (eands_pins S (ands_req ps ns None (length Ld)) (length (fst ps)) Ld, dbuf)"
| "ipin S (EOr \<phi> \<psi> b) = EOr (ipin S \<phi>) (ipin S \<psi>) b"
| "ipin S (EExists \<phi> b) = EExists (ipin S \<phi>) b"
| "ipin S (EAndRel \<phi> c) = EAndRel (ipin S \<phi>) c"
| "ipin S (EAndAssign p t \<phi>) = EAndAssign p t (ipin S \<phi>)"
| "ipin S (ELet p m \<phi> \<psi>) =
     ELet p m (ipin S \<phi>) (ipin (if emen S \<phi> then (p, m) # S else removeAll (p, m) S) \<psi>)"
| "ipin S \<phi> = \<phi>"

text \<open>The requests of the pinned operands applied to the tables entering the buffers.\<close>

definition ipin1 :: "ireq list \<Rightarrow> itable list \<Rightarrow> itable list" where
  "ipin1 q xs = (if q = [] then xs else map (iensure q) xs)"

fun ipinl :: "ireq list list \<Rightarrow> itable list list \<Rightarrow> itable list list" where
  "ipinl (q # qs) (xs # xss) = ipin1 q xs # ipinl qs xss"
| "ipinl qs xss = xss"

subsection \<open>Embedding by an index policy\<close>

text \<open>With @{text IxAuto}, a window whose consumer asks for clusterings keeps them as long as it
  changes slowly (@{const wtune}).  The table of a @{text "LET PAST"} predicate that the next time
  point reads is asked for clusterings by the formula after @{text IN} and by the definition itself.
  With @{text IxNone}, nothing asks for clusterings, so no table has any.  The policy affects only
  speed.\<close>

datatype ipolicy = IxNone | IxAuto

definition ixreq :: "ipolicy \<Rightarrow> ireq list option \<Rightarrow> ireq list" where
  "ixreq ix rq = (if ix = IxNone then [] else req_list rq)"

function (sequential) eemb :: "ipolicy \<Rightarrow> ireq list option \<Rightarrow> eformula \<Rightarrow> ieformula" where
  "eemb ix rq EFail = EFail"
| "eemb ix rq (ERel rel) = ERel rel"
| "eemb ix rq (EPredS e1 a1) = EPredS e1 a1"
| "eemb ix rq (EPredM e2 a2 tms cs) = EPredM e2 a2 tms cs"
| "eemb ix rq (EAndRel \<phi> conf) = EAndRel (eemb ix (key_req (KSel conf) rq) \<phi>) conf"
| "eemb ix rq (ENeg \<phi>) = ENeg (eemb ix None \<phi>)"
| "eemb ix rq (EExists \<phi> b) = EExists (eemb ix (if b then key_req KTail rq else rq) \<phi>) b"
| "eemb ix rq (EAgg g0 \<omega> f k n \<phi>) = EAgg g0 \<omega> f k n (eemb ix None \<phi>)"
| "eemb ix rq (EOr \<phi> \<psi> buf) = EOr (eemb ix rq \<phi>) (eemb ix rq \<psi>) (([], []), eb2 buf)"
| "eemb ix rq (EAnd pl \<phi> pos \<psi> buf) = EAnd pl (eemb ix (req_l pl pos rq) \<phi>) pos (eemb ix (req_r pl) \<psi>) (([], []), eb2 buf)"
| "eemb ix rq (EPrev I1 \<phi> fst1 pbuf nts1) = EPrev I1 (eemb ix rq \<phi>) fst1 (mbuf_t_map itab pbuf) nts1"
| "eemb ix rq (ENext I2 \<phi> fst2 nts2) = ENext I2 (eemb ix rq \<phi>) fst2 nts2"
| "eemb ix rq (EAnds ps ns Ld dbuf) = EAnds ps ns (map (\<lambda>(q, \<phi>). eemb ix q \<phi>) (zip (ands_req ps ns rq (length Ld)) Ld)) ([], ebn dbuf)"
| "eemb ix rq (ESince dags1 \<phi> \<psi> sbuf aux1) = ESince dags1 (eemb ix None \<phi>) (eemb ix None \<psi>) sbuf (ixreq ix rq, iudsx_emb (ixreq ix rq) aux1)"
| "eemb ix rq (EUntil dags2 msk2 \<phi> \<psi> ubuf nts3 t3 aux3) = EUntil dags2 msk2 (eemb ix None \<phi>) (eemb ix None \<psi>) ubuf nts3 t3 (ixreq ix rq, iudux_emb (ixreq ix rq) aux3)"
| "eemb ix rq (EAndAssign p4 trm \<phi>) = EAndAssign p4 trm (eemb ix (key_req (KAssign p4 trm) rq) \<phi>)"
| "eemb ix rq (ETP mt5 i5) = ETP mt5 i5"
| "eemb ix rq (ETS mt6) = ETS mt6"
| "eemb ix rq (ELet p7 m7 \<phi> \<psi>) = ELet p7 m7 (eemb ix (map_of (reqs rq \<psi>) (p7, m7)) \<phi>) (eemb ix rq \<psi>)"
| "eemb ix rq (EFrz p13 m13 \<phi> \<psi> a13 b13 c13 d13 \<chi>1 e13 f13 g13 h13 i13 j13 k13 l13 \<chi>2 n13 o13 \<chi>3 \<chi>4) = EPlain (EFrz p13 m13 \<phi> \<psi> a13 b13 c13 d13 \<chi>1 e13 f13 g13 h13 i13 j13 k13 l13 \<chi>2 n13 o13 \<chi>3 \<chi>4)"
| "eemb ix rq (ELetPast p14 m14 \<phi> \<psi> i14 buf14) =
     (let E = reqs rq \<psi>; R = map_of (env_merge (reqs (map_of E (p14, m14)) \<phi>) E) (p14, m14)
      in ELetPast p14 m14 (eemb ix R \<phi>) (eemb ix rq \<psi>) i14 (ixreq ix R, map_option itab buf14))"
| "eemb ix rq (ETrigger dags8 pls8 \<phi> \<psi> tbuf8 nts8 aux8) = ETrigger dags8 pls8 (eemb ix None \<phi>) (eemb ix None \<psi>) tbuf8 nts8 aux8"
| "eemb ix rq (ERelease dags9 msk9 \<phi> \<psi> rbuf nts9 t9 aux9) = ERelease dags9 msk9 (eemb ix None \<phi>) (eemb ix None \<psi>) rbuf nts9 t9 aux9"
| "eemb ix rq (EAndTrigger pl10 \<alpha> abuf dags10 \<phi> \<psi> tbuf10 nts10 aux10) = EAndTrigger pl10 (eemb ix None \<alpha>) abuf dags10 (eemb ix None \<phi>) (eemb ix None \<psi>) tbuf10 nts10 aux10"
| "eemb ix rq (EMatchP m11 I11 mr11 mrs11 pls11 Ld11 nbuf11 nts11 aux11) = EMatchP m11 I11 mr11 mrs11 pls11 (map (eemb ix None) Ld11) nbuf11 nts11 aux11"
| "eemb ix rq (EMatchF m12 I12 mr12 mrs12 pls12 Ld12 nbuf12 nts12 t12 aux12) = EMatchF m12 I12 mr12 mrs12 pls12 (map (eemb ix None) Ld12) nbuf12 nts12 t12 aux12"
| "eemb ix rq (EPlain u) = EPlain (EPlain u)"
| "eemb ix rq (EKernel n15 ks15 cs15 \<chi>15) = EPlain (EKernel n15 ks15 cs15 \<chi>15)"
| "eemb ix rq (ELetRec p16 m16 l16 \<phi> \<psi> i16 b16) =
     ELetRec p16 m16 l16 (if ix = IxNone then eemb ix None \<phi> else ipin [(p16, m16)] (eemb ix None \<phi>))
       (eemb ix rq \<psi>) i16 b16"
| "eemb ix rq (EAndRelease pl17 \<alpha> abuf dags17 \<phi> \<psi> rbuf17 nts17 t17 aux17) = EAndRelease pl17 (eemb ix None \<alpha>) abuf dags17 (eemb ix None \<phi>) (eemb ix None \<psi>) rbuf17 nts17 t17 aux17"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(_, _, \<phi>). size \<phi>)")
    (auto dest!: set_zip_rightD intro: size_list_estimation' simp: less_Suc_eq_le)

subsection \<open>Evaluator\<close>

text \<open>@{const meprev_next} on indexed tables, tail-recursive.\<close>

fun iprev_next :: "\<I> \<Rightarrow> itable mbuf_t \<Rightarrow> ts mbuf_t \<Rightarrow> itable list \<Rightarrow>
    itable list \<times> itable mbuf_t \<times> ts mbuf_t" where
  "iprev_next I xs ts zs = (case mbuf_t_cases xs of (None, xs') \<Rightarrow> (rev zs, mbuf_t_empty, ts)
  | (Some x, xs') \<Rightarrow> (case mbuf_t_cases ts of (None, ts') \<Rightarrow> (rev zs, x ## xs', mbuf_t_empty)
  | (Some t, ts') \<Rightarrow> (case mbuf_t_cases ts' of (None, ts'') \<Rightarrow> (rev zs, x ## xs', t ## mbuf_t_empty)
  | (Some t', ts'') \<Rightarrow>
      iprev_next I xs' (t' ## ts'') ((if mem I (t' - t) then x else itab {}) # zs))))"

declare iprev_next.simps[simp del]

text \<open>The definition of a @{text "LET PAST"} or @{text "LET REC"} predicate is evaluated by
  @{text ieval} itself, in the rounds of @{const letpast_meval0} and @{const letrec_meval0} on the
  wrapper @{typ iwrap}.  A recursive definition is evaluated once before its rounds, with the
  database as it is, so that its tables keep their clusterings.  The table of a @{text "LET PAST"}
  predicate that the next time point reads keeps its clusterings where few tuples change.  Where it
  has lost them, it gets them again every 64 time points, so that a table that always loses them
  pays a 64th of building them at each time point.\<close>

declare letrec_meval0_cong[fundef_cong]

function (sequential) ieval :: "nat \<Rightarrow> ts list \<Rightarrow> idatabase \<Rightarrow> ieformula \<Rightarrow> itable list \<times> ieformula" where
  "ieval j ts db EFail = ([], EFail)"
| "ieval j ts db (ERel rel) = (replicate (length ts) (itab rel), ERel rel)"
| "ieval j ts db (EPredS e ar) =
     (case Mapping.lookup db (e, ar) of
         None \<Rightarrow> replicate (length ts) (itab {})
       | Some xs \<Rightarrow> xs, EPredS e ar)"
| "ieval j ts db (EPredM e ar tms cs) =
     (case Mapping.lookup db (e, ar) of
         None \<Rightarrow> replicate (length ts) (itab {})
       | Some xs \<Rightarrow> map (iview (KMatch tms cs)) xs, EPredM e ar tms cs)"
| "ieval j ts db (EAndRel \<phi> conf) =
     (let (xs, \<phi>') = ieval j ts db \<phi>
      in (map (iview (KSel conf)) xs, EAndRel \<phi>' conf))"
| "ieval j ts db (ENeg \<phi>) =
     (let (xs, \<phi>') = ieval j ts db \<phi>
      in (map (\<lambda>r. itab (if iset r = {} then {[]} else {})) xs, ENeg \<phi>'))"
| "ieval j ts db (EExists \<phi> drop0) =
     (let (xs, \<phi>') = ieval j ts db \<phi>
      in (if drop0 then map (iview KTail) xs else xs, EExists \<phi>' drop0))"
| "ieval j ts db (EAgg g0 \<omega> f k pos \<phi>) =
     (let (xs, \<phi>') = ieval j ts db \<phi>
      in (map (\<lambda>r. itab (uagg g0 \<omega> f k pos (iset r))) xs, EAgg g0 \<omega> f k pos \<phi>'))"
| "ieval j ts db (EOr \<phi> \<psi> (q, buf)) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          (zs, buf') = mebuf2_take iunion (mebuf2_add xs ys buf)
      in (zs, EOr \<phi>' \<psi>' (q, buf')))"
| "ieval j ts db (EAnd pl \<phi> pos \<psi> (q, buf)) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          (zs, buf') = mebuf2_take (\<lambda>r1 r2. ijoin pl r1 pos r2)
            (mebuf2_add (ipin1 (fst q) xs) (ipin1 (snd q) ys) buf)
      in (zs, EAnd pl \<phi>' pos \<psi>' (q, buf')))"
| "ieval j ts db (EPrev I \<phi> first buf nts) =
     (let (xs, \<phi>') = ieval j ts db \<phi>
      in if first \<and> ts = [] then ([], EPrev I \<phi>' True (buf @@ xs) (nts @@ ts))
      else let (zs, buf', nts') = iprev_next I (buf @@ xs) (nts @@ ts) []
        in (if first then itab {} # zs else zs, EPrev I \<phi>' False buf' nts'))"
| "ieval j ts db (ENext I \<phi> first nts) =
     (let (xs, \<phi>') = ieval j ts db \<phi>;
          (xs, first') = (case (xs, first) of (_ # xs', True) \<Rightarrow> (xs', False) | a \<Rightarrow> a);
          (zs, _, nts') = iprev_next I (mbuf_t_empty @@ xs) (nts @@ ts) []
      in (zs, ENext I \<phi>' first' nts'))"
| "ieval j ts db (EAnds ps ns Ld (pins, dbuf)) =
     (let R = map (ieval j ts db) Ld;
          (zs, dbuf') = imebufn_take (\<lambda>as zs. zs @@ [igmulti_join ps ns as]) mbuf_t_empty
            (List.map2 (@@) dbuf (ipinl pins (map fst R)))
      in (Rep_mbuf_t zs, EAnds ps ns (map snd R) (pins, dbuf')))"
| "ieval j ts db (ESince dags \<phi> \<psi> buf (rq, aux)) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          (zs, buf', aux') = iuedsx_eval_since rq dags []
            (mebuf2S_add (map iset xs) (map iset ys) ts buf) aux
      in (zs, ESince dags \<phi>' \<psi>' buf' (rq, aux')))"
| "ieval j ts db (EUntil dags msk \<phi> \<psi> buf nts t (rq, aux)) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          (aux', buf', nt, nts') = mebuf2t_take
            (\<lambda>l r t aux. iudux_tune rq (iudux_add_new dags msk l r t aux)) aux
            (mebuf2_add (map iset xs) (map iset ys) buf) t (nts @@ ts);
          (zs, aux'') = iudux_eval dags nt aux'
      in (zs, EUntil dags msk \<phi>' \<psi>' buf' nts' nt (rq, aux'')))"
| "ieval j ts db (EAndAssign p t \<phi>) =
     (let (xs, \<phi>') = ieval j ts db \<phi> in (map (iview (KAssign p t)) xs, EAndAssign p t \<phi>'))"
| "ieval j ts db (ETP mt i) =
     (map (\<lambda>x. itab (umtrm mt (EInt (integer_of_nat x)))) [i..<j], ETP mt j)"
| "ieval j ts db (ETS mt) = (map (\<lambda>x. itab (umtrm mt (EInt (integer_of_nat x)))) ts, ETS mt)"
| "ieval j ts db (ELet p m \<phi> \<psi>) =
     (let (xs, \<phi>') = ieval j ts db \<phi>;
          (ys, \<psi>') = ieval j ts (Mapping.update (p, m) xs db) \<psi>
      in (ys, ELet p m \<phi>' \<psi>'))"
| "ieval j ts db (EFrz p m \<phi> \<psi> jfrz jpsi0 jphi \<alpha>s \<rho> w pR tq rb d po ng lv \<rho>L sx cS \<rho>S \<rho>E) =
     map_prod (map itab) (eemb IxNone None)
       (eeval j ts (dabs db) (eabs (EFrz p m \<phi> \<psi> jfrz jpsi0 jphi \<alpha>s \<rho> w pR tq rb d po ng lv \<rho>L sx cS \<rho>S \<rho>E)))"
| "ieval j ts db (ELetPast p m \<phi> \<psi> i (rq, buf)) =
     (let (xs, i', buf, w) = letpast_meval0 (\<lambda>ts db w. apsnd IWrap (ieval j ts db (unwrap w)))
            j i [] (list_of_option buf) (p, m) ts db (IWrap \<phi>);
          (ys, \<psi>) = ieval j ts (Mapping.update (p, m) xs db) \<psi>
      in (ys, ELetPast p m (unwrap w) \<psi> i'
        (rq, if i' div 64 = i div 64 then buf else map_option (iensure rq) buf)))"
| "ieval j ts db (ETrigger dags pl \<phi> \<psi> dbuf nts daux) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          ((zs, daux'), dbuf', nts') = mebuf2T_take (\<lambda>r1 r2 t (zs, ax).
            let ax = tw_update dags t r1 r2 ax
            in (zs @ [tw_result ax], ax)) ([], daux)
            (mebuf2_add (map iset xs) (map iset ys) dbuf) (nts @@ ts)
      in (map itab zs, ETrigger dags pl \<phi>' \<psi>' dbuf' nts' daux'))"
| "ieval j ts db (EAndTrigger pl \<alpha> dbuf1 dags \<phi> \<psi> xbuf2 nts daux) =
     (let (as, \<alpha>') = ieval j ts db \<alpha>; (xs, \<phi>') = ieval j ts db \<phi>;
          (ys, \<psi>') = ieval j ts db \<psi>;
          ((ws, daux'), dbuf2', nts') = mebuf2T_take (\<lambda>r1 r2 t (ws, ax).
            let ax = tw_update dags t r1 r2 ax
            in (ws @ [if tw_empty ax then None
                      else Some (tw_result ax)], ax)) ([], daux)
            (mebuf2_add (map iset xs) (map iset ys) xbuf2) (nts @@ ts);
          (zs, dbuf1') = mebuf2_take (\<lambda>r1 r2. case r2 of None \<Rightarrow> r1
            | Some z \<Rightarrow> gbin_join pl r1 True z) (mebuf2_add (map iset as) ws dbuf1)
      in (map itab zs, EAndTrigger pl \<alpha>' dbuf1' dags \<phi>' \<psi>' dbuf2' nts' daux'))"
| "ieval j ts db (EMatchP m I mr mrs pls Ld dbuf nts daux) =
     (let R = map (ieval j ts db) Ld;
          ((zs, daux'), dbuf', _, nts') = mebufnt_take (\<lambda>rels t (zs, ax).
             let (z, ax) = gupdate_matchP (map emb_msk pls) I mr mrs rels t ax
             in (zs @@ [z], ax)) (mbuf_t_empty, daux)
             (mebufn_add (map (map iset \<circ> fst) R) dbuf) 0 (nts @@ ts)
      in (map itab (Rep_mbuf_t zs), EMatchP m I mr mrs pls (map snd R) dbuf' nts' daux'))"
| "ieval j ts db (EMatchF m I mr mrs pls Ld dbuf nts t daux) =
     (let R = map (ieval j ts db) Ld;
          (daux', dbuf', nt, nts') = mebufnt_take
             (\<lambda>rels. gupdate_matchF (map emb_msk pls) I mr mrs rels)
             daux (mebufn_add (map (map iset \<circ> fst) R) dbuf) t (nts @@ ts);
          (zs, daux'') = geval_matchF I mr nt daux'
      in (map itab zs, EMatchF m I mr mrs pls (map snd R) dbuf' nts' nt daux''))"
| "ieval j ts db (ERelease dags msk \<phi> \<psi> buf nts t aux) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          (aux', buf', nt, nts') = mebuf2t_take (eraux_update dags msk) aux
            (mebuf2_add (map iset xs) (map iset ys) buf) t (nts @@ ts);
          (zs, aux'') = eraux_eval (args_ivl dags) nt aux'
      in (map itab zs, ERelease dags msk \<phi>' \<psi>' buf' nts' nt aux''))"
| "ieval j ts db (EPlain x) = map_prod (map itab) EPlain (eeval j ts (dabs db) x)"
| "ieval j ts db (EKernel n ks cs \<chi>) =
     map_prod (map itab) (eemb IxNone None) (eeval j ts (dabs db) (EKernel n ks cs \<chi>))"
| "ieval j ts db (ELetRec p m lin \<phi> \<psi> i ybuf) =
     (let (ys0, \<phi>0) = ieval j ts (Mapping.update (p, m) [] db) \<phi>;
          (xs, i, ybuf, w) =
            (if isize \<phi>0 \<noteq> isize \<phi> then ([], i, ybuf, IWrap \<phi>)
             else letrec_meval0 lin
               (\<lambda>ts db w. map_prod (map iset) IWrap (ieval j ts (demb db) (unwrap w)))
               j (p, m) i (ybuf @ map iset ys0) [] (Mapping.map_values (\<lambda>_ _. []) db) (IWrap \<phi>0));
          (ys, \<psi>) = ieval j ts (Mapping.update (p, m) (map itab xs) db) \<psi>
      in (ys, ELetRec p m lin (unwrap w) \<psi> i ybuf))"
| "ieval j ts db (EAndRelease pl \<alpha> dbuf1 dags \<phi> \<psi> xbuf2 nts t daux) =
     (let (as, \<alpha>') = ieval j ts db \<alpha>; (xs, \<phi>') = ieval j ts db \<phi>;
          (ys, \<psi>') = ieval j ts db \<psi>;
          (daux', dbuf2', nt, nts') = mebuf2t_take (\<lambda>l r u ax. rw_update dags u l r ax) daux
            (mebuf2_add (map iset xs) (map iset ys) xbuf2) t (nts @@ ts);
          (ws, daux'') = rw_eval dags nt daux';
          (zs, dbuf1') = mebuf2_take (\<lambda>r1 r2. case r2 of None \<Rightarrow> r1
            | Some z \<Rightarrow> gbin_join pl r1 True z) (mebuf2_add (map iset as) ws dbuf1)
      in (map itab zs, EAndRelease pl \<alpha>' dbuf1' dags \<phi>' \<psi>' dbuf2' nts' nt daux''))"
  by pat_completeness (simp_all only: prod.inject geformula.inject geformula.distinct simp_thms)
termination
  by (relation "measure (\<lambda>(_, _, _, \<phi>). isize \<phi>)")
    (auto simp: size_iwrap_def intro: isize_mem)

subsection \<open>Forgetting the indices\<close>

lemma mbuf_t_map_code[code]: "mbuf_t_map f (MBuf2_t q) = mbuf_t_empty @@ map f (linearize q)"
  by transfer simp

lemma mbuf_t_map_append[simp]: "mbuf_t_map f (b @@ xs) = mbuf_t_map f b @@ map f xs"
  by transfer simp

lemma mbuf_t_map_Cons[simp]: "mbuf_t_map f (mbuf_t_Cons x b) = mbuf_t_Cons (f x) (mbuf_t_map f b)"
  by transfer simp

lemma mbuf_t_map_empty[simp]: "mbuf_t_map f mbuf_t_empty = mbuf_t_empty"
  by transfer simp

lemma mbuf_t_is_empty_map[simp]: "mbuf_t_is_empty (mbuf_t_map f b) = mbuf_t_is_empty b"
  by transfer simp

lemma ib2_add[simp]: "ib2 (mebuf2_add xs ys b) = mebuf2_add (map iset xs) (map iset ys) (ib2 b)"
  by (cases b) (simp add: ib2_def)

lemma map_eabs[simp]: "map eabs (map snd R) = map (eabs \<circ> snd) R"
  by simp

lemma map_iset_itab[simp]: "map (iset \<circ> itab) X = X" "map (\<lambda>x. iset (itab x)) X = X"
  by (simp_all add: map_idI)

end
