(*<*)
theory Indexed_Eval
  imports Exec_Formula Indexed_Views
begin
(*>*)



section \<open>Evaluation over indexed tables\<close>

text \<open>The evaluator works on indexed tables and views of them: a join probes an operand's index
  (@{const vjoin}), the operators that compute a table from another one keep its clusterings, and a
  union or an anti-join is built only if its consumer reads it as a whole.\<close>

subsection \<open>Indexed formulas\<close>

type_synonym ibuf2 = "view mbuf_t \<times> view mbuf_t"
type_synonym ibufn = "view mbuf_t list"

text \<open>Some nodes carry requests for the tables they keep.  A window's table gets the clusterings that
  its consumers ask for, and so does a table that enters the buffer of a pinned join operand (below).
  A union or a join also carries a note (@{text use}) of whether it has use for clusterings of its
  operands and of the positions of those that it should read as a whole, and a flag that tells
  whether its own result is built.\<close>

type_synonym use = "bool option \<times> nat list"
type_synonym iebuf2 = "((use \<times> bool) \<times> ireq list \<times> ireq list) \<times> ibuf2"
type_synonym iebufn = "((use \<times> bool) \<times> ireq list list) \<times> ibufn"
type_synonym ieformula =
  "(iebuf2, iebufn, event_data table mbuf_t \<times> event_data table option mbuf_t, ireq list \<times> iudsaux_x,
    ireq list \<times> iuduaux_x, view mbuf_t, view option) geformula"

text \<open>The body of a freeze and that of a recursive definition are evaluated over indexed tables like the formula after @{text IN}, each replay or round from the same
  state: a recursive definition's windows keep their indices across the rounds and the time points.\<close>

text \<open>The loops of freezes and recursive definitions compare a body's size before and after an
  evaluation (@{const letrec_meval0}); they run on a wrapper with this size.\<close>

fun isize :: "ieformula \<Rightarrow> nat" where
  "isize EFail = 0"
| "isize (ERel rel) = 0"
| "isize (EPredS e1 a1) = 0"
| "isize (EPredM e2 a2 tms cs) = 0"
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
| "isize (ETP mt5 i5) = 0"
| "isize (ETS mt6) = 0"
| "isize (ELet p7 m7 \<phi> \<psi>) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (EFrz p13 m13 \<phi> \<psi> a13 b13 c13 d13 \<chi>1 e13 f13 g13 h13 i13 j13 k13 l13 \<chi>2 n13 o13 \<chi>3 \<chi>4) =
     isize \<phi> + isize \<psi> + isize \<chi>1 + isize \<chi>2 + isize \<chi>3 + isize \<chi>4 + Suc 0"
| "isize (ELetPast p14 m14 \<phi> \<psi> i14 buf14) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (ETrigger dags8 pls8 \<phi> \<psi> tbuf8 nts8 aux8) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (ERelease dags9 msk9 \<phi> \<psi> rbuf nts9 t9 aux9) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (EAndTrigger pl10 \<alpha> abuf dags10 \<phi> \<psi> tbuf10 nts10 aux10) = isize \<alpha> + isize \<phi> + isize \<psi> + Suc 0"
| "isize (EMatchP m11 I11 mr11 mrs11 pls11 Ld11 nbuf11 nts11 aux11) = sum_list (map (\<lambda>x. Suc (isize x)) Ld11) + Suc 0"
| "isize (EMatchF m12 I12 mr12 mrs12 pls12 Ld12 nbuf12 nts12 t12 aux12) = sum_list (map (\<lambda>x. Suc (isize x)) Ld12) + Suc 0"
| "isize (ELetRec p16 m16 l16 \<phi> \<psi> i16 b16) = isize \<phi> + isize \<psi> + Suc 0"
| "isize (EAndRelease pl17 \<alpha> abuf dags17 \<phi> \<psi> rbuf17 nts17 t17 aux17) = isize \<alpha> + isize \<phi> + isize \<psi> + Suc 0"

lemma size_list_sum_list: "size_list f xs = sum_list (map (\<lambda>x. Suc (f x)) xs)"
  by (induct xs) simp_all

lemma isize_mem: "x \<in> set Ld \<Longrightarrow> isize x < Suc (sum_list (map (\<lambda>x. Suc (isize x)) Ld))"
  by (induct Ld) auto

datatype (plugins del: size) iwrap = IWrap (unwrap: ieformula)

instantiation iwrap :: size
begin

definition size_iwrap :: "iwrap \<Rightarrow> nat" where
  "size_iwrap w = isize (unwrap w)"

instance ..

end

text \<open>Initially, the buffers are empty, nothing is asked, and every union and every join builds its
  result.\<close>

definition ibuf2_init :: iebuf2 where
  "ibuf2_init = ((((None, [0, 1]), True), [], []), (mbuf_t_empty, mbuf_t_empty))"

definition ibufn_init :: "nat \<Rightarrow> iebufn" where
  "ibufn_init n = ((((None, [0..<n]), True), []), map (\<lambda>_. mbuf_t_empty) [0..<n])"

subsection \<open>Index requests\<close>

text \<open>What a node's consumer asks of its table is a pair (@{text req}): how it reads the table, and
  the clusterings in which it looks tuples up.  It may only look into the table (@{text Look}), or it
  is a join for which look-ups in a view cost more than they save, and which wants the table built
  (@{text Build}), or it reads the whole table (@{text Whole}).  A table with several consumers is
  built unless all of them only look into it.  A join looks into both operands, an operator that computes a
  table by a key asks for the clustering by that key with its derived table, and an operator that
  keeps most of a table passes on what it is asked.\<close>

datatype read = Look | Build | Whole

fun join_read :: "read \<Rightarrow> read \<Rightarrow> read" where
  "join_read Look r = r"
| "join_read r Look = r"
| "join_read Build Build = Build"
| "join_read r r' = Whole"

type_synonym req = "read \<times> ireq list"

abbreviation whole :: req where
  "whole \<equiv> (Whole, [])"

text \<open>The indices of a join's operands are in vain while the join looks no tuples up, because one of
  its operands stays empty.  A join's note says whether it has looked tuples up since the requests were
  last computed (@{const None} if it has joined no time point since).  If it has not, the join stops
  asking for the clusterings, and a window forgets them at its next count (@{const wtune}).  It
  still does not read the whole tables, so an operator below it that computes its table by a key
  keeps that table.  A union's note says whether it asks for clusterings (@{text keeps} below).\<close>

definition asks :: "use \<Rightarrow> bool" where
  "asks u \<longleftrightarrow> fst u \<noteq> Some False"

text \<open>A join looks tuples up where all its positive operands (the first @{term n}) and at least two
  operands in total have tuples, as far as the tables below them tell.  A table that was built from a
  view counts like the view, even if it is empty.\<close>

definition looks_up :: "nat \<Rightarrow> view list \<Rightarrow> bool" where
  "looks_up n Vs = (let ne = (\<lambda>V. \<not> vnone V \<or> 1 < vweight V)
     in list_all ne (take n Vs) \<and> 2 \<le> length (filter ne Vs))"

text \<open>The second part of the note names the operands that should be built, once for all their
  consumers, because the join would compute them itself or visit too many tables.  Such an operand
  is a view of several tables, or it was built from one; as built tables carry their origin, the
  answer hardly depends on whether the operand is built already.  There are four cases.  The last three
  concern the joins that look tuples up: those with several positive operands, and an anti-join that is
  built.
  \begin{itemize}
  \item The operand has an aggregation and no key to probe it by, or it is negated.  Then all of its
    groups are computed.
  \item A look-up needs clusterings that the view lacks.  If the join probes the operand by no key
    (@{term qs} has the masks), this concerns only an operand that is a table: then an operator
    below has computed it from the view's tuples.
  \item The look-ups visit too many tables.  There are at most as many as the smallest positive
    operand has tuples, each one visits all tables of the view, and copying a tuple costs about as
    much as four of these visits.  Below eight tables the test always fails, as the operand itself is
    not smaller than the smallest one.  A look-up in an aggregation reads whole groups, which counts as
    much as sixteen tables.  So at most a quarter of the groups may be looked up.
  \item The multi-way join of three or more operands counts their tuples up to 64.  If a view has
    fewer, all its tables are read.  An aggregation is counted by its groups, which takes less time than
    building the table below it.
  \end{itemize}\<close>

definition costly :: "bool \<Rightarrow> nat \<Rightarrow> bool list list list \<Rightarrow> view list \<Rightarrow> nat \<Rightarrow> bool" where
  "costly w n qs Vs i = (let V = Vs ! i; m = vweight V; a = vaggs V; k = m div 4 + (if a then 4 else 0);
       probed = (i < length qs \<and> qs ! i \<noteq> []) in 1 < m \<and>
     (a \<and> (if i < n then 1 < n \<and> \<not> probed else 0 < n)
      \<or> (1 < n \<or> n = 1 \<and> w) \<and>
       (vbare V \<and> (probed \<or> (case V of VTab _ _ \<Rightarrow> True | _ \<Rightarrow> False))
        \<or> 1 < k \<and> \<not> few k (\<lambda>r. foldr max (map (\<lambda>W. leaves_room r W) (take n Vs)) 0) (\<lambda>r. groups_room None r V)
        \<or> 3 \<le> n \<and> i < n \<and> (case V of VAgg _ _ \<Rightarrow> False | _ \<Rightarrow> 0 < vroom 64 V))))"

definition heavy :: "view \<Rightarrow> bool" where
  "heavy V \<longleftrightarrow> max_weight < vweight V"

fun built :: "bool \<Rightarrow> view \<Rightarrow> view" where
  "built w (VTab a A) = VTab a A"
| "built w V = (if w \<or> heavy V then vbuild V else V)"

text \<open>A union keeps the clusterings of an operand if the other one has at most a sixteenth of its
  tuples (@{const iunion}).\<close>

definition keeps :: "view list \<Rightarrow> bool" where
  "keeps Vs \<longleftrightarrow> vfew 16 (Vs ! 0) (Vs ! 1) \<or> vfew 16 (Vs ! 1) (Vs ! 0)"

text \<open>What a node has done at a time point is added to its note, where @{term V} is the result from the
  operands @{term Vs}, the first @{term n} of them positive ones of a join (none for a union), and
  @{term w} is the node's flag.  An anti-join looks nothing up unless its result is built.  If the
  result exceeds @{const max_weight}, all operands should be built.  Operands that are no
  views and were not built from one are never worth noting, so that a join of such operands that has
  looked tuples up keeps its note without further tests.  A union compares its operands
  once, and only if it is built: otherwise the look-ups in it need the clusterings of its operands.\<close>

fun noted :: "bool \<Rightarrow> nat \<Rightarrow> bool list list list \<Rightarrow> view list \<Rightarrow> view \<Rightarrow> use \<Rightarrow> use" where
  "noted w n qs Vs V (b, c) =
     (let plain = list_all (\<lambda>V. case V of VTab None _ \<Rightarrow> True | _ \<Rightarrow> False) Vs in
      if plain \<and> b = Some True then (b, c)
      else let u = (if 0 < n then looks_up n Vs else if b = None then w \<longrightarrow> keeps Vs else b = Some True)
      in (Some (b = Some True \<or> u),
        if plain then c
        else let h = heavy V in
          filter (\<lambda>i. i \<in> set c \<or> h \<or> u \<and> costly w n qs Vs i) [0..<length Vs]))"

definition mask_req :: "bool list list \<Rightarrow> ireq list \<Rightarrow> ireq list" where
  "mask_req = fold (\<lambda>msk. req_ins (IReq (KProj msk) None))"

text \<open>An operator that computes its table by a key needs no clustering if the table is read as a
  whole and nothing is looked up in it.\<close>

fun key_req :: "tkey \<Rightarrow> req \<Rightarrow> req" where
  "key_req f (r, q) = (r, if r = Whole \<and> q = [] then [] else [IReq f (Some q)])"

text \<open>A union or an anti-join that is built keeps the clusterings of its operands, but a union of
  tables of similar sizes does not, and then asks for none.  One that is not built applies the selections
  and aggregations above it after a look-up.  So its operands need the clusterings that are asked of the
  selections, and for those that are asked of an aggregation the clusterings by the group columns
  (@{text gclus}).  The note @{term u} may want the operand built.  A join's operand may keep an
  aggregation, too (@{const vkept}): then @{term j} is true.\<close>

definition gclus :: "eaggp \<Rightarrow> ireq list \<Rightarrow> ireq list" where
  "gclus p q = concat (map (\<lambda>r. case r of
     IReq (KProj msk) _ \<Rightarrow> if gclu p msk then [IReq (KProj (gmask p msk)) None] else []
   | _ \<Rightarrow> []) q)"

fun unselect :: "ireq \<Rightarrow> ireq list" where
  "unselect (IReq f q) = (let q' = (case q of None \<Rightarrow> [] | Some q \<Rightarrow> concat (map unselect q)) in
     case f of KSel _ \<Rightarrow> q' | KAgg p \<Rightarrow> gclus p q' | _ \<Rightarrow> [IReq f (map_option (\<lambda>_. q') q)])"

fun is_agg_req :: "ireq \<Rightarrow> bool" where
  "is_agg_req (IReq f q) = is_agg f"

fun part_req :: "bool \<Rightarrow> use \<Rightarrow> req \<Rightarrow> req" where
  "part_req j u (r, q) = (let r = (if 0 \<in> set (snd u) then join_read Build r else r) in
     (r, if r = Look then fold req_ins (concat (map unselect q)) (if j then filter is_agg_req q else [])
         else if j \<or> asks u then q else []))"

text \<open>What an aggregation asks of the table below it.  If all look-ups in the result are by group columns
  (@{text looks_agg}), the table need not be built.  A table that can keep the aggregation keeps its
  result.\<close>

definition looks_agg :: "eaggp \<Rightarrow> ireq list \<Rightarrow> bool" where
  "looks_agg p q \<longleftrightarrow> \<not> fst p \<and>
     list_all (\<lambda>r. case r of IReq (KProj msk) _ \<Rightarrow> gclu p msk | _ \<Rightarrow> False) (concat (map unselect q))"

fun agg_req :: "eaggp \<Rightarrow> req \<Rightarrow> req" where
  "agg_req p (r, q) = (if looks_agg p q then r else join_read Build r, [IReq (KAgg p) (Some q)])"

text \<open>What a join asks of the operand at position @{term i}.\<close>

definition probe_req :: "use \<Rightarrow> nat \<Rightarrow> bool list list \<Rightarrow> req" where
  "probe_req u i msks = (if i \<in> set (snd u) then Build else Look, if asks u then mask_req msks [] else [])"

text \<open>A join's left operand, where @{term rq} is what the operand is asked for as a part of the
  result.  An anti-join that is built, or that may keep an aggregation, finds the tuples that it
  removes by the clustering.\<close>

fun req_l :: "use \<Rightarrow> ejoin_plan \<Rightarrow> bool \<Rightarrow> req \<Rightarrow> req" where
  "req_l u EJEmp pos rq = rq"
| "req_l u pl True rq = probe_req u 0 (jreq_l pl)"
| "req_l u (EJSub msk) False (r, q) =
     (r, if (r \<noteq> Look \<or> list_ex is_agg_req q) \<and> asks u then mask_req [msk] q else q)"
| "req_l u pl False rq = rq"

definition req_r :: "use \<Rightarrow> nat \<Rightarrow> ejoin_plan \<Rightarrow> req" where
  "req_r u i pl = probe_req u i (jreq_r pl)"

text \<open>A single positive operand is the result of the join up to the tuples that the negated ones
  remove.\<close>

definition ands_req :: "use \<Rightarrow> join_plan \<Rightarrow> ejoin_plan list \<Rightarrow> req \<Rightarrow> nat \<Rightarrow> req list" where
  "ands_req u ps ns rq n = take n ((case fst ps of
       [_] \<Rightarrow> [fold (\<lambda>pl. req_l u pl False) ns rq]
     | qs \<Rightarrow> map2 (probe_req u) [0..<length qs] qs) @
     map2 (req_r u) [length (fst ps)..<length (fst ps) + length ns] ns @ replicate n whole)"

lemma length_ands_req[simp]: "length (ands_req u ps ns rq n) = n"
  by (simp add: ands_req_def)

type_synonym req_env = "((Formula.name \<times> nat) \<times> req) list"

fun env_ins :: "(Formula.name \<times> nat) \<times> req \<Rightarrow> req_env \<Rightarrow> req_env" where
  "env_ins e [] = [e]"
| "env_ins (p, w, q) ((p', w', q') # E) =
     (if p' = p then (p', join_read w w', fold req_ins q q') # E else (p', w', q') # env_ins (p, w, q) E)"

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

definition pred_req :: "Formula.name \<times> nat \<Rightarrow> req \<Rightarrow> req_env" where
  "pred_req p rq = [(p, map_prod id (\<lambda>q. fst (req_take 16 q)) rq)]"

definition env_req :: "req_env \<Rightarrow> Formula.name \<times> nat \<Rightarrow> req" where
  "env_req E p = (case map_of E p of None \<Rightarrow> (Look, []) | Some rq \<Rightarrow> rq)"

text \<open>What a formula whose table is asked for @{term rq} asks of the tables of its predicates.
  For the operands of a node, @{text itune} below must use the same requests.  If the two disagreed,
  the definition of a let would keep the wrong clusterings, which costs time but changes no table.
  The table of a @{text "LET PAST"} predicate is kept over the time points and thus read as a
  whole.\<close>

function (sequential) reqs :: "req \<Rightarrow> ieformula \<Rightarrow> req_env" where
  "reqs rq (EPredS e ar) = pred_req (e, ar) rq"
| "reqs rq (EPredM e ar tms cs) = pred_req (e, ar) (key_req (KMatch tms cs) rq)"
| "reqs rq (EAndRel \<phi> conf) = reqs (key_req (KSel conf) rq) \<phi>"
| "reqs rq (ENeg \<phi>) = reqs whole \<phi>"
| "reqs rq (EExists \<phi> b) = reqs (if b then key_req KTail rq else rq) \<phi>"
| "reqs rq (EAgg g0 \<omega> f k n \<phi>) = reqs (agg_req (g0, \<omega>, f, k, n) rq) \<phi>"
| "reqs rq (EOr \<phi> \<psi> (((u, w), q), buf)) =
     (let rq = part_req False u rq in env_merge (reqs rq \<phi>) (reqs rq \<psi>))"
| "reqs rq (EAnd pl \<phi> pos \<psi> (((u, w), q), buf)) = env_merge
     (reqs (req_l u pl pos (part_req True u rq)) \<phi>) (reqs (req_r u 1 pl) \<psi>)"
| "reqs rq (EPrev I \<phi> first buf nts) = reqs rq \<phi>"
| "reqs rq (ENext I \<phi> first nts) = reqs rq \<phi>"
| "reqs rq (EAnds ps ns Ld (((u, w), q), buf)) = fold env_merge (map (\<lambda>(q, \<phi>). reqs q \<phi>)
     (zip (ands_req u ps ns (part_req True u rq) (length Ld)) Ld)) []"
| "reqs rq (ESince dags \<phi> \<psi> buf aux) = env_merge (reqs whole \<phi>) (reqs whole \<psi>)"
| "reqs rq (EUntil dags msk \<phi> \<psi> buf nts t aux) = env_merge (reqs whole \<phi>) (reqs whole \<psi>)"
| "reqs rq (EAndAssign p t \<phi>) = reqs (key_req (KAssign p t) rq) \<phi>"
| "reqs rq (ETrigger dags pl \<phi> \<psi> buf nts aux) = env_merge (reqs whole \<phi>) (reqs whole \<psi>)"
| "reqs rq (ERelease dags msk \<phi> \<psi> buf nts t aux) = env_merge (reqs whole \<phi>) (reqs whole \<psi>)"
| "reqs rq (EAndTrigger pl \<alpha> abuf dags \<phi> \<psi> buf nts aux) =
     env_merge (reqs whole \<alpha>) (env_merge (reqs whole \<phi>) (reqs whole \<psi>))"
| "reqs rq (EAndRelease pl \<alpha> abuf dags \<phi> \<psi> buf nts t aux) =
     env_merge (reqs whole \<alpha>) (env_merge (reqs whole \<phi>) (reqs whole \<psi>))"
| "reqs rq (EMatchP m I mr mrs pls Ld buf nts aux) = fold env_merge (map (reqs whole) Ld) []"
| "reqs rq (EMatchF m I mr mrs pls Ld buf nts t aux) = fold env_merge (map (reqs whole) Ld) []"
| "reqs rq (ELet p m \<phi> \<psi>) = (let E = reqs rq \<psi> in
     env_merge (reqs (env_req E (p, m)) \<phi>) (filter (\<lambda>e. fst e \<noteq> (p, m)) E))"
| "reqs rq (ELetPast p m \<phi> \<psi> i buf) = (let E = reqs rq \<psi> in
     filter (\<lambda>e. fst e \<noteq> (p, m)) (env_merge (reqs (Whole, snd (env_req E (p, m))) \<phi>) E))"
| "reqs rq (ELetRec p m lin \<phi> \<psi> i buf) =
     filter (\<lambda>e. fst e \<noteq> (p, m)) (env_merge (reqs whole \<phi>) (reqs rq \<psi>))"
| "reqs rq (EFrz p m \<phi> \<psi> jfrz jpsi0 jphi \<alpha>s \<rho> w pR tq rb d po ng lv \<rho>L sx cS \<rho>S \<rho>E) =
     env_merge (reqs whole \<phi>) (filter (\<lambda>e. fst e \<noteq> (p, m)) (reqs rq \<psi>))"
| "reqs rq \<phi> = []"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(_, \<phi>). size \<phi>)")
    (auto dest!: set_zip_rightD intro: size_list_estimation' simp: less_Suc_eq_le)

function imebufn_take :: "(view list \<Rightarrow> 'b \<Rightarrow> 'b) \<Rightarrow> 'b \<Rightarrow> ibufn \<Rightarrow> 'b \<times> ibufn" where
  "imebufn_take f z buf = (if buf = [] \<or> (\<exists>x \<in> set buf. mbuf_t_is_empty x) then (z, buf)
    else imebufn_take f (f (map (the \<circ> fst \<circ> mbuf_t_cases) buf) z) (map (snd \<circ> mbuf_t_cases) buf))"
  by pat_completeness auto
termination
  using size_list_snd_mbuf_t_cases
  by (relation "measure (\<lambda>(_, _, buf). size_list size buf)") (auto simp: comp_def Suc_le_eq size_list_length_diff1)

declare imebufn_take.simps[simp del]

type_synonym idatabase = "(Formula.name \<times> nat, view list) mapping"

definition demb :: "database \<Rightarrow> idatabase" where
  "demb db = Mapping.map_values (\<lambda>_. map (\<lambda>X. vtab X)) db"

subsection \<open>Pins\<close>

text \<open>In a recursive definition's body, a join operand whose tables come only with new time points
  waits in the join's buffer and is joined in every round.  Such an operand is pinned: its table
  gets the clusterings that are asked of it once, when it enters the buffer.  @{text "emen S \<phi>"}
  tells whether @{term \<phi>} may read one of the predicates in @{term S} (the recursive predicate and
  the names a let binds to formulas that read it); where it does not, its tables come only with new
  time points.  The answer affects only which operands are indexed.\<close>

fun emen :: "(Formula.name \<times> nat) list \<Rightarrow> ieformula \<Rightarrow> bool" where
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
| "emen S (ELet p m \<phi> \<psi>) = (emen S \<phi> \<or> emen (removeAll (p, m) S) \<psi>)"
| "emen S \<phi> = (S \<noteq> [])"

text \<open>A positive operand of a multi-way join is pinned if it does not read the predicates but
  another one does.\<close>

definition eands_pins :: "(Formula.name \<times> nat) list \<Rightarrow> req list \<Rightarrow> nat \<Rightarrow>
    ieformula list \<Rightarrow> ireq list list" where
  "eands_pins S rqs npos Ld = (let M = map (emen S) Ld in
     map (\<lambda>k. if k < npos \<and> \<not> M ! k \<and> list_ex id (take npos M) then snd (rqs ! k) else [])
       [0..<length Ld])"

text \<open>The requests of the pinned operands applied to the tables entering the buffers.\<close>

definition ipin1 :: "ireq list \<Rightarrow> view list \<Rightarrow> view list" where
  "ipin1 q xs = (if q = [] then xs else map (\<lambda>V. VTab None (iensure q (imat V))) xs)"

fun ipinl :: "ireq list list \<Rightarrow> view list list \<Rightarrow> view list list" where
  "ipinl (q # qs) (xs # xss) = ipin1 q xs # ipinl qs xss"
| "ipinl qs xss = xss"

subsection \<open>Computing the requests\<close>

text \<open>The requests of a formula, computed top-down from what is asked of its table and from the
  notes of the joins.  The table of a @{text "LET PAST"} predicate that the next time point reads gets
  the clusterings that the formula after @{text IN} and the definition itself ask for.  It also keeps
  those that it was asked for before, as it has no count at which to forget them.  In a recursive
  definition's body, @{term S} are the predicates for @{const emen}; elsewhere it is empty, so that
  nothing is pinned.  Every note starts anew.  The requests affect only speed.\<close>

function (sequential) itune :: "(Formula.name \<times> nat) list \<Rightarrow> req \<Rightarrow> ieformula \<Rightarrow> ieformula" where
  "itune S rq (EAndRel \<phi> conf) = EAndRel (itune S (key_req (KSel conf) rq) \<phi>) conf"
| "itune S rq (ENeg \<phi>) = ENeg (itune [] whole \<phi>)"
| "itune S rq (EExists \<phi> b) = EExists (itune S (if b then key_req KTail rq else rq) \<phi>) b"
| "itune S rq (EAgg g0 \<omega> f k n \<phi>) = EAgg g0 \<omega> f k n (itune S (agg_req (g0, \<omega>, f, k, n) rq) \<phi>)"
| "itune S rq (EOr \<phi> \<psi> (((u, _), q), buf)) = (let rq' = part_req False u rq
      in EOr (itune S rq' \<phi>) (itune S rq' \<psi>) ((((None, []), fst rq \<noteq> Look), q), buf))"
| "itune S rq (EAnd pl \<phi> pos \<psi> (((u, _), _), buf)) =
     (let ql = req_l u pl pos (part_req True u rq); qr = req_r u 1 pl; l = emen S \<phi>; r = emen S \<psi>
      in EAnd pl (itune S ql \<phi>) pos (itune S qr \<psi>)
        ((((None, []), fst rq \<noteq> Look), if \<not> l \<and> r then snd ql else [], if l \<and> \<not> r then snd qr else []), buf))"
| "itune S rq (EPrev I \<phi> first buf nts) = EPrev I (itune [] rq \<phi>) first buf nts"
| "itune S rq (ENext I \<phi> first nts) = ENext I (itune [] rq \<phi>) first nts"
| "itune S rq (EAnds ps ns Ld (((u, _), _), buf)) =
     (let qs = ands_req u ps ns (part_req True u rq) (length Ld)
      in EAnds ps ns (map (\<lambda>(q, \<phi>). itune S q \<phi>) (zip qs Ld))
        ((((None, []), fst rq \<noteq> Look), eands_pins S qs (length (fst ps)) Ld), buf))"
| "itune S rq (ESince dags \<phi> \<psi> buf (q, aux)) =
     ESince dags (itune [] whole \<phi>) (itune [] whole \<psi>) buf (snd rq, aux)"
| "itune S rq (EUntil dags msk \<phi> \<psi> buf nts t (q, aux)) =
     EUntil dags msk (itune [] whole \<phi>) (itune [] whole \<psi>) buf nts t (snd rq, aux)"
| "itune S rq (EAndAssign p t \<phi>) = EAndAssign p t (itune S (key_req (KAssign p t) rq) \<phi>)"
| "itune S rq (ELet p m \<phi> \<psi>) = ELet p m (itune S (env_req (reqs rq \<psi>) (p, m)) \<phi>)
     (itune (if emen S \<phi> then (p, m) # S else removeAll (p, m) S) rq \<psi>)"
| "itune S rq (ELetPast p m \<phi> \<psi> i buf) =
     (let E = reqs rq \<psi>; E' = env_merge (reqs (Whole, snd (env_req E (p, m))) \<phi>) E;
          R = snd (env_req E' (p, m))
      in ELetPast p m (itune [] (Whole, R) \<phi>) (itune [] rq \<psi>) i
        (map_option (\<lambda>V. VTab None (iextend R (imat V))) buf))"
| "itune S rq (ELetRec p m lin \<phi> \<psi> i buf) =
     ELetRec p m lin (itune [(p, m)] whole \<phi>) (itune [] rq \<psi>) i buf"
| "itune S rq (ETrigger dags pls \<phi> \<psi> buf nts aux) =
     ETrigger dags pls (itune [] whole \<phi>) (itune [] whole \<psi>) buf nts aux"
| "itune S rq (ERelease dags msk \<phi> \<psi> buf nts t aux) =
     ERelease dags msk (itune [] whole \<phi>) (itune [] whole \<psi>) buf nts t aux"
| "itune S rq (EAndTrigger pl \<alpha> abuf dags \<phi> \<psi> buf nts aux) =
     EAndTrigger pl (itune [] whole \<alpha>) abuf dags (itune [] whole \<phi>) (itune [] whole \<psi>) buf nts aux"
| "itune S rq (EAndRelease pl \<alpha> abuf dags \<phi> \<psi> buf nts t aux) =
     EAndRelease pl (itune [] whole \<alpha>) abuf dags (itune [] whole \<phi>) (itune [] whole \<psi>) buf nts t aux"
| "itune S rq (EMatchP m I mr mrs pls Ld buf nts aux) =
     EMatchP m I mr mrs pls (map (itune [] whole) Ld) buf nts aux"
| "itune S rq (EMatchF m I mr mrs pls Ld buf nts t aux) =
     EMatchF m I mr mrs pls (map (itune [] whole) Ld) buf nts t aux"
| "itune S rq \<phi> = \<phi>"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(_, _, \<phi>). size \<phi>)")
    (auto dest!: set_zip_rightD intro: size_list_estimation' simp: less_Suc_eq_le)

subsection \<open>Evaluator\<close>

text \<open>The loops of freezes and recursive definitions exchange tables without indices with the body.\<close>

definition iset_run :: "view list \<times> ieformula \<Rightarrow> event_data table list \<times> iwrap" where
  "iset_run = map_prod (map vset) IWrap"

text \<open>A freeze looks at few of the results of the replays of its body.  So the results of a Since at the
  top of the body are only read when the freeze does (@{text irun}).\<close>

datatype lview = LTab utable | LRead args iudsaux_x

fun lset :: "lview \<Rightarrow> utable" where
  "lset (LTab X) = X"
| "lset (LRead args aux) = iset (iudsx_result args aux)"

definition irun :: "(ieformula \<Rightarrow> view list \<times> ieformula) \<Rightarrow> ts list \<Rightarrow> ieformula \<Rightarrow> lview list \<times> iwrap" where
  "irun ev ts e = (case e of
     ESince args \<phi> \<psi> buf (rq, aux) \<Rightarrow>
       (let (xs, \<phi>') = ev \<phi>; (ys, \<psi>') = ev \<psi>;
            (zs, buf', aux') = iuedsx_eval_since LRead rq args []
              (mebuf2S_add (map vset xs) (map vset ys) ts buf) aux
        in (zs, IWrap (ESince args \<phi>' \<psi>' buf' (rq, aux'))))
   | _ \<Rightarrow> (let (xs, e') = ev e in (map (LTab \<circ> vset) xs, IWrap e')))"

lemma irun_cong[fundef_cong]:
  "ts = ts' \<Longrightarrow> e = e' \<Longrightarrow> (\<And>\<phi>. isize \<phi> \<le> isize e' \<Longrightarrow> ev \<phi> = ev' \<phi>) \<Longrightarrow> irun ev ts e = irun ev' ts' e'"
  by (cases e') (simp_all add: irun_def)

text \<open>The copies of the separable mode are not replayed but continue, and all their results are read.\<close>

definition frz_index :: "('a, 't) frz_sep \<Rightarrow> ieformula \<Rightarrow> ieformula" where
  "frz_index sx e = (case sx of FSSep _ _ _ _ _ _ _ _ \<Rightarrow> map_since (\<lambda>args. apsnd (iudsx_index args)) e | _ \<Rightarrow> e)"

definition lops :: "('a, utable) frz_ops \<Rightarrow> ('a, lview) frz_ops" where
  "lops ops = FrzOps (\<lambda>y z \<alpha>. LTab (fo_cmb ops (lset y) (lset z) \<alpha>)) (fo_un ops) (fo_fr ops) (fo_cd ops)
     (fo_emp ops) (fo_smp ops)"

text \<open>@{const meprev_next} on indexed tables, tail-recursive.\<close>

fun iprev_next :: "\<I> \<Rightarrow> view mbuf_t \<Rightarrow> ts mbuf_t \<Rightarrow> view list \<Rightarrow>
    view list \<times> view mbuf_t \<times> ts mbuf_t" where
  "iprev_next I xs ts zs = (case mbuf_t_cases xs of (None, xs') \<Rightarrow> (rev zs, mbuf_t_empty, ts)
  | (Some x, xs') \<Rightarrow> (case mbuf_t_cases ts of (None, ts') \<Rightarrow> (rev zs, x ## xs', mbuf_t_empty)
  | (Some t, ts') \<Rightarrow> (case mbuf_t_cases ts' of (None, ts'') \<Rightarrow> (rev zs, x ## xs', t ## mbuf_t_empty)
  | (Some t', ts'') \<Rightarrow>
      iprev_next I xs' (t' ## ts'') ((if mem I (t' - t) then x else vtab {}) # zs))))"

declare iprev_next.simps[simp del]

text \<open>What a union or a binary join puts out for a time point: the result and the change of the
  note.\<close>

definition inode :: "bool \<Rightarrow> nat \<Rightarrow> bool list list list \<Rightarrow> (view \<Rightarrow> view \<Rightarrow> view) \<Rightarrow> view \<Rightarrow> view \<Rightarrow>
    view \<times> (use \<Rightarrow> use)" where
  "inode w n qs op V W = (let U = op V W in (built w U, noted w n qs [V, W] U))"

text \<open>The definition of a @{text "LET PAST"} or @{text "LET REC"} predicate is evaluated by
  @{text ieval} itself, in the rounds of @{const letpast_meval0} and @{const letrec_meval0} on the
  wrapper @{typ iwrap}.  A recursive definition is evaluated once before its rounds, with the
  database as it is, so that its tables keep their clusterings.  The rounds of a @{text "LET PAST"}
  read their own tables, which are thus built.\<close>

declare letrec_meval0_cong[fundef_cong]

function (sequential) ieval :: "nat \<Rightarrow> ts list \<Rightarrow> idatabase \<Rightarrow> ieformula \<Rightarrow> view list \<times> ieformula" where
  "ieval j ts db EFail = ([], EFail)"
| "ieval j ts db (ERel rel) = (replicate (length ts) (vtab rel), ERel rel)"
| "ieval j ts db (EPredS e ar) =
     (case Mapping.lookup db (e, ar) of
         None \<Rightarrow> replicate (length ts) (vtab {})
       | Some xs \<Rightarrow> xs, EPredS e ar)"
| "ieval j ts db (EPredM e ar tms cs) =
     (case Mapping.lookup db (e, ar) of
         None \<Rightarrow> replicate (length ts) (vtab {})
       | Some xs \<Rightarrow> map (vview (KMatch tms cs)) xs, EPredM e ar tms cs)"
| "ieval j ts db (EAndRel \<phi> conf) =
     (let (xs, \<phi>') = ieval j ts db \<phi>
      in (map (vview (KSel conf)) xs, EAndRel \<phi>' conf))"
| "ieval j ts db (ENeg \<phi>) =
     (let (xs, \<phi>') = ieval j ts db \<phi>
      in (map (\<lambda>r. vtab (if vset r = {} then {[]} else {})) xs, ENeg \<phi>'))"
| "ieval j ts db (EExists \<phi> drop0) =
     (let (xs, \<phi>') = ieval j ts db \<phi>
      in (if drop0 then map (vview KTail) xs else xs, EExists \<phi>' drop0))"
| "ieval j ts db (EAgg g0 \<omega> f k pos \<phi>) =
     (let (xs, \<phi>') = ieval j ts db \<phi>
      in (map (vview (KAgg (g0, \<omega>, f, k, pos))) xs, EAgg g0 \<omega> f k pos \<phi>'))"
| "ieval j ts db (EOr \<phi> \<psi> (((u, w), q), buf)) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          (zs, buf') = mebuf2_take (inode w 0 [] VOr) (mebuf2_add xs ys buf)
      in (map fst zs, EOr \<phi>' \<psi>' (((fold snd zs u, w), q), buf')))"
| "ieval j ts db (EAnd pl \<phi> pos \<psi> (((u, w), q), buf)) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          (zs, buf') = mebuf2_take (inode w (if pos then 2 else 1)
            (if pos then [jreq_l pl, jreq_r pl] else []) (\<lambda>V W. vjoin pl V pos W))
            (mebuf2_add (ipin1 (fst q) xs) (ipin1 (snd q) ys) buf)
      in (map fst zs, EAnd pl \<phi>' pos \<psi>' (((fold snd zs u, w), q), buf')))"
| "ieval j ts db (EPrev I \<phi> first buf nts) =
     (let (xs, \<phi>') = ieval j ts db \<phi>
      in if first \<and> ts = [] then ([], EPrev I \<phi>' True (buf @@ xs) (nts @@ ts))
      else let (zs, buf', nts') = iprev_next I (buf @@ xs) (nts @@ ts) []
        in (if first then vtab {} # zs else zs, EPrev I \<phi>' False buf' nts'))"
| "ieval j ts db (ENext I \<phi> first nts) =
     (let (xs, \<phi>') = ieval j ts db \<phi>;
          (xs, first') = (case (xs, first) of (_ # xs', True) \<Rightarrow> (xs', False) | a \<Rightarrow> a);
          (zs, _, nts') = iprev_next I (mbuf_t_empty @@ xs) (nts @@ ts) []
      in (zs, ENext I \<phi>' first' nts'))"
| "ieval j ts db (EAnds ps ns Ld (((u, w), pins), dbuf)) =
     (let R = map (ieval j ts db) Ld;
          ((zs, u'), dbuf') = imebufn_take (\<lambda>Vs (zs, u). let V = vmulti_join ps ns Vs in
              (zs @@ [built w V], noted w (length (fst ps)) (fst ps) Vs V u)) (mbuf_t_empty, u)
            (List.map2 (@@) dbuf (ipinl pins (map fst R)))
      in (Rep_mbuf_t zs, EAnds ps ns (map snd R) (((u', w), pins), dbuf')))"
| "ieval j ts db (ESince dags \<phi> \<psi> buf (rq, aux)) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          (zs, buf', aux') = iuedsx_eval_since iudsx_result rq dags []
            (mebuf2S_add (map vset xs) (map vset ys) ts buf) aux
      in (map (VTab None) zs, ESince dags \<phi>' \<psi>' buf' (rq, aux')))"
| "ieval j ts db (EUntil dags msk \<phi> \<psi> buf nts t (rq, aux)) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          (aux', buf', nt, nts') = mebuf2t_take
            (\<lambda>l r t aux. iudux_tune rq (iudux_add_new dags msk l r t aux)) aux
            (mebuf2_add (map vset xs) (map vset ys) buf) t (nts @@ ts);
          (zs, aux'') = iudux_eval dags nt aux'
      in (map (VTab None) zs, EUntil dags msk \<phi>' \<psi>' buf' nts' nt (rq, aux'')))"
| "ieval j ts db (EAndAssign p t \<phi>) =
     (let (xs, \<phi>') = ieval j ts db \<phi> in (map (vview (KAssign p t)) xs, EAndAssign p t \<phi>'))"
| "ieval j ts db (ETP mt i) =
     (map (\<lambda>x. vtab (umtrm mt (EInt (integer_of_nat x)))) [i..<j], ETP mt j)"
| "ieval j ts db (ETS mt) = (map (\<lambda>x. vtab (umtrm mt (EInt (integer_of_nat x)))) ts, ETS mt)"
| "ieval j ts db (ELet p m \<phi> \<psi>) =
     (let (xs, \<phi>') = ieval j ts db \<phi>;
          (ys, \<psi>') = ieval j ts (Mapping.update (p, m) xs db) \<psi>
      in (ys, ELet p m \<phi>' \<psi>'))"
| "ieval j ts db (EFrz p m \<phi> \<psi> jfrz jpsi0 jphi \<alpha>s \<rho> w pR tq rb d po ng lv \<rho>L sx cS \<rho>S \<rho>E) =
     (let (Vs, \<phi>') = ieval j ts db \<phi>; xs = map vset Vs;
          db0 = Mapping.update (p, m) [] db;
          (zs0, \<psi>') = ieval j ts db0 \<psi>;
          (rs, \<rho>') = irun (ieval j ts db0) ts \<rho>;
          \<rho>0 = (if size \<rho>' = isize \<rho> then \<rho>' else IWrap \<rho>);
          zs0_out = drop (jfrz - jpsi0) zs0;
          jfrz' = jfrz + length zs0_out;
          \<alpha>s1 = drop (jfrz - jphi + length zs0_out) (\<alpha>s @ xs);
          lr = (case lv of None \<Rightarrow> None | Some g \<Rightarrow>
            if zs0_out = [] \<and> \<alpha>s1 \<noteq> []
            then Some (g, irun (ieval j ts (Mapping.update (p, m) (replicate (length ts) (vtab (hd \<alpha>s1))) db)) ts \<rho>L)
            else None);
          fd = (case sx of FSSep L _ _ _ _ _ _ _ \<Rightarrow>
              Some (irun (ieval j ts (Mapping.update (p, m) (replicate (length ts) (vtab L)) db)) ts \<rho>S,
                irun (ieval j ts (Mapping.update (p, m) (replicate (length ts) (vtab {})) db)) ts \<rho>E)
            | _ \<Rightarrow> None);
          (ys, \<alpha>s', lv', (r, w', pR', tq', rb'), sx', rS, rE) =
            frz_step size (\<lambda>ts db w. irun (ieval j ts (demb db)) ts (unwrap w)) (lops (frz_kops m cS)) (p, m)
              (Mapping.map_values (\<lambda>_ _. []) db) (frz_fill ng (\<alpha>s @ xs)) d po j jfrz' \<alpha>s1 xs lr fd
              (map_frz_sep id LTab sx) (IWrap \<rho>S) (IWrap \<rho>E)
              (\<rho>0, w, pR + length rs, if d = \<infinity> then [] else tq @ ts,
                drop (min jfrz' (pR + length rs) - (pR - length rb)) (map LTab rb @ rs));
          lv'' = (if po then None else lv')
      in (zs0_out @ map (\<lambda>y. vtab (lset y)) ys,
        EFrz p m \<phi>' \<psi>' (jfrz' + length ys) (jpsi0 + length zs0) (jphi + length xs) \<alpha>s' (unwrap r) w' pR' tq'
          (map lset rb') d po ng (frz_keep_lv lv'' (IWrap \<rho>L)) (unwrap (frz_keep_st lv'' (IWrap \<rho>L)))
          (map_frz_sep id lset sx') cS (frz_index sx' (unwrap rS)) (frz_index sx' (unwrap rE))))"
| "ieval j ts db (ELetPast p m \<phi> \<psi> i buf) =
     (let (xs, i', buf, w) = letpast_meval0 (\<lambda>ts db w. map_prod (map (\<lambda>V. VTab None (imat V))) IWrap
            (ieval j ts db (unwrap w)))
            j i [] (list_of_option buf) (p, m) ts db (IWrap \<phi>);
          (ys, \<psi>) = ieval j ts (Mapping.update (p, m) xs db) \<psi>
      in (ys, ELetPast p m (unwrap w) \<psi> i' buf))"
| "ieval j ts db (ETrigger dags pl \<phi> \<psi> dbuf nts daux) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          ((zs, daux'), dbuf', nts') = mebuf2T_take (\<lambda>r1 r2 t (zs, ax).
            let ax = tw_update dags t r1 r2 ax
            in (zs @ [tw_result ax], ax)) ([], daux)
            (mebuf2_add (map vset xs) (map vset ys) dbuf) (nts @@ ts)
      in (map (\<lambda>X. vtab X) zs, ETrigger dags pl \<phi>' \<psi>' dbuf' nts' daux'))"
| "ieval j ts db (EAndTrigger pl \<alpha> dbuf1 dags \<phi> \<psi> xbuf2 nts daux) =
     (let (as, \<alpha>') = ieval j ts db \<alpha>; (xs, \<phi>') = ieval j ts db \<phi>;
          (ys, \<psi>') = ieval j ts db \<psi>;
          ((ws, daux'), dbuf2', nts') = mebuf2T_take (\<lambda>r1 r2 t (ws, ax).
            let ax = tw_update dags t r1 r2 ax
            in (ws @ [if tw_empty ax then None
                      else Some (tw_result ax)], ax)) ([], daux)
            (mebuf2_add (map vset xs) (map vset ys) xbuf2) (nts @@ ts);
          (zs, dbuf1') = mebuf2_take (\<lambda>r1 r2. case r2 of None \<Rightarrow> r1
            | Some z \<Rightarrow> gbin_join pl r1 True z) (mebuf2_add (map vset as) ws dbuf1)
      in (map (\<lambda>X. vtab X) zs, EAndTrigger pl \<alpha>' dbuf1' dags \<phi>' \<psi>' dbuf2' nts' daux'))"
| "ieval j ts db (EMatchP m I mr mrs pls Ld dbuf nts daux) =
     (let R = map (ieval j ts db) Ld;
          ((zs, daux'), dbuf', _, nts') = mebufnt_take (\<lambda>rels t (zs, ax).
             let (z, ax) = gupdate_matchP (map emb_msk pls) I mr mrs rels t ax
             in (zs @@ [z], ax)) (mbuf_t_empty, daux)
             (mebufn_add (map (map vset \<circ> fst) R) dbuf) 0 (nts @@ ts)
      in (map vtab (Rep_mbuf_t zs), EMatchP m I mr mrs pls (map snd R) dbuf' nts' daux'))"
| "ieval j ts db (EMatchF m I mr mrs pls Ld dbuf nts t daux) =
     (let R = map (ieval j ts db) Ld;
          (daux', dbuf', nt, nts') = mebufnt_take
             (\<lambda>rels. gupdate_matchF (map emb_msk pls) I mr mrs rels)
             daux (mebufn_add (map (map vset \<circ> fst) R) dbuf) t (nts @@ ts);
          (zs, daux'') = geval_matchF I mr nt daux'
      in (map (\<lambda>X. vtab X) zs, EMatchF m I mr mrs pls (map snd R) dbuf' nts' nt daux''))"
| "ieval j ts db (ERelease dags msk \<phi> \<psi> buf nts t aux) =
     (let (xs, \<phi>') = ieval j ts db \<phi>; (ys, \<psi>') = ieval j ts db \<psi>;
          (aux', buf', nt, nts') = mebuf2t_take (eraux_update dags msk) aux
            (mebuf2_add (map vset xs) (map vset ys) buf) t (nts @@ ts);
          (zs, aux'') = eraux_eval (args_ivl dags) nt aux'
      in (map (\<lambda>X. vtab X) zs, ERelease dags msk \<phi>' \<psi>' buf' nts' nt aux''))"
| "ieval j ts db (ELetRec p m lin \<phi> \<psi> i ybuf) =
     (let (ys0, \<phi>0) = ieval j ts (Mapping.update (p, m) [] db) \<phi>;
          (xs, i, ybuf, w) =
            (if isize \<phi>0 \<noteq> isize \<phi> then ([], i, ybuf, IWrap \<phi>)
             else letrec_meval0 lin
               (\<lambda>ts db w. iset_run (ieval j ts (demb db) (unwrap w)))
               j (p, m) i (ybuf @ map vset ys0) [] (Mapping.map_values (\<lambda>_ _. []) db) (IWrap \<phi>0));
          (ys, \<psi>) = ieval j ts (Mapping.update (p, m) (map (\<lambda>X. vtab X) xs) db) \<psi>
      in (ys, ELetRec p m lin (unwrap w) \<psi> i ybuf))"
| "ieval j ts db (EAndRelease pl \<alpha> dbuf1 dags \<phi> \<psi> xbuf2 nts t daux) =
     (let (as, \<alpha>') = ieval j ts db \<alpha>; (xs, \<phi>') = ieval j ts db \<phi>;
          (ys, \<psi>') = ieval j ts db \<psi>;
          (daux', dbuf2', nt, nts') = mebuf2t_take (\<lambda>l r u ax. rw_update dags u l r ax) daux
            (mebuf2_add (map vset xs) (map vset ys) xbuf2) t (nts @@ ts);
          (ws, daux'') = rw_eval dags nt daux';
          (zs, dbuf1') = mebuf2_take (\<lambda>r1 r2. case r2 of None \<Rightarrow> r1
            | Some z \<Rightarrow> gbin_join pl r1 True z) (mebuf2_add (map vset as) ws dbuf1)
      in (map (\<lambda>X. vtab X) zs, EAndRelease pl \<alpha>' dbuf1' dags \<phi>' \<psi>' dbuf2' nts' nt daux''))"
  by pat_completeness (simp_all only: prod.inject geformula.inject geformula.distinct simp_thms)
termination
  by (relation "measure (\<lambda>(_, _, _, \<phi>). isize \<phi>)")
    (auto simp: size_iwrap_def intro: isize_mem split: if_splits)

(*<*)
end
(*>*)
