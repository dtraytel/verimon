(*<*)
theory Indexed_Eval
  imports Exec_Eval Indexed_Windows Indexed_Views
begin
(*>*)



section \<open>Evaluation over indexed tables\<close>

text \<open>@{const eeval} over indexed tables and views of them: a join probes an operand's index
  (@{const vjoin}), the operators that compute a table from another one keep its clusterings, and a
  union or an anti-join is built only if its consumer reads it as a whole.  Forgetting the
  clusterings and the views (@{text eabs}) yields the runs of @{const eeval}.\<close>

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
    ireq list \<times> iuduaux_x, view mbuf_t, view option, eformula) geformula"

lift_definition mbuf_t_map :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a mbuf_t \<Rightarrow> 'b mbuf_t" is map .

lemma Rep_mbuf_t_map[simp]: "Rep_mbuf_t (mbuf_t_map f b) = map f (Rep_mbuf_t b)"
  by transfer simp

lemma mbuf_t_map_comp[simp]: "mbuf_t_map f (mbuf_t_map g b) = mbuf_t_map (f \<circ> g) b"
  by transfer simp

lemma mbuf_t_map_id[simp]: "mbuf_t_map (\<lambda>x. x) b = b" "mbuf_t_map id b = b"
  by (transfer, simp)+

definition ib2 :: "ibuf2 \<Rightarrow> uebuf2" where
  "ib2 = map_prod (mbuf_t_map vset) (mbuf_t_map vset)"

definition eb2 :: "uebuf2 \<Rightarrow> ibuf2" where
  "eb2 = map_prod (mbuf_t_map (\<lambda>X. vtab X)) (mbuf_t_map (\<lambda>X. vtab X))"

lemma ib2_eb2[simp]: "ib2 (eb2 b) = b"
  by (cases b) (simp add: ib2_def eb2_def comp_def)

definition ibn :: "ibufn \<Rightarrow> uebufn" where
  "ibn = map (mbuf_t_map vset)"

definition ebn :: "uebufn \<Rightarrow> ibufn" where
  "ebn = map (mbuf_t_map (\<lambda>X. vtab X))"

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
| "eabs (EPrev I1 \<phi> fst1 pbuf nts1) = EPrev I1 (eabs \<phi>) fst1 (mbuf_t_map vset pbuf) nts1"
| "eabs (ENext I2 \<phi> fst2 nts2) = ENext I2 (eabs \<phi>) fst2 nts2"
| "eabs (EAnds ps ns Ld dbuf) = EAnds ps ns (map eabs Ld) (ibn (snd dbuf))"
| "eabs (ESince dags1 \<phi> \<psi> sbuf aux1) = ESince dags1 (eabs \<phi>) (eabs \<psi>) sbuf (riu (snd aux1))"
| "eabs (EUntil dags2 msk2 \<phi> \<psi> ubuf nts3 t3 aux3) = EUntil dags2 msk2 (eabs \<phi>) (eabs \<psi>) ubuf nts3 t3 (riud (snd aux3))"
| "eabs (EAndAssign p4 trm \<phi>) = EAndAssign p4 trm (eabs \<phi>)"
| "eabs (ETP mt5 i5) = ETP mt5 i5"
| "eabs (ETS mt6) = ETS mt6"
| "eabs (ELet p7 m7 \<phi> \<psi>) = ELet p7 m7 (eabs \<phi>) (eabs \<psi>)"
| "eabs (EFrz p13 m13 \<phi> \<psi> a13 b13 c13 d13 \<chi>1 e13 f13 g13 h13 i13 j13 k13 l13 \<chi>2 n13 o13 \<chi>3 \<chi>4) = EFrz p13 m13 (eabs \<phi>) (eabs \<psi>) a13 b13 c13 d13 (eabs \<chi>1) e13 f13 g13 h13 i13 j13 k13 l13 (eabs \<chi>2) n13 o13 (eabs \<chi>3) (eabs \<chi>4)"
| "eabs (ELetPast p14 m14 \<phi> \<psi> i14 buf14) = ELetPast p14 m14 (eabs \<phi>) (eabs \<psi>) i14 (map_option vset buf14)"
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
  result.  For the aggregations whose values no summary represents (@{const arep}), it has the
  clusterings by the group columns instead, unless the consumers want the result as a whole.  Then it has
  none, so that the aggregation is computed once for all of them (@{const vagg}).\<close>

definition looks_agg :: "eaggp \<Rightarrow> ireq list \<Rightarrow> bool" where
  "looks_agg p q \<longleftrightarrow> \<not> fst p \<and>
     list_all (\<lambda>r. case r of IReq (KProj msk) _ \<Rightarrow> gclu p msk | _ \<Rightarrow> False) (concat (map unselect q))"

fun agg_req :: "eaggp \<Rightarrow> req \<Rightarrow> req" where
  "agg_req p (r, q) = (let r = (if looks_agg p q then r else join_read Build r) in
     (r, if arep p then [IReq (KAgg p) (Some q)]
       else if r = Look then fold req_ins (gclus p (concat (map unselect q))) [] else []))"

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

text \<open>The predicates that a formula run by @{const eeval} reads.  It reads their tables as a whole.
  The predicates of a formula run by the algorithm (@{const EKernel}, for the few recursive
  definitions that the compiler does not cover) are left out: there, a view is built at each look-up
  of its predicate, which costs only time.\<close>

fun epreds :: "eformula \<Rightarrow> (Formula.name \<times> nat) list" where
  "epreds (EPredS e ar) = [(e, ar)]"
| "epreds (EPredM e ar tms cs) = [(e, ar)]"
| "epreds (EAndRel \<phi> conf) = epreds \<phi>"
| "epreds (ENeg \<phi>) = epreds \<phi>"
| "epreds (EExists \<phi> b) = epreds \<phi>"
| "epreds (EAgg g0 \<omega> f k n \<phi>) = epreds \<phi>"
| "epreds (EOr \<phi> \<psi> buf) = epreds \<phi> @ epreds \<psi>"
| "epreds (EAnd pl \<phi> pos \<psi> buf) = epreds \<phi> @ epreds \<psi>"
| "epreds (EPrev I \<phi> first buf nts) = epreds \<phi>"
| "epreds (ENext I \<phi> first nts) = epreds \<phi>"
| "epreds (EAnds ps ns Ld buf) = concat (map epreds Ld)"
| "epreds (ESince dags \<phi> \<psi> buf aux) = epreds \<phi> @ epreds \<psi>"
| "epreds (EUntil dags msk \<phi> \<psi> buf nts t aux) = epreds \<phi> @ epreds \<psi>"
| "epreds (EAndAssign p t \<phi>) = epreds \<phi>"
| "epreds (ELet p m \<phi> \<psi>) = epreds \<phi> @ epreds \<psi>"
| "epreds (EFrz p m \<phi> \<psi> a b c d \<chi>1 e f g h i j k l \<chi>2 n q \<chi>3 \<chi>4) =
     concat (map epreds [\<phi>, \<psi>, \<chi>1, \<chi>2, \<chi>3, \<chi>4])"
| "epreds (ELetPast p m \<phi> \<psi> i buf) = epreds \<phi> @ epreds \<psi>"
| "epreds (ETrigger dags pl \<phi> \<psi> buf nts aux) = epreds \<phi> @ epreds \<psi>"
| "epreds (ERelease dags msk \<phi> \<psi> buf nts t aux) = epreds \<phi> @ epreds \<psi>"
| "epreds (EAndTrigger pl \<alpha> abuf dags \<phi> \<psi> buf nts aux) = epreds \<alpha> @ epreds \<phi> @ epreds \<psi>"
| "epreds (EMatchP m I mr mrs pls Ld buf nts aux) = concat (map epreds Ld)"
| "epreds (EMatchF m I mr mrs pls Ld buf nts t aux) = concat (map epreds Ld)"
| "epreds (ELetRec p m lin \<phi> \<psi> i buf) = epreds \<phi> @ epreds \<psi>"
| "epreds (EAndRelease pl \<alpha> abuf dags \<phi> \<psi> buf nts t aux) = epreds \<alpha> @ epreds \<phi> @ epreds \<psi>"
| "epreds _ = []"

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
| "reqs rq (EPlain x) = map (\<lambda>p. (p, whole)) (remdups (epreds x))"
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

definition dabs :: "idatabase \<Rightarrow> database" where
  "dabs db = Mapping.map_values (\<lambda>_. map vset) db"

text \<open>A node that @{const eeval} runs builds a view only when it looks up the predicate.  The new code
  equations of the look-up replace the old ones, so that these are repeated.\<close>

lemma lookup_Mapping_code'[code]:
  "Mapping.lookup (Mapping.Mapping m) = m"
  "Mapping.lookup (RBT_Mapping t) = RBT_Mapping2.lookup t"
  "Mapping.lookup (Assoc_List_Mapping al) = DAList.lookup al"
  by (rule Mapping.lookup.abs_eq lookup_Mapping_code)+

lemma dabs_code[code]:
  "dabs db = Mapping.Mapping (\<lambda>p. map_option (map (\<lambda>V. vset V)) (Mapping.lookup db p))"
  by (rule mapping_eqI) (simp add: dabs_def Mapping.lookup_map_values Mapping.lookup.abs_eq)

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

subsection \<open>Embedding\<close>

text \<open>A formula's state with tables without indices, of which nothing is asked.  Every union
  and every join builds its result.\<close>

fun iplain :: "eformula \<Rightarrow> ieformula" where
  "iplain EFail = EFail"
| "iplain (ERel rel) = ERel rel"
| "iplain (EPredS e1 a1) = EPredS e1 a1"
| "iplain (EPredM e2 a2 tms cs) = EPredM e2 a2 tms cs"
| "iplain (EAndRel \<phi> conf) = EAndRel (iplain \<phi>) conf"
| "iplain (ENeg \<phi>) = ENeg (iplain \<phi>)"
| "iplain (EExists \<phi> b) = EExists (iplain \<phi>) b"
| "iplain (EAgg g0 \<omega> f k n \<phi>) = EAgg g0 \<omega> f k n (iplain \<phi>)"
| "iplain (EOr \<phi> \<psi> buf) = EOr (iplain \<phi>) (iplain \<psi>) ((((None, [0, 1]), True), [], []), eb2 buf)"
| "iplain (EAnd pl \<phi> pos \<psi> buf) = EAnd pl (iplain \<phi>) pos (iplain \<psi>) ((((None, [0, 1]), True), [], []), eb2 buf)"
| "iplain (EPrev I1 \<phi> fst1 pbuf nts1) = EPrev I1 (iplain \<phi>) fst1 (mbuf_t_map (\<lambda>X. vtab X) pbuf) nts1"
| "iplain (ENext I2 \<phi> fst2 nts2) = ENext I2 (iplain \<phi>) fst2 nts2"
| "iplain (EAnds ps ns Ld dbuf) = EAnds ps ns (map iplain Ld) ((((None, [0..<length Ld]), True), []), ebn dbuf)"
| "iplain (ESince dags1 \<phi> \<psi> sbuf aux1) = ESince dags1 (iplain \<phi>) (iplain \<psi>) sbuf ([], iudsx_emb aux1)"
| "iplain (EUntil dags2 msk2 \<phi> \<psi> ubuf nts3 t3 aux3) = EUntil dags2 msk2 (iplain \<phi>) (iplain \<psi>) ubuf nts3 t3 ([], iudux_emb aux3)"
| "iplain (EAndAssign p4 trm \<phi>) = EAndAssign p4 trm (iplain \<phi>)"
| "iplain (ETP mt5 i5) = ETP mt5 i5"
| "iplain (ETS mt6) = ETS mt6"
| "iplain (ELet p7 m7 \<phi> \<psi>) = ELet p7 m7 (iplain \<phi>) (iplain \<psi>)"
| "iplain (EFrz p13 m13 \<phi> \<psi> a13 b13 c13 d13 \<chi>1 e13 f13 g13 h13 i13 j13 k13 l13 \<chi>2 n13 o13 \<chi>3 \<chi>4) = EPlain (EFrz p13 m13 \<phi> \<psi> a13 b13 c13 d13 \<chi>1 e13 f13 g13 h13 i13 j13 k13 l13 \<chi>2 n13 o13 \<chi>3 \<chi>4)"
| "iplain (ELetPast p14 m14 \<phi> \<psi> i14 buf14) = ELetPast p14 m14 (iplain \<phi>) (iplain \<psi>) i14 (map_option (\<lambda>X. vtab X) buf14)"
| "iplain (ETrigger dags8 pls8 \<phi> \<psi> tbuf8 nts8 aux8) = ETrigger dags8 pls8 (iplain \<phi>) (iplain \<psi>) tbuf8 nts8 aux8"
| "iplain (ERelease dags9 msk9 \<phi> \<psi> rbuf nts9 t9 aux9) = ERelease dags9 msk9 (iplain \<phi>) (iplain \<psi>) rbuf nts9 t9 aux9"
| "iplain (EAndTrigger pl10 \<alpha> abuf dags10 \<phi> \<psi> tbuf10 nts10 aux10) = EAndTrigger pl10 (iplain \<alpha>) abuf dags10 (iplain \<phi>) (iplain \<psi>) tbuf10 nts10 aux10"
| "iplain (EMatchP m11 I11 mr11 mrs11 pls11 Ld11 nbuf11 nts11 aux11) = EMatchP m11 I11 mr11 mrs11 pls11 (map iplain Ld11) nbuf11 nts11 aux11"
| "iplain (EMatchF m12 I12 mr12 mrs12 pls12 Ld12 nbuf12 nts12 t12 aux12) = EMatchF m12 I12 mr12 mrs12 pls12 (map iplain Ld12) nbuf12 nts12 t12 aux12"
| "iplain (EPlain u) = EPlain (EPlain u)"
| "iplain (EKernel n15 ks15 cs15 \<chi>15) = EPlain (EKernel n15 ks15 cs15 \<chi>15)"
| "iplain (ELetRec p16 m16 l16 \<phi> \<psi> i16 b16) = ELetRec p16 m16 l16 (iplain \<phi>) (iplain \<psi>) i16 b16"
| "iplain (EAndRelease pl17 \<alpha> abuf dags17 \<phi> \<psi> rbuf17 nts17 t17 aux17) = EAndRelease pl17 (iplain \<alpha>) abuf dags17 (iplain \<phi>) (iplain \<psi>) rbuf17 nts17 t17 aux17"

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
          (zs, buf', aux') = iuedsx_eval_since rq dags []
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
     map_prod (map (\<lambda>X. vtab X)) iplain
       (eeval j ts (dabs db) (eabs (EFrz p m \<phi> \<psi> jfrz jpsi0 jphi \<alpha>s \<rho> w pR tq rb d po ng lv \<rho>L sx cS \<rho>S \<rho>E)))"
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
| "ieval j ts db (EPlain x) = map_prod (map (\<lambda>X. vtab X)) EPlain (eeval j ts (dabs db) x)"
| "ieval j ts db (EKernel n ks cs \<chi>) =
     map_prod (map (\<lambda>X. vtab X)) iplain (eeval j ts (dabs db) (EKernel n ks cs \<chi>))"
| "ieval j ts db (ELetRec p m lin \<phi> \<psi> i ybuf) =
     (let (ys0, \<phi>0) = ieval j ts (Mapping.update (p, m) [] db) \<phi>;
          (xs, i, ybuf, w) =
            (if isize \<phi>0 \<noteq> isize \<phi> then ([], i, ybuf, IWrap \<phi>)
             else letrec_meval0 lin
               (\<lambda>ts db w. map_prod (map vset) IWrap (ieval j ts (demb db) (unwrap w)))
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

lemma ib2_add[simp]: "ib2 (mebuf2_add xs ys b) = mebuf2_add (map vset xs) (map vset ys) (ib2 b)"
  by (cases b) (simp add: ib2_def)

lemma map_eabs[simp]: "map eabs (map snd R) = map (eabs \<circ> snd) R"
  by simp

lemma map_vset_vtab[simp]: "map (vset \<circ> (\<lambda>X. VTab w (itab X))) Xs = Xs"
  by (simp add: map_idI)

end
