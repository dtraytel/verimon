(*<*)
theory Indexed_Eval_Simulation
  imports "Monitor_Exec.Indexed_Eval" Exec_Eval_Simulation Indexed_Views_Simulation Indexed_Windows_Simulation "Monitor_Impl_Proof.Monitor_Instance_Valid"
begin
(*>*)

section \<open>Correctness of indexed evaluation\<close>

subsection \<open>Forgetting the indices\<close>

lift_definition mbuf_t_map :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a mbuf_t \<Rightarrow> 'b mbuf_t" is map .

lemma Rep_mbuf_t_map[simp]: "Rep_mbuf_t (mbuf_t_map f b) = map f (Rep_mbuf_t b)"
  by transfer simp

lemma mbuf_t_map_comp[simp]: "mbuf_t_map f (mbuf_t_map g b) = mbuf_t_map (f \<circ> g) b"
  by transfer simp

lemma mbuf_t_map_id[simp]: "mbuf_t_map (\<lambda>x. x) b = b" "mbuf_t_map id b = b"
  by (transfer, simp)+

definition ib2 :: "ibuf2 \<Rightarrow> uebuf2" where
  "ib2 = map_prod (mbuf_t_map vset) (mbuf_t_map vset)"

definition ibn :: "ibufn \<Rightarrow> uebufn" where
  "ibn = map (mbuf_t_map vset)"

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
| "eabs (ELetRec p16 m16 l16 \<phi> \<psi> i16 b16) = ELetRec p16 m16 l16 (eabs \<phi>) (eabs \<psi>) i16 b16"
| "eabs (EAndRelease pl17 \<alpha> abuf dags17 \<phi> \<psi> rbuf17 nts17 t17 aux17) = EAndRelease pl17 (eabs \<alpha>) abuf dags17 (eabs \<phi>) (eabs \<psi>) rbuf17 nts17 t17 aux17"

lemma isize_eabs: "isize \<phi> = size (eabs \<phi>)"
  by (induct \<phi> rule: isize.induct) (simp_all add: size_list_sum_list cong: map_cong)

lemma efail_nodes_eabs[simp]: "efail_nodes (eabs \<phi>) = efail_nodes \<phi>"
  by (induct \<phi> rule: eabs.induct) (simp_all add: comp_def cong: map_cong)

definition dabs :: "idatabase \<Rightarrow> database" where
  "dabs db = Mapping.map_values (\<lambda>_. map vset) db"

lemma mbuf_t_map_append[simp]: "mbuf_t_map f (b @@ xs) = mbuf_t_map f b @@ map f xs"
  by transfer simp

lemma mbuf_t_map_Cons[simp]: "mbuf_t_map f (mbuf_t_Cons x b) = mbuf_t_Cons (f x) (mbuf_t_map f b)"
  by transfer simp

lemma mbuf_t_map_empty[simp]: "mbuf_t_map f mbuf_t_empty = mbuf_t_empty"
  by transfer simp

lemma ibuf_init[simp]: "ib2 (snd ibuf2_init) = (mbuf_t_empty, mbuf_t_empty)"
  "ibn (snd (ibufn_init n)) = map (\<lambda>_. mbuf_t_empty) [0..<n]"
  by (simp_all add: ibuf2_init_def ibufn_init_def ib2_def ibn_def)

lemma mbuf_t_is_empty_map[simp]: "mbuf_t_is_empty (mbuf_t_map f b) = mbuf_t_is_empty b"
  by transfer simp

lemma ib2_add[simp]: "ib2 (mebuf2_add xs ys b) = mebuf2_add (map vset xs) (map vset ys) (ib2 b)"
  by (cases b) (simp add: ib2_def)

lemma map_eabs[simp]: "map eabs (map snd R) = map (eabs \<circ> snd) R"
  by simp

lemma map_vset_vtab[simp]: "map (vset \<circ> (\<lambda>X. VTab w (itab X))) Xs = Xs"
  by (simp add: map_idI)


lemma vset_vbuild[simp]: "vset (vbuild V) = vset V"
  by (simp add: vbuild_def vnone_empty)

lemma vset_built[simp]: "vset (built w V) = vset V"
  by (cases V) simp_all

declare built.simps[simp del]

lemma lookup_dabs: "Mapping.lookup (dabs db) k = map_option (map vset) (Mapping.lookup db k)"
  by (simp add: dabs_def Mapping.lookup_map_values)

lemma dabs_update[simp]: "dabs (Mapping.update k xs db) = Mapping.update k (map vset xs) (dabs db)"
  by (rule mapping_eqI) (simp add: lookup_dabs Mapping.lookup_update')

lemma dabs_demb[simp]: "dabs (demb db) = db"
  by (rule mapping_eqI) (simp add: lookup_dabs demb_def Mapping.lookup_map_values option.map_comp
      comp_def option.map_ident)

lemma map_values_dabs[simp]:
  "Mapping.map_values (\<lambda>_ _. []) (dabs db) = Mapping.map_values (\<lambda>_ _. []) db"
  by (rule mapping_eqI) (simp add: lookup_dabs Mapping.lookup_map_values option.map_comp comp_def)

lemma dabs_map_values[simp]:
  "dabs (Mapping.map_values (\<lambda>_ _. []) db) = Mapping.map_values (\<lambda>_ _. []) db"
  by (rule mapping_eqI) (simp add: lookup_dabs Mapping.lookup_map_values option.map_comp comp_def)

lemma size_iwrap_eabs: "size (eabs (unwrap w)) = size w"
  by (simp add: size_iwrap_def isize_eabs)

lemma eabs_itune[simp]: "eabs (itune S rq \<phi>) = eabs \<phi>"
proof (induct S rq \<phi> rule: itune.induct)
  case (9 S rq ps ns Ld u w q buf)
  have "map eabs (map (\<lambda>(q, \<phi>). itune S q \<phi>) (zip Q Ld)) = map eabs Ld"
    if "length Q = length Ld" "\<And>q x. (q, x) \<in> set (zip Q Ld) \<Longrightarrow> eabs (itune S q x) = eabs x" for Q
    using that by (induct Q Ld rule: list_induct2) auto
  then show ?case using 9[OF refl _ refl] by (simp add: Let_def del: map_map)
qed (auto simp: Let_def comp_def option.map_comp)

subsection \<open>Buffers\<close>

lemma mbuf_t_cases_map: "mbuf_t_cases (mbuf_t_map f b) = map_prod (map_option f) (mbuf_t_map f) (mbuf_t_cases b)"
  by transfer (auto split: list.splits)

lemma imebufn_take_ibn:
  "imebufn_take g z buf = (z', buf') \<Longrightarrow> (\<forall>xs z. h (g xs z) = f (map vset xs) (h z)) \<Longrightarrow>
     mebufn_take f (h z) (ibn buf) = (h z', ibn buf')"
proof (induction g z buf arbitrary: z' buf' rule: imebufn_take.induct)
  case (1 g z buf)
  have e: "ibn buf = [] \<longleftrightarrow> buf = []" "(\<exists>x \<in> set (ibn buf). mbuf_t_is_empty x) \<longleftrightarrow> (\<exists>x \<in> set buf. mbuf_t_is_empty x)"
    by (auto simp: ibn_def)
  have ne: "\<And>x. \<not> mbuf_t_is_empty x \<Longrightarrow> fst (mbuf_t_cases x) \<noteq> None"
    by transfer (auto split: list.splits)
  show ?case
  proof (cases "buf = [] \<or> (\<exists>x \<in> set buf. mbuf_t_is_empty x)")
    case True
    then show ?thesis using 1(2) e
      by (subst mebufn_take.simps) (simp add: imebufn_take.simps[of g z buf] del: mebufn_take.simps)
  next
    case False
    have hd: "map (the \<circ> fst \<circ> mbuf_t_cases) (ibn buf) = map vset (map (the \<circ> fst \<circ> mbuf_t_cases) buf)"
      unfolding ibn_def map_map
    proof (rule map_cong[OF refl])
      fix x
      assume "x \<in> set buf"
      then have "fst (mbuf_t_cases x) \<noteq> None" using False ne by blast
      then show "(the \<circ> fst \<circ> mbuf_t_cases \<circ> mbuf_t_map vset) x = (vset \<circ> (the \<circ> fst \<circ> mbuf_t_cases)) x"
        by (simp add: mbuf_t_cases_map option.map_sel)
    qed
    have t: "map (snd \<circ> mbuf_t_cases) (ibn buf) = ibn (map (snd \<circ> mbuf_t_cases) buf)"
      by (auto simp: ibn_def mbuf_t_cases_map split: prod.splits)
    have u: "imebufn_take g (g (map (the \<circ> fst \<circ> mbuf_t_cases) buf) z) (map (snd \<circ> mbuf_t_cases) buf)
        = (z', buf')"
      using 1(2) False by (simp add: imebufn_take.simps[of g z buf])
    have g: "h (g (map (the \<circ> fst \<circ> mbuf_t_cases) buf) z) = f (map vset (map (the \<circ> fst \<circ> mbuf_t_cases) buf)) (h z)"
      using 1(3) by blast
    have IH: "mebufn_take f (f (map vset (map (the \<circ> fst \<circ> mbuf_t_cases) buf)) (h z))
        (ibn (map (snd \<circ> mbuf_t_cases) buf)) = (h z', ibn buf')"
      using 1(1)[OF False u 1(3)] unfolding g .
    have ne2: "\<not> (ibn buf = [] \<or> (\<exists>x \<in> set (ibn buf). mbuf_t_is_empty x))"
      using False e by blast
    show ?thesis
      by (subst mebufn_take.simps) (simp only: if_not_P[OF ne2] hd t IH)
  qed
qed

lemma map_vset_ipin1[simp]: "map vset (ipin1 q xs) = map vset xs"
  by (simp add: ipin1_def comp_def)

lemma map_vset_ipinl[simp]: "map (map vset) (ipinl qs xss) = map (map vset) xss"
  by (induct qs xss rule: ipinl.induct) simp_all

lemma ibn_add: "ibn (List.map2 (@@) dbuf xss) = mebufn_add (map (map vset) xss) (ibn dbuf)"
  unfolding ibn_def mebufn_add.simps
  by (induct dbuf xss rule: list_induct2') simp_all

lemma mebuf2_take_ib2:
  "mebuf2_take g b = (zs, b') \<Longrightarrow> (\<forall>x y. h (g x y) = f (vset x) (vset y)) \<Longrightarrow>
   mebuf2_take f (ib2 b) = (map h zs, ib2 b')"
proof (induction g b arbitrary: zs b' rule: mebuf2_take.induct)
  case (1 g xs ys)
  show ?case
  proof (cases "mbuf_t_cases xs")
    case (Pair xo xs')
    show ?thesis
    proof (cases xo)
      case None
      then show ?thesis using 1(2) Pair by (auto simp: ib2_def mbuf_t_cases_map)
    next
      case (Some x)
      show ?thesis
      proof (cases "mbuf_t_cases ys")
        case (Pair yo ys')
        then show ?thesis
          using 1 \<open>mbuf_t_cases xs = (xo, xs')\<close> Some
          by (cases yo) (auto simp: ib2_def mbuf_t_cases_map split: prod.splits)
      qed
    qed
  qed
qed

lemma iprev_next: "iprev_next I xs ts zs = (zs', xs', ts') \<Longrightarrow>
    meprev_next_rev I (mbuf_t_map vset xs) ts (map vset zs) = (map vset zs', mbuf_t_map vset xs', ts')"
proof (induct I xs ts zs arbitrary: zs' xs' ts' rule: iprev_next.induct)
  case (1 I xs ts zs)
  obtain x xr where x: "mbuf_t_cases xs = (x, xr)" by fastforce
  obtain t tr where t: "mbuf_t_cases ts = (t, tr)" by fastforce
  obtain t2 tr2 where t2: "mbuf_t_cases tr = (t2, tr2)" by fastforce
  show ?case
    using 1(1)[OF x[symmetric] _ t[symmetric] _ t2[symmetric]] 1(2)[unfolded iprev_next.simps[of I xs ts zs]]
    by (subst meprev_next_rev.simps)
      (cases x; cases t; cases t2;
        auto simp: x t t2 mbuf_t_cases_map rev_map if_distrib[of vset] empty_table_def cong: if_cong
          split del: if_split)
qed

lemma meprev_next_vset:
  "iprev_next I xs ts [] = (zs, xs', ts') \<Longrightarrow>
    meprev_next I (mbuf_t_map vset xs) ts = (map vset zs, mbuf_t_map vset xs', ts')"
  using iprev_next[of I xs ts "[]"] by (simp add: queue_code(4) del: meprev_next.simps)

subsection \<open>The loop of a past let under a map of tables and state\<close>

lemma letpast_meval0_map:
  fixes g :: "'e1::size \<Rightarrow> 'e2::size"
  assumes sz: "\<And>\<psi>. size (g \<psi>) = size \<psi>"
    and nat: "\<And>ts db \<psi>. size \<psi> = size \<phi> \<Longrightarrow>
      eval' ts (dabs db) (g \<psi>) = map_prod (map vset) g (eval ts db \<psi>)"
  shows "letpast_meval0 eval' j i (map vset ys) (map vset xs) p ts (dabs db) (g \<phi>) =
    map_prod (map vset) (map_prod id (map_prod (map_option vset) g)) (letpast_meval0 eval j i ys xs p ts db \<phi>)"
  using nat
proof (induct eval j i ys xs p ts db \<phi> rule: letpast_meval0.induct)
  case (1 eval j i ys xs p ts db \<phi>)
  obtain ys' \<phi>' where ev: "eval ts (Mapping.update p xs db) \<phi> = (ys', \<phi>')" by fastforce
  have ev': "eval' ts (Mapping.update p (map vset xs) (dabs db)) (g \<phi>) = (map vset ys', g \<phi>')"
    using 1(2)[OF refl, of ts "Mapping.update p xs db"] ev by simp
  show ?case
  proof (cases ys')
    case Nil
    then show ?thesis using ev ev' sz by (subst (1 2) letpast_meval0.simps) simp
  next
    case (Cons y ys'')
    have "letpast_meval0 eval' j (i + length xs) (map vset (ys @ ys')) (map vset ys') p []
        (Mapping.map_values (\<lambda>_ _. []) (dabs db)) (g \<phi>') =
      map_prod (map vset) (map_prod id (map_prod (map_option vset) g))
        (letpast_meval0 eval j (i + length xs) (ys @ ys') ys' p [] (Mapping.map_values (\<lambda>_ _. []) db) \<phi>')"
      if "size \<phi>' = size \<phi>" "\<not> j \<le> Suc (i + length xs)"
      using 1(1)[OF ev[symmetric] refl _ Cons] 1(2) that by (simp add: id_def)
    then show ?thesis using ev ev' sz Cons by (subst (1 2) letpast_meval0.simps) (simp add: Let_def)
  qed
qed

subsection \<open>The fixpoint loop under a map of the body's state\<close>

text \<open>Two runs of the loop whose steps agree up to a map of the remaining state agree up to that map;
  this holds also where an iteration does not stop.\<close>

lemma letrec_iter_map:
  assumes st: "\<And>X. step2 X = map_option (apsnd h) (step1 X)"
  shows "letrec_iter step2 X = map_option (apsnd h) (letrec_iter step1 X)"
proof -
  \<comment> \<open>the step function is an argument the recursion does not change, hence the premise on @{term s}\<close>
  have fwd: "s = step1 \<longrightarrow> letrec_iter step2 X = Some (apsnd h r)"
    if "letrec_iter s X = Some r" for s X r
  proof (rule letrec_iter.raw_induct[where P="\<lambda>s X r. s = step1 \<longrightarrow> letrec_iter step2 X = Some (apsnd h r)", OF _ that])
    fix it s X r
    assume IH: "\<And>s X r. it s X = Some r \<Longrightarrow> s = step1 \<longrightarrow> letrec_iter step2 X = Some (apsnd h r)"
      and b: "(case s X of None \<Rightarrow> None
        | Some (Y, r) \<Rightarrow> (let N = Y - X in if N = {} then Some (X, r) else it s (X \<union> N))) = Some r"
    show "s = step1 \<longrightarrow> letrec_iter step2 X = Some (apsnd h r)"
    proof
      assume s: "s = step1"
      from b obtain Y r' where sx: "step1 X = Some (Y, r')"
        unfolding s by (auto split: option.splits)
      show "letrec_iter step2 X = Some (apsnd h r)"
      proof (cases "Y - X = {}")
        case True
        with b sx s have "r = (X, r')" by simp
        with True sx show ?thesis by (subst letrec_iter.simps) (simp add: st)
      next
        case False
        with b sx s have "it step1 (X \<union> (Y - X)) = Some r" by simp
        from IH[OF this] have "letrec_iter step2 (X \<union> (Y - X)) = Some (apsnd h r)" by simp
        with False sx show ?thesis by (subst letrec_iter.simps) (simp add: st)
      qed
    qed
  qed
  have bwd: "s = step2 \<longrightarrow> (\<exists>r. letrec_iter step1 X = Some r \<and> r2 = apsnd h r)"
    if "letrec_iter s X = Some r2" for s X r2
  proof (rule letrec_iter.raw_induct[where P="\<lambda>s X r2. s = step2 \<longrightarrow> (\<exists>r. letrec_iter step1 X = Some r \<and> r2 = apsnd h r)", OF _ that])
    fix it s X r2
    assume IH: "\<And>s X r2. it s X = Some r2 \<Longrightarrow> s = step2 \<longrightarrow> (\<exists>r. letrec_iter step1 X = Some r \<and> r2 = apsnd h r)"
      and b: "(case s X of None \<Rightarrow> None
        | Some (Y, r) \<Rightarrow> (let N = Y - X in if N = {} then Some (X, r) else it s (X \<union> N))) = Some r2"
    show "s = step2 \<longrightarrow> (\<exists>r. letrec_iter step1 X = Some r \<and> r2 = apsnd h r)"
    proof
      assume s: "s = step2"
      from b obtain Y r' where sx2: "step2 X = Some (Y, r')"
        unfolding s by (auto split: option.splits)
      from sx2 obtain r1 where sx: "step1 X = Some (Y, r1)" and r': "r' = h r1"
        by (auto simp: st)
      show "\<exists>r. letrec_iter step1 X = Some r \<and> r2 = apsnd h r"
      proof (cases "Y - X = {}")
        case True
        with b sx2 s have "r2 = (X, r')" by simp
        with True sx r' show ?thesis by (subst letrec_iter.simps) simp
      next
        case False
        with b sx2 s have "it step2 (X \<union> (Y - X)) = Some r2" by simp
        from IH[OF this] obtain r where "letrec_iter step1 (X \<union> (Y - X)) = Some r" "r2 = apsnd h r"
          by auto
        with False sx show ?thesis by (subst letrec_iter.simps) simp
      qed
    qed
  qed
  show ?thesis
  proof (cases "letrec_iter step1 X")
    case None
    have "letrec_iter step2 X = None"
    proof (rule ccontr)
      assume "letrec_iter step2 X \<noteq> None"
      then obtain r2 where "letrec_iter step2 X = Some r2" by auto
      from bwd[OF this] None show False by simp
    qed
    with None show ?thesis by simp
  next
    case (Some r)
    from fwd[OF Some] show ?thesis by (simp add: Some)
  qed
qed

lemma letrec_fix_map:
  assumes st: "\<And>X. step2 X = map_option (apsnd h) (step1 X)"
  shows "letrec_fix lin step2 = map_option (apsnd h) (letrec_fix lin step1)"
proof (cases lin)
  case True
  have "(\<lambda>D. map_option fst (step2 D)) = (\<lambda>D. map_option fst (step1 D))"
    by (simp add: st option.map_comp comp_def)
  with True show ?thesis
    by (simp add: letrec_fix_def st option.map_comp comp_def case_prod_beta split: option.split)
next
  case False
  then show ?thesis by (simp add: letrec_fix_def letrec_iter_map[OF st])
qed

text \<open>The same for a whole step of the predicate's tables, where the body's state is mapped by a
  size-preserving @{term g}.\<close>

lemma letrec_meval0_map:
  fixes g :: "'e1::size \<Rightarrow> 'e2::size"
  assumes sz: "\<And>\<psi>. size (g \<psi>) = size \<psi>"
    and nat: "\<And>d \<psi>. size \<psi> = size \<phi> \<Longrightarrow> eval' [] d (g \<psi>) = apsnd g (eval [] d \<psi>)"
  shows "letrec_meval0 lin eval' j p i ys xs db (g \<phi>) =
    apsnd (apsnd (apsnd g)) (letrec_meval0 lin eval j p i ys xs db \<phi>)"
  using nat
proof (induct lin eval j p i ys xs db \<phi> rule: letrec_meval0.induct)
  case (1 lin eval j p i ys xs db \<phi>)
  let ?step = "\<lambda>eval \<phi> X. let (zs, \<phi>') = eval [] (Mapping.update p [X] db) \<phi> in
    if size \<phi>' \<noteq> size \<phi> then None else (case zs of [] \<Rightarrow> None | Y # zs' \<Rightarrow> Some (Y, zs', \<phi>'))"
  have step: "?step eval' (g \<phi>) X = map_option (apsnd (apsnd g)) (?step eval \<phi> X)" for X
    using 1(3)[OF refl, of "Mapping.update p [X] db"] sz
    by (simp add: case_prod_beta split: list.splits)
  show ?case
  proof (cases "j \<le> i")
    case True
    then show ?thesis
      by (subst (1 2) letrec_meval0.simps) simp
  next
    case ji: False
    show ?thesis
    proof (cases ys)
      case ys: (Cons Y ys')
      obtain zs \<phi>' where ev: "eval [] (Mapping.update p [Y] db) \<phi> = (zs, \<phi>')"
        by fastforce
      have ev2: "eval' [] (Mapping.update p [Y] db) (g \<phi>) = (zs, g \<phi>')"
        using 1(3)[OF refl, of "Mapping.update p [Y] db"] ev by simp
      have "letrec_meval0 lin eval' j p (Suc i) (ys' @ zs) (xs @ [Y]) db (g \<phi>') =
        apsnd (apsnd (apsnd g)) (letrec_meval0 lin eval j p (Suc i) (ys' @ zs) (xs @ [Y]) db \<phi>')"
        if "size \<phi>' = size \<phi>"
        using 1(2)[OF ji ys refl ev[symmetric]] 1(3) that by simp
      then show ?thesis
        using ev ev2 ji ys sz by (subst (1 2) letrec_meval0.simps) (simp add: Let_def)
    next
      case ys: Nil
      have fx: "letrec_fix lin (?step eval' (g \<phi>)) = map_option (apsnd (apsnd g)) (letrec_fix lin (?step eval \<phi>))"
        by (rule letrec_fix_map) (rule step)
      show ?thesis
      proof (cases "letrec_fix lin (?step eval \<phi>)")
        case None
        then show ?thesis
          using ji ys fx by (subst (1 2) letrec_meval0.simps) simp
      next
        case (Some r)
        obtain T zs' \<phi>' where r: "r = (T, zs', \<phi>')"
          by (cases r) auto
        have "letrec_meval0 lin eval' j p (Suc i) zs' (xs @ [T]) db (g \<phi>') =
          apsnd (apsnd (apsnd g)) (letrec_meval0 lin eval j p (Suc i) zs' (xs @ [T]) db \<phi>')"
          if "size \<phi>' = size \<phi>"
          using 1(1)[OF ji ys Some[unfolded r] refl refl] 1(3) that by simp
        then show ?thesis
          using ji ys fx Some r sz by (subst (1 2) letrec_meval0.simps) simp
      qed
    qed
  qed
qed

subsection \<open>The step of a freeze under a map of the body's state\<close>

text \<open>Two evaluators that agree up to a map @{text h} of the results and a size-preserving map @{text g}
  of the body's state run the freeze step alike.\<close>

context
  fixes g :: "'m1 \<Rightarrow> 'm2" and sz1 :: "'m1 \<Rightarrow> nat" and sz2 :: "'m2 \<Rightarrow> nat"
    and h :: "'t1 \<Rightarrow> 't2"
    and ev1 :: "ts list \<Rightarrow> ('k, 'a list) mapping \<Rightarrow> 'm1 \<Rightarrow> 't1 list \<times> 'm1"
    and ev2 :: "ts list \<Rightarrow> ('k, 'a list) mapping \<Rightarrow> 'm2 \<Rightarrow> 't2 list \<times> 'm2"
    and ops1 :: "('a, 't1) frz_ops" and ops2 :: "('a, 't2) frz_ops"
    and N :: nat
  assumes sz: "\<And>\<psi>. sz2 (g \<psi>) = sz1 \<psi>"
    and nat: "\<And>ts db \<psi>. sz1 \<psi> = N \<Longrightarrow> ev2 ts db (g \<psi>) = map_prod (map h) g (ev1 ts db \<psi>)"
    and ops: "\<And>y z \<alpha>. fo_cmb ops2 (h y) (h z) \<alpha> = h (fo_cmb ops1 y z \<alpha>)" "fo_un ops2 = fo_un ops1"
      "fo_fr ops2 = fo_fr ops1" "fo_cd ops2 = fo_cd ops1" "fo_emp ops2 = fo_emp ops1" "fo_smp ops2 = fo_smp ops1"
begin

abbreviation "st_map \<equiv> map_prod g (apsnd (apsnd (apsnd (map h))))"

abbreviation (input) "loop_map \<equiv> \<lambda>(ys, as, lv, s). (map h ys, as, map_option (apsnd g) lv, st_map s)"

lemma ops_eq:
  "frz_absorb ops2 = frz_absorb ops1" "frz_unions ops2 = frz_unions ops1" "frz_meas ops2 = frz_meas ops1"
proof -
  show a: "frz_absorb ops2 = frz_absorb ops1" and u: "frz_unions ops2 = frz_unions ops1"
    by (simp_all add: frz_absorb_def frz_unions_def ops fun_eq_iff)
  show "frz_meas ops2 = frz_meas ops1"
    by (intro ext) (simp only: frz_meas_def a u ops(2-) cong: if_cong)
qed

lemma zip_map_h: "zip (map h xs) (map h ys) = map (map_prod h h) (zip xs ys)"
  by (simp add: zip_map_map map_prod_def)

lemma drop_map_h: "drop k (map h xs @ map h ys) = map h (drop k (xs @ ys))"
  by (simp add: drop_map)

lemma frz_emit_map: "frz_emit (fo_cmb ops2) \<alpha>s (map (map_prod h h) buf) = map h (frz_emit (fo_cmb ops1) \<alpha>s buf)"
  by (auto simp: frz_emit_def map_zip_map2 ops(1) zip_map2 split: prod.split)

lemma frz_adv_st_map: "sz1 (fst s) = N \<Longrightarrow>
    frz_adv_st sz2 ev2 pm dbe fl d j i (st_map s) = st_map (frz_adv_st sz1 ev1 pm dbe fl d j i s)"
  by (cases s) (auto simp: frz_adv_st_def Let_def nat sz drop_map split: prod.splits)

lemma frz_loop_map: "sz1 (fst s) = N \<Longrightarrow>
    frz_loop sz2 ev2 pm dbe fl d po j i \<alpha>s (st_map s) = loop_map (frz_loop sz1 ev1 pm dbe fl d po j i \<alpha>s s)"
proof (induct \<alpha>s arbitrary: i s)
  case Nil
  then show ?case by (simp add: frz_adv_st_map)
next
  case (Cons \<alpha> \<alpha>s)
  obtain \<rho> w pR tq rb where s1: "frz_adv_st sz1 ev1 pm dbe fl d j i s = (\<rho>, w, pR, tq, rb)" by (metis prod_cases5)
  have N: "sz1 \<rho> = N" using size_frz_adv_st[of sz1 ev1 pm dbe fl d j i s] s1 Cons(2) by simp
  obtain us \<sigma> where e: "ev1 [] (Mapping.update pm (replicate (frz_cut po w i j) \<alpha>) dbe) \<rho> = (us, \<sigma>)" by fastforce
  show ?case
    using Cons(1)[of "(\<rho>, w, pR, tq, rb)" "Suc i"] N
    by (cases "drop (i - (pR - length rb)) (rb @ us)")
      (simp_all add: frz_adv_st_map[OF Cons(2)] s1 nat[OF N] e drop_map_h del: drop_append split: prod.split)
qed

lemma frz_live_loop_map: "sz1 (fst s) = N \<Longrightarrow>
    frz_live_loop sz2 ev2 pm dbe fl d po j i \<alpha>s (map_option (apsnd (map_prod (map h) g)) lr) (st_map s) =
    loop_map (frz_live_loop sz1 ev1 pm dbe fl d po j i \<alpha>s lr s)"
proof (cases lr)
  case (Some r)
  assume N: "sz1 (fst s) = N"
  obtain k us st where r: "r = (k, us, st)" by (metis prod_cases3)
  show ?thesis
    unfolding Some r by (cases "drop k us")
      (simp_all add: frz_live_loop_def frz_loop_map[OF N] frz_adv_st_map[OF N] drop_map split: prod.split)
qed (simp add: frz_live_loop_def frz_loop_map)

lemma frz_copies_map: "sz1 (fst s) = N \<Longrightarrow>
    frz_copies sz2 ev2 emp pm dbe j i L (g \<sigma>S) (g \<sigma>E) (st_map s) =
    map_option (map_prod g (map_prod g (apsnd (map (map_prod h h))))) (frz_copies sz1 ev1 emp pm dbe j i L \<sigma>S \<sigma>E s)"
  by (cases s) (auto simp: frz_copies_def nat sz drop_map zip_map_h map_append[symmetric] simp del: map_append split: prod.splits)

abbreviation (input) "step_map \<equiv> \<lambda>(ys, as, lv, s, sx, \<rho>S, \<rho>E).
  (map h ys, as, map_option (apsnd g) lv, st_map s, map_frz_sep id h sx, g \<rho>S, g \<rho>E)"

lemma frz_stock_map:
  assumes N: "sz1 (fst s) = N"
  shows "frz_stock sz2 ev2 ops2 pm dbe fl d po j i \<alpha>s xsr (map_option (apsnd (map_prod (map h) g)) lr) c (g \<sigma>S) (g \<sigma>E) (st_map s) =
    step_map (frz_stock sz1 ev1 ops1 pm dbe fl d po j i \<alpha>s xsr lr c \<sigma>S \<sigma>E s)"
proof -
  obtain ys as lv s' where l: "frz_live_loop sz1 ev1 pm dbe fl d po j i \<alpha>s lr s = (ys, as, lv, s')" by (metis prod_cases4)
  have N': "sz1 (fst s') = N" using frz_live_loop_size[OF l] N by simp
  show ?thesis
    by (simp add: frz_stock_def frz_live_loop_map[OF N] l frz_copies_map[OF N'] ops(2-) ops_eq Let_def
      split: prod.split option.split)
qed

lemma frz_step_map:
  assumes N: "sz1 (fst s) = N"
  shows "frz_step sz2 ev2 ops2 pm dbe fl d po j i \<alpha>s xsr (map_option (apsnd (map_prod (map h) g)) lr)
      (map_option (map_prod (map_prod (map h) g) (map_prod (map h) g)) fd) (map_frz_sep id h sx) (g \<sigma>S) (g \<sigma>E) (st_map s) =
    step_map (frz_step sz1 ev1 ops1 pm dbe fl d po j i \<alpha>s xsr lr fd sx \<sigma>S \<sigma>E s)"
proof (cases sx)
  case (FSSep L nL pX buf rg bo tk Lr)
  obtain L1 nL1 nf where ab: "frz_absorb ops1 xsr (L, nL, 0) = (L1, nL1, nf)"
    by (metis prod_cases3)
  then have ab': "frz_absorb ops2 xsr (L, nL, 0) = (L1, nL1, nf)"
    by (simp add: ops_eq)
  define Lr1 where "Lr1 = frz_unions ops1 xsr Lr"
  define ep where "ep = (frz_epoch \<le> Suc tk)"
  define nP where "nP = (if ep then fo_cd ops1 (frz_unions ops1 \<alpha>s Lr1) else 0)"
  define pr where "pr = (nf = 0 \<and> ep \<and> 2 * nP + 256 < nL1)"
  define rb where "rb = (0 < nf \<or> pr)"
  define Ln where "Ln = (if pr then frz_unions ops1 \<alpha>s Lr1 else L1)"
  define nLn where "nLn = (if pr then nP else nL1)"
  define tk' where "tk' = (if ep then 0 else Suc tk)"
  define Lr' where "Lr' = (if ep then fo_emp ops1 else Lr1)"
  define s1 where "s1 = (if rb then frz_adv_st sz1 ev1 pm dbe fl d j i s else s)"
  define s2 where "s2 = (if rb then frz_adv_st sz2 ev2 pm dbe fl d j i (st_map s) else st_map s)"
  define c1 where "c1 = (if rb then frz_copies sz1 ev1 (fo_emp ops1) pm dbe j i Ln \<sigma>S \<sigma>E s1
    else (case fd of Some ((uS, \<rho>S), (uE, \<rho>E)) \<Rightarrow> if sz1 \<rho>S = sz1 \<sigma>S \<and> sz1 \<rho>E = sz1 \<sigma>E
        then Some (\<rho>S, \<rho>E, pX + length uS, drop (min i (pX + length uS) - (pX - length buf)) (buf @ zip uS uE))
        else None
      | None \<Rightarrow> None))"
  define c2 where "c2 = (if rb then frz_copies sz2 ev2 (fo_emp ops1) pm dbe j i Ln (g \<sigma>S) (g \<sigma>E) s2
    else (case (map_option (map_prod (map_prod (map h) g) (map_prod (map h) g)) fd) of Some ((uS, \<rho>S), (uE, \<rho>E)) \<Rightarrow> if sz2 \<rho>S = sz2 (g \<sigma>S) \<and> sz2 \<rho>E = sz2 (g \<sigma>E)
        then Some (\<rho>S, \<rho>E, pX + length uS, drop (min i (pX + length uS) - (pX - length buf)) (map (map_prod h h) buf @ zip uS uE))
        else None
      | None \<Rightarrow> None))"
  have e1: "frz_step sz1 ev1 ops1 pm dbe fl d po j i \<alpha>s xsr lr fd sx \<sigma>S \<sigma>E s = (case c1 of
      None \<Rightarrow> frz_stock sz1 ev1 ops1 pm dbe fl d po j i \<alpha>s xsr None (0, bo, 0, fo_emp ops1, 0, 0, 0, [Ln]) \<sigma>S \<sigma>E s1
    | Some (\<rho>S2, \<rho>E2, pX', buf') \<Rightarrow>
      (let ys = frz_emit (fo_cmb ops1) \<alpha>s buf';
           s'' = frz_adv_st sz1 ev1 pm dbe fl d j (i + length ys) s1;
           k = j - fst (snd s'');
           rg' = rg + (frz_lambda * nLn + (if rb then k * nLn else 0)) -
                 frz_cut po (fst (snd s'')) i j * sum_list (map (fo_cd ops1) xsr)
       in if k * max 1 nLn + frz_c0 < rg'
         then (ys, drop (length ys) \<alpha>s, None, s'', FSStock 0 (2 * bo) 0 (fo_emp ops1) 0 0 0 [Ln], \<sigma>S, \<sigma>E)
         else (ys, drop (length ys) \<alpha>s, None, s'', FSSep Ln nLn pX' (drop (length ys) buf') rg' bo tk' Lr', \<rho>S2, \<rho>E2)))"
    unfolding FSSep frz_step_sep_eq[OF ab] Let_def
    by (simp only: Lr1_def ep_def nP_def pr_def rb_def Ln_def nLn_def tk'_def Lr'_def s1_def c1_def)
  have e2: "frz_step sz2 ev2 ops2 pm dbe fl d po j i \<alpha>s xsr (map_option (apsnd (map_prod (map h) g)) lr) (map_option (map_prod (map_prod (map h) g) (map_prod (map h) g)) fd) (map_frz_sep id h sx) (g \<sigma>S) (g \<sigma>E) (st_map s) = (case c2 of
      None \<Rightarrow> frz_stock sz2 ev2 ops2 pm dbe fl d po j i \<alpha>s xsr None (0, bo, 0, fo_emp ops1, 0, 0, 0, [Ln]) (g \<sigma>S) (g \<sigma>E) s2
    | Some (\<rho>S2, \<rho>E2, pX', buf') \<Rightarrow>
      (let ys = frz_emit (fo_cmb ops2) \<alpha>s buf';
           s'' = frz_adv_st sz2 ev2 pm dbe fl d j (i + length ys) s2;
           k = j - fst (snd s'');
           rg' = rg + (frz_lambda * nLn + (if rb then k * nLn else 0)) -
                 frz_cut po (fst (snd s'')) i j * sum_list (map (fo_cd ops1) xsr)
       in if k * max 1 nLn + frz_c0 < rg'
         then (ys, drop (length ys) \<alpha>s, None, s'', FSStock 0 (2 * bo) 0 (fo_emp ops1) 0 0 0 [Ln], (g \<sigma>S), (g \<sigma>E))
         else (ys, drop (length ys) \<alpha>s, None, s'', FSSep Ln nLn pX' (drop (length ys) buf') rg' bo tk' Lr', \<rho>S2, \<rho>E2)))"
    unfolding FSSep frz_sep.map id_apply frz_step_sep_eq[OF ab'] Let_def ops(2-) ops_eq length_map
    by (simp only: Lr1_def ep_def nP_def pr_def rb_def Ln_def nLn_def tk'_def Lr'_def s2_def c2_def)
  have N1: "sz1 (fst s1) = N"
    using size_frz_adv_st[of sz1 ev1 pm dbe fl d j i s] N by (simp add: s1_def)
  have s2: "s2 = st_map s1"
    by (simp add: s1_def s2_def frz_adv_st_map[OF N])
  have c2: "c2 = map_option (map_prod g (map_prod g (apsnd (map (map_prod h h))))) c1"
    by (cases rb) (auto simp: c1_def c2_def s2 frz_copies_map[OF N1] sz drop_map zip_map_h
      map_append[symmetric] simp del: map_append split: option.splits)
  note stN = frz_stock_map[OF N1, where lr = None, unfolded option.map(1)]
  show ?thesis
  proof (cases c1)
    case None
    then show ?thesis unfolding e1 e2 by (simp add: c2 s2 stN)
  next
    case (Some c)
    then show ?thesis unfolding e1 e2 by (cases c) (simp add: c2 s2 frz_adv_st_map[OF N1] frz_emit_map drop_map Let_def)
  qed
qed (simp_all add: frz_step_def frz_stock_map[OF N] frz_live_loop_map[OF N] split: prod.split)

end

subsection \<open>Evaluator\<close>

text \<open>Evaluation over indexed tables computes what @{const eeval} computes once the indices are
  forgotten.\<close>

lemma lset_LRead: "lset (LRead args d) = udsx_result args (riu d)"
  by simp

lemma eeval_irun:
  assumes ev: "\<And>\<phi> xs \<phi>'. isize \<phi> \<le> isize e \<Longrightarrow> ieval j ts db \<phi> = (xs, \<phi>') \<Longrightarrow>
    eeval j ts (dabs db) (eabs \<phi>) = (map vset xs, eabs \<phi>')"
  shows "eeval j ts (dabs db) (eabs e) = map_prod (map lset) (eabs \<circ> unwrap) (irun (ieval j ts db) ts e)"
proof (cases "\<exists>args \<phi> \<psi> buf rq aux. e = ESince args \<phi> \<psi> buf (rq, aux)")
  case True
  then obtain args \<phi> \<psi> buf rq aux where e: "e = ESince args \<phi> \<psi> buf (rq, aux)" by blast
  obtain xs \<phi>' where 1: "ieval j ts db \<phi> = (xs, \<phi>')" by fastforce
  obtain ys \<psi>' where 2: "ieval j ts db \<psi> = (ys, \<psi>')" by fastforce
  obtain zs buf' aux' where 3: "iuedsx_eval_since LRead rq args [] (mebuf2S_add (map vset xs) (map vset ys) ts buf) aux
      = (zs, buf', aux')"
    by (metis prod_cases3)
  have e1: "eeval j ts (dabs db) (eabs \<phi>) = (map vset xs, eabs \<phi>')"
    and e2: "eeval j ts (dabs db) (eabs \<psi>) = (map vset ys, eabs \<psi>')"
    by (rule ev[OF _ 1], simp add: e) (rule ev[OF _ 2], simp add: e)
  show ?thesis
    using iuedsx_eval_since_abs[of lset LRead args "[]" "mebuf2S_add (map vset xs) (map vset ys) ts buf" aux rq,
        OF lset_LRead] 3
    by (simp add: e irun_def 1 2 e1 e2 del: mebuf2S_add.simps)
next
  case False
  then have i: "irun (ieval j ts db) ts e = (case ieval j ts db e of (xs, e') \<Rightarrow> (map (LTab \<circ> vset) xs, IWrap e'))"
  proof (cases e)
    case (ESince args \<phi> \<psi> buf x)
    with False show ?thesis by (cases x) blast
  qed (simp_all add: irun_def Let_def)
  show ?thesis
    unfolding i using ev[OF order_refl] by (cases "ieval j ts db e") (simp add: comp_def)
qed

lemma fo_lops[simp]:
  "fo_cmb ops (lset y) (lset z) \<alpha> = lset (fo_cmb (lops ops) y z \<alpha>)" "fo_un ops = fo_un (lops ops)"
  "fo_fr ops = fo_fr (lops ops)" "fo_cd ops = fo_cd (lops ops)" "fo_emp ops = fo_emp (lops ops)" "fo_smp ops = fo_smp (lops ops)"
  by (simp_all add: lops_def)

declare fo_lops[simp del]

lemma eabs_frz_index[simp]: "eabs (frz_index sx e) = frz_uindex sx (eabs e)"
proof -
  have "eabs (map_since (\<lambda>args. apsnd (iudsx_index args)) e) = map_since udsx_index (eabs e)"
    by (cases e) auto
  then show ?thesis
    by (simp add: frz_index_def frz_uindex_def split: frz_sep.split)
qed

lemma map_eeval_eabs:
  assumes "\<And>x xs \<phi>'. x \<in> set Ld \<Longrightarrow> ieval j ts db x = (xs, \<phi>') \<Longrightarrow>
    eeval j ts (dabs db) (eabs x) = (map vset xs, eabs \<phi>')"
  shows "map (\<lambda>x. eeval j ts (dabs db) (eabs x)) Ld = map (\<lambda>x. map_prod (map vset) eabs (ieval j ts db x)) Ld"
proof (rule map_cong[OF refl])
  fix x
  assume x: "x \<in> set Ld"
  obtain xs \<phi>' where "ieval j ts db x = (xs, \<phi>')"
    by (cases "ieval j ts db x")
  then show "eeval j ts (dabs db) (eabs x) = map_prod (map vset) eabs (ieval j ts db x)"
    using assms[OF x] by simp
qed

theorem ieval_eeval:
  "ieval j ts db \<phi> = (xs, \<phi>') \<Longrightarrow> eeval j ts (dabs db) (eabs \<phi>) = (map vset xs, eabs \<phi>')"
proof (induction j ts db \<phi> arbitrary: xs \<phi>' rule: ieval.induct)
  case (9 j ts db \<phi> \<psi> u w q buf)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain ys1 \<psi>1 where 2: "ieval j ts db \<psi> = (ys1, \<psi>1)" by fastforce
  let ?un = "inode w 0 [] VOr"
  obtain zs buf' where 3: "mebuf2_take ?un (mebuf2_add xs1 ys1 buf) = (zs, buf')"
    by (cases "mebuf2_take ?un (mebuf2_add xs1 ys1 buf)") auto
  have t: "mebuf2_take (\<union>) (ib2 (mebuf2_add xs1 ys1 buf)) = (map (vset \<circ> fst) zs, ib2 buf')"
    by (rule mebuf2_take_ib2[OF 3]) (simp add: inode_def Let_def)
  show ?case
    using 9(3) 9(1)[OF 1] 9(2)[OF refl 1[symmetric] 2] t by (auto simp: 1 2 3)
next
  case (10 j ts db pl \<phi> pos \<psi> u w q buf)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain ys1 \<psi>1 where 2: "ieval j ts db \<psi> = (ys1, \<psi>1)" by fastforce
  let ?xs = "ipin1 (fst q) xs1"
  let ?ys = "ipin1 (snd q) ys1"
  let ?jn = "inode w (if pos then 2 else 1) (if pos then [jreq_l pl, jreq_r pl] else [])
    (\<lambda>V W. vjoin pl V pos W)"
  obtain zs buf' where 3: "mebuf2_take ?jn (mebuf2_add ?xs ?ys buf) = (zs, buf')"
    by (cases "mebuf2_take ?jn (mebuf2_add ?xs ?ys buf)") auto
  have t: "mebuf2_take (\<lambda>r1 r2. gbin_join pl r1 pos r2) (ib2 (mebuf2_add ?xs ?ys buf)) = (map (vset \<circ> fst) zs, ib2 buf')"
    by (rule mebuf2_take_ib2[OF 3]) (simp add: inode_def Let_def vset_vjoin)
  then have t': "mebuf2_take (\<lambda>r1 r2. gbin_join pl r1 pos r2) (mebuf2_add (map vset xs1) (map vset ys1) (ib2 buf))
      = (map (vset \<circ> fst) zs, ib2 buf')"
    by (simp only: ib2_add map_vset_ipin1)
  show ?case
    using 10(3) 10(1)[OF 1] 10(2)[OF refl 1[symmetric] 2] t' by (auto simp: 1 2 3)
next
  case (14 j ts db dags \<phi> \<psi> buf rq aux)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain ys1 \<psi>1 where 2: "ieval j ts db \<psi> = (ys1, \<psi>1)" by fastforce
  obtain zs buf' aux' where 3: "iuedsx_eval_since iudsx_result rq dags []
      (mebuf2S_add (map vset xs1) (map vset ys1) ts buf) aux = (zs, buf', aux')"
    by (metis prod_cases3)
  have t: "uedsx_eval_since dags [] (mebuf2S_add (map vset xs1) (map vset ys1) ts buf) (riu aux)
      = (map iset zs, buf', riu aux')"
    using iuedsx_eval_since_abs[of iset iudsx_result dags "[]" "mebuf2S_add (map vset xs1) (map vset ys1) ts buf"
      aux rq] 3 by simp
  show ?case
    using 14(3) 14(1)[OF 1] 14(2)[OF refl 1[symmetric] 2] t by (auto simp: 1 2 3 comp_def)
next
  case (15 j ts db dags msk \<phi> \<psi> buf nts t rq aux)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain ys1 \<psi>1 where 2: "ieval j ts db \<psi> = (ys1, \<psi>1)" by fastforce
  let ?B = "mebuf2_add (map vset xs1) (map vset ys1) buf"
  let ?add = "\<lambda>l r t aux. iudux_tune rq (iudux_add_new dags msk l r t aux)"
  obtain ua ub nt un where 3: "mebuf2t_take ?add aux ?B t (nts @@ ts)
      = (ua, ub, nt, un)"
    by (cases "mebuf2t_take ?add aux ?B t (nts @@ ts)") auto
  obtain zs ua2 where 4: "iudux_eval dags nt ua = (zs, ua2)" by fastforce
  have t: "mebuf2t_take (udux_add_new dags msk) (riud aux) ?B t (nts @@ ts) = (riud ua, ub, nt, un)"
    using mebuf2t_take_nat[of "udux_add_new dags msk" riud ?add aux ?B t "nts @@ ts"] 3
    by (simp add: riud_add_new)
  have u: "udux_eval dags nt (riud ua) = (map iset zs, riud ua2)"
    using riud_eval[of dags nt ua] 4 by simp
  show ?case
    using 15(3) 15(1)[OF 1] 15(2)[OF refl 1[symmetric] 2] t u by (auto simp: 1 2 3 4 comp_def)
next
  case (13 j ts db ps ns Ld u w pins dbuf)
  let ?R = "map (ieval j ts db) Ld"
  let ?F = "\<lambda>as zs. zs @@ [gmulti_join ps ns as]"
  let ?G = "\<lambda>Vs (zs, u). let V = vmulti_join ps ns Vs in
      (zs @@ [built w V], noted w (length (fst ps)) (fst ps) Vs V u)"
  have R: "map (\<lambda>x. eeval j ts (dabs db) (eabs x)) Ld =
      map (\<lambda>x. map_prod (map vset) eabs (ieval j ts db x)) Ld"
    by (rule map_eeval_eabs) (rule 13(1))
  obtain z dbuf' where "imebufn_take ?G (mbuf_t_empty, u)
      (List.map2 (@@) dbuf (ipinl pins (map fst ?R))) = (z, dbuf')"
    by fastforce
  then obtain zs u' where 3: "imebufn_take ?G (mbuf_t_empty, u)
      (List.map2 (@@) dbuf (ipinl pins (map fst ?R))) = ((zs, u'), dbuf')"
    by (cases z) simp
  have t: "mebufn_take ?F mbuf_t_empty (mebufn_add (map (map vset \<circ> fst) ?R) (ibn dbuf)) =
      (mbuf_t_map vset zs, ibn dbuf')"
    using imebufn_take_ibn[OF 3, of "mbuf_t_map vset \<circ> fst" ?F] by (simp add: vset_vmulti_join Let_def ibn_add comp_def)
  have i: "ieval j ts db (EAnds ps ns Ld (((u, w), pins), dbuf)) =
      (Rep_mbuf_t zs, EAnds ps ns (map snd ?R) (((u', w), pins), dbuf'))"
    using 3 by (simp add: Let_def)
  have e: "eeval j ts (dabs db) (eabs (EAnds ps ns Ld (((u, w), pins), dbuf))) =
      (map vset (Rep_mbuf_t zs), EAnds ps ns (map (eabs \<circ> snd) ?R) (ibn dbuf'))"
    using t by (simp add: Let_def R comp_def case_prod_beta del: mebufn_take.simps mebufn_add.simps)
  from 13(2) i have xs: "xs = Rep_mbuf_t zs" and \<phi>': "\<phi>' = EAnds ps ns (map snd ?R) (((u', w), pins), dbuf')"
    by simp_all
  show ?case
    unfolding e xs \<phi>' by (simp add: comp_def)
next
  case (20 j ts db p m \<phi> \<psi> jfrz jpsi0 jphi \<alpha>s \<rho> w pR tq rb d po ng lv \<rho>L sx cS \<rho>S \<rho>E)
  let ?db0 = "Mapping.update (p, m) [] db" and ?upd = "\<lambda>L. Mapping.update (p, m) (replicate (length ts) (vtab L)) db"
  let ?evi = "\<lambda>ts db w. irun (ieval j ts (demb db)) ts (unwrap w)"
  obtain Vs \<phi>1 where 1: "ieval j ts db \<phi> = (Vs, \<phi>1)" by fastforce
  obtain zs0 \<psi>1 where 2: "ieval j ts ?db0 \<psi> = (zs0, \<psi>1)" by fastforce
  obtain rs \<rho>1 where 3: "irun (ieval j ts ?db0) ts \<rho> = (rs, \<rho>1)" by fastforce
  let ?g = "eabs \<circ> unwrap" and ?xs = "map vset Vs"
  let ?r0 = "if size \<rho>1 = isize \<rho> then \<rho>1 else IWrap \<rho>"
  define zo where "zo = drop (jfrz - jpsi0) zs0"
  define jf where "jf = jfrz + length zo"
  define as1 where "as1 = drop (jfrz - jphi + length zo) (\<alpha>s @ ?xs)"
  define lr where "lr = (case lv of None \<Rightarrow> None | Some g \<Rightarrow> if zo = [] \<and> as1 \<noteq> []
    then Some (g, irun (ieval j ts (?upd (hd as1))) ts \<rho>L) else None)"
  define fd where "fd = (case sx of FSSep L _ _ _ _ _ _ _ \<Rightarrow>
      Some (irun (ieval j ts (?upd L)) ts \<rho>S, irun (ieval j ts (?upd {})) ts \<rho>E) | _ \<Rightarrow> None)"
  let ?s = "(w, pR + length rs, if d = \<infinity> then [] else tq @ ts,
    drop (min jf (pR + length rs) - (pR - length rb)) (map LTab rb @ rs))"
  let ?step = "frz_step size ?evi (lops (frz_kops m cS)) (p, m)
      (Mapping.map_values (\<lambda>_ _. []) db) (frz_fill ng (\<alpha>s @ ?xs)) d po j jf as1 ?xs lr fd (map_frz_sep id LTab sx)
      (IWrap \<rho>S) (IWrap \<rho>E) (?r0, ?s)"
  obtain ys as' lv' rs1 sx' rS rE where st1: "?step = (ys, as', lv', rs1, sx', rS, rE)"
    by (cases ?step rule: prod_cases7)
  obtain r s' where "rs1 = (r, s')" by (cases rs1)
  note st = st1[unfolded this]
  obtain w' pR' tq' rb' where s': "s' = (w', pR', tq', rb')" by (metis prod_cases4)
  define lv2 where "lv2 = (if po then None else lv')"
  have ie: "ieval j ts db (EFrz p m \<phi> \<psi> jfrz jpsi0 jphi \<alpha>s \<rho> w pR tq rb d po ng lv \<rho>L sx cS \<rho>S \<rho>E) =
    (zo @ map (\<lambda>y. vtab (lset y)) ys, EFrz p m \<phi>1 \<psi>1 (jf + length ys) (jpsi0 + length zs0) (jphi + length ?xs) as'
      (unwrap r) w' pR' tq' (map lset rb') d po ng (frz_keep_lv lv2 (IWrap \<rho>L)) (unwrap (frz_keep_st lv2 (IWrap \<rho>L)))
      (map_frz_sep id lset sx') cS (frz_index sx' (unwrap rS)) (frz_index sx' (unwrap rE)))"
    unfolding ieval.simps(20) 1 2 3 Let_def prod.case zo_def[symmetric] jf_def[symmetric] as1_def[symmetric]
      lr_def[symmetric] fd_def[symmetric] st s' lv2_def ..
  have e1: "eeval j ts (dabs db) (eabs \<phi>) = (?xs, eabs \<phi>1)" by (rule 20(1)[OF 1])
  have e2: "eeval j ts (Mapping.update (p, m) [] (dabs db)) (eabs \<psi>) = (map vset zs0, eabs \<psi>1)"
    using 20(2)[OF 1[symmetric] refl refl refl 2] by simp
  have e3: "eeval j ts (Mapping.update (p, m) [] (dabs db)) (eabs \<rho>) = (map lset rs, ?g \<rho>1)"
    using eeval_irun[of \<rho> j ts ?db0, OF 20(3)[OF 1[symmetric] refl refl refl 2[symmetric] refl]] 3 by simp
  have r0: "?r0 = \<rho>1"
    using psize_snd_eeval[OF total_eeval[rule_format], of j ts "Mapping.update (p, m) [] (dabs db)" "eabs \<rho>"]
    by (simp add: e3 isize_eabs size_iwrap_def)
  note IHL = 20(4)[OF 1[symmetric] refl refl refl 2[symmetric] refl 3[symmetric] refl refl refl refl refl, folded zo_def, folded as1_def]
  note IHS = 20(5)[OF 1[symmetric] refl refl refl 2[symmetric] refl 3[symmetric] refl refl refl refl refl refl]
  note IHE = 20(6)[OF 1[symmetric] refl refl refl 2[symmetric] refl 3[symmetric] refl refl refl refl refl refl]
  note IHR = 20(7)[OF 1[symmetric] refl refl refl 2[symmetric] refl 3[symmetric] refl refl refl refl refl refl refl, unfolded fst_conv]
  have run: "eeval j ts (Mapping.update (p, m) (replicate (length ts) L) (dabs db)) (eabs \<chi>) =
      map_prod (map lset) ?g (irun (ieval j ts (?upd L)) ts \<chi>)"
    if "\<And>e xs e'. isize e \<le> isize \<chi> \<Longrightarrow> ieval j ts (?upd L) e = (xs, e') \<Longrightarrow> eeval j ts (dabs (?upd L)) (eabs e) = (map vset xs, eabs e')" for L \<chi>
    using eeval_irun[of \<chi> j ts "?upd L", OF that] by simp
  have lr': "(case lv of None \<Rightarrow> None | Some g \<Rightarrow> if map vset zo = [] \<and> as1 \<noteq> []
      then Some (g, eeval j ts (Mapping.update (p, m) (replicate (length ts) (hd as1)) (dabs db)) (eabs \<rho>L)) else None) =
    map_option (apsnd (map_prod (map lset) ?g)) lr"
    unfolding lr_def by (cases lv) (simp_all add: run[OF IHL])
  have fd': "(case sx of FSSep L _ _ _ _ _ _ _ \<Rightarrow>
      Some (eeval j ts (Mapping.update (p, m) (replicate (length ts) L) (dabs db)) (eabs \<rho>S),
        eeval j ts (Mapping.update (p, m) (replicate (length ts) {}) (dabs db)) (eabs \<rho>E)) | _ \<Rightarrow> None) =
    map_option (map_prod (map_prod (map lset) ?g) (map_prod (map lset) ?g)) fd"
    unfolding fd_def by (cases sx) (simp_all add: run[OF IHS] run[OF IHE])
  have ev: "eeval j ts' db' (?g w) = map_prod (map lset) ?g (?evi ts' db' w)" if "size w = size \<rho>1" for ts' db' w
  proof -
    have w: "size w = size ?r0" using that by (simp only: r0)
    have "eeval j ts' (dabs (demb db')) (eabs e) = (map vset xs, eabs e')"
      if "isize e \<le> isize (unwrap w)" "ieval j ts' (demb db') e = (xs, e')" for e xs e'
      by (rule IHR[OF w that])
    from eeval_irun[of "unwrap w" j ts' "demb db'", OF this] show ?thesis by simp
  qed
  have sx: "map_frz_sep id lset (map_frz_sep id LTab sx) = sx"
    by (cases sx) (simp_all add: comp_def map_prod_def case_prod_unfold)
  have "frz_step size (eeval j) (frz_kops m cS) (p, m)
      (Mapping.map_values (\<lambda>_ _. []) db) (frz_fill ng (\<alpha>s @ ?xs)) d po j jf as1 ?xs
      (map_option (apsnd (map_prod (map lset) ?g)) lr)
      (map_option (map_prod (map_prod (map lset) ?g) (map_prod (map lset) ?g)) fd)
      (map_frz_sep id lset (map_frz_sep id LTab sx))
      (?g (IWrap \<rho>S)) (?g (IWrap \<rho>E)) (map_prod ?g (apsnd (apsnd (apsnd (map lset)))) (\<rho>1, ?s)) =
    (case (ys, as', lv', (r, s'), sx', rS, rE) of (ys, as, lv, s, sx, \<rho>S, \<rho>E) \<Rightarrow>
      (map lset ys, as, map_option (apsnd ?g) lv, map_prod ?g (apsnd (apsnd (apsnd (map lset)))) s,
        map_frz_sep id lset sx, ?g \<rho>S, ?g \<rho>E))"
    unfolding st[unfolded r0, symmetric]
    by (rule frz_step_map[where g = ?g and h = lset and N = "size \<rho>1"])
      (simp add: size_iwrap_eabs, erule ev, (rule fo_lops)+, simp)
  moreover have ml: "map lset (drop k (map LTab rb @ rs)) = drop k (rb @ map lset rs)" for k
    by (simp add: drop_map comp_def)
  ultimately have st': "frz_step size (eeval j) (frz_kops m cS) (p, m)
      (Mapping.map_values (\<lambda>_ _. []) (dabs db)) (frz_fill ng (\<alpha>s @ ?xs)) d po j jf as1 ?xs
      (map_option (apsnd (map_prod (map lset) ?g)) lr)
      (map_option (map_prod (map_prod (map lset) ?g) (map_prod (map lset) ?g)) fd) sx
      (eabs \<rho>S) (eabs \<rho>E) (?g \<rho>1, w, pR + length rs, if d = \<infinity> then [] else tq @ ts,
        drop (min jf (pR + length rs) - (pR - length rb)) (rb @ map lset rs)) =
    (map lset ys, as', map_option (apsnd ?g) lv', (?g r, w', pR', tq', map lset rb'), map_frz_sep id lset sx', ?g rS, ?g rE)"
    unfolding map_values_dabs sx s' by (simp add: ml del: drop_append map_append split del: if_split)
  have kl: "frz_keep_lv (map_option (apsnd ?g) l) (eabs \<rho>L) = frz_keep_lv l (IWrap \<rho>L)"
    "frz_keep_st (map_option (apsnd ?g) l) (eabs \<rho>L) = eabs (unwrap (frz_keep_st l (IWrap \<rho>L)))" for l
    by (auto simp: frz_keep_lv_def frz_keep_st_def size_iwrap_def isize_eabs split: option.split)
  have lv2: "(if po then None else map_option (apsnd ?g) lv') = map_option (apsnd ?g) lv2"
    by (simp add: lv2_def)
  have zo: "drop (jfrz - jpsi0) (map vset zs0) = map vset zo" "length (map vset zo) = length zo"
    by (simp_all add: zo_def drop_map)
  have ee: "eeval j ts (dabs db) (eabs (EFrz p m \<phi> \<psi> jfrz jpsi0 jphi \<alpha>s \<rho> w pR tq rb d po ng lv \<rho>L sx cS \<rho>S \<rho>E)) =
    (map vset zo @ map lset ys, EFrz p m (eabs \<phi>1) (eabs \<psi>1) (jf + length ys) (jpsi0 + length zs0) (jphi + length ?xs) as'
      (eabs (unwrap r)) w' pR' tq' (map lset rb') d po ng (frz_keep_lv lv2 (IWrap \<rho>L)) (eabs (unwrap (frz_keep_st lv2 (IWrap \<rho>L))))
      (map_frz_sep id lset sx') cS (frz_uindex sx' (eabs (unwrap rS))) (frz_uindex sx' (eabs (unwrap rE))))"
    unfolding eabs.simps eeval.simps(20) e1 e2 e3 Let_def prod.case zo length_map jf_def[symmetric] as1_def[symmetric]
      lr' fd' comp_def st'[unfolded comp_def] lv2[unfolded comp_def] kl[unfolded comp_def] frz_uindex_map ..
  have "xs = zo @ map (\<lambda>y. vtab (lset y)) ys" and \<phi>': "\<phi>' = EFrz p m \<phi>1 \<psi>1 (jf + length ys) (jpsi0 + length zs0)
      (jphi + length ?xs) as' (unwrap r) w' pR' tq' (map lset rb') d po ng (frz_keep_lv lv2 (IWrap \<rho>L))
      (unwrap (frz_keep_st lv2 (IWrap \<rho>L))) (map_frz_sep id lset sx') cS (frz_index sx' (unwrap rS)) (frz_index sx' (unwrap rE))"
    using 20(8)[unfolded ie] by simp_all
  then show ?case unfolding ee by (simp add: comp_def)
next
  case (11 j ts db I \<phi> first buf nts)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain zs buf' nts' where 2: "iprev_next I (buf @@ xs1) (nts @@ ts) [] = (zs, buf', nts')"
    by (metis prod_cases3)
  show ?case
    using 11(2) 11(1)[OF 1] meprev_next_vset[OF 2] by (auto simp: 1 2 simp del: meprev_next.simps)
next
  case (12 j ts db I \<phi> first nts)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain xs2 first' where f: "(case (xs1, first) of (_ # xs', True) \<Rightarrow> (xs', False) | a \<Rightarrow> a) = (xs2, first')"
    by fastforce
  then have f': "(case (map vset xs1, first) of (_ # xs', True) \<Rightarrow> (xs', False) | a \<Rightarrow> a) = (map vset xs2, first')"
    by (auto split: list.splits bool.splits)
  obtain zs buf' nts' where 2: "iprev_next I (mbuf_t_empty @@ xs2) (nts @@ ts) [] = (zs, buf', nts')"
    by (metis prod_cases3)
  show ?case
    using 12(2) 12(1)[OF 1] f f' meprev_next_vset[OF 2] by (auto simp: 1 2 simp del: meprev_next.simps)
next
  case (21 j ts db p m \<phi> \<psi> i buf)
  let ?evi = "\<lambda>ts db w. map_prod (map (\<lambda>V. VTab None (imat V))) IWrap (ieval j ts db (unwrap w))"
  obtain xs1 i1 buf1 w1 where lp:
    "letpast_meval0 ?evi j i [] (list_of_option buf) (p, m) ts db (IWrap \<phi>) = (xs1, i1, buf1, w1)"
    by (metis prod_cases4)
  have nat: "eeval j ts (dabs db) ((eabs \<circ> unwrap) w) = map_prod (map vset) (eabs \<circ> unwrap) (?evi ts db w)"
    if "size w = size (IWrap \<phi>)" for ts db w
    using 21(1)[OF that] by (cases "ieval j ts db (unwrap w)") (simp add: comp_def)
  have "letpast_meval0 (eeval j) j i (map vset []) (map vset (list_of_option buf)) (p, m) ts (dabs db)
      ((eabs \<circ> unwrap) (IWrap \<phi>)) = (map vset xs1, i1, map_option vset buf1, eabs (unwrap w1))"
    by (subst letpast_meval0_map[where eval = ?evi]) (simp_all only: size_iwrap_eabs comp_def nat[unfolded comp_def], simp add: lp del: One_nat_def)
  then have body: "letpast_meval0 (eeval j) j i [] (list_of_option (map_option vset buf)) (p, m) ts (dabs db)
      (eabs \<phi>) = (map vset xs1, i1, map_option vset buf1, eabs (unwrap w1))"
    by (cases buf) simp_all
  obtain ys \<psi>1 where e: "ieval j ts (Mapping.update (p, m) xs1 db) \<psi> = (ys, \<psi>1)" by fastforce
  show ?case
    using 21(3) 21(2)[OF lp[symmetric] refl refl refl e] body
    by (auto simp: lp e option.map_comp comp_def simp del: One_nat_def)
next
  case (27 j ts db p m lin \<phi> \<psi> i ybuf)
  let ?pm = "(p, m)"
  let ?evi = "\<lambda>ts db w. iset_run (ieval j ts (demb db) (unwrap w))"
  let ?db0 = "Mapping.map_values (\<lambda>_ _. []) db :: database"
  obtain ys0 \<phi>0 where b: "ieval j ts (Mapping.update ?pm [] db) \<phi> = (ys0, \<phi>0)" by fastforce
  have e0: "eeval j ts (Mapping.update ?pm [] (dabs db)) (eabs \<phi>) = (map vset ys0, eabs \<phi>0)"
    using 27(1)[OF b] by simp
  obtain xs1 i1 ybuf1 w1 where lr:
    "(if isize \<phi>0 \<noteq> isize \<phi> then ([], i, ybuf, IWrap \<phi>)
      else letrec_meval0 lin ?evi j ?pm i (ybuf @ map vset ys0) [] ?db0 (IWrap \<phi>0)) = (xs1, i1, ybuf1, w1)"
    by (metis prod_cases4)
  have body: "letrec_meval1 lin (eeval j) j ?pm i ybuf ts (dabs db) (eabs \<phi>) = (xs1, i1, ybuf1, eabs (unwrap w1))"
  proof (cases "isize \<phi>0 = isize \<phi>")
    case False
    then show ?thesis using lr e0 by (auto simp: letrec_meval1_def isize_eabs)
  next
    case True
    have nat: "eeval j [] d ((eabs \<circ> unwrap) w) = apsnd (eabs \<circ> unwrap) (?evi [] d w)"
      if "size w = size (IWrap \<phi>0)" for d w
      using 27(2)[OF b[symmetric] refl _ that, of "[]" d] True
      by (cases "ieval j [] (demb d) (unwrap w)") (simp add: iset_run_def)
    have "letrec_meval0 lin (eeval j) j ?pm i (ybuf @ map vset ys0) [] ?db0 ((eabs \<circ> unwrap) (IWrap \<phi>0)) =
        apsnd (apsnd (apsnd (eabs \<circ> unwrap))) (letrec_meval0 lin ?evi j ?pm i (ybuf @ map vset ys0) [] ?db0 (IWrap \<phi>0))"
      by (rule letrec_meval0_map[where eval = ?evi]) (simp_all only: size_iwrap_eabs comp_def nat[unfolded comp_def])
    with lr True have "letrec_meval0 lin (eeval j) j ?pm i (ybuf @ map vset ys0) [] ?db0 (eabs \<phi>0) =
        (xs1, i1, ybuf1, eabs (unwrap w1))"
      by simp
    then show ?thesis using e0 True by (simp add: letrec_meval1_def isize_eabs)
  qed
  obtain ys \<psi>1 where e: "ieval j ts (Mapping.update ?pm (map (\<lambda>X. vtab X) xs1) db) \<psi> = (ys, \<psi>1)" by fastforce
  have "eeval j ts (dabs (Mapping.update ?pm (map (\<lambda>X. vtab X) xs1) db)) (eabs \<psi>) = (map vset ys, eabs \<psi>1)"
    by (rule 27(3)[OF b[symmetric] refl lr[symmetric] refl refl refl e])
  then show ?case using 27(4) b lr e body by (auto simp: comp_def)
next
  case (24 j ts db m I mr mrs pls Ld dbuf nts daux)
  have R: "map (\<lambda>x. eeval j ts (dabs db) (eabs x)) Ld = map (\<lambda>x. map_prod (map vset) eabs (ieval j ts db x)) Ld"
    by (rule map_eeval_eabs) (rule 24(1))
  show ?case
    using 24(2) by (auto simp add: Let_def comp_def R case_prod_beta simp del: mebufnt_take.simps)
next
  case (25 j ts db m I mr mrs pls Ld dbuf nts t daux)
  have R: "map (\<lambda>x. eeval j ts (dabs db) (eabs x)) Ld = map (\<lambda>x. map_prod (map vset) eabs (ieval j ts db x)) Ld"
    by (rule map_eeval_eabs) (rule 25(1))
  show ?case
    using 25(2) by (auto simp add: Let_def comp_def R case_prod_beta simp del: mebufnt_take.simps)
qed (auto simp: Let_def lookup_dabs split: prod.splits option.splits
  simp del: mebuf2_take.simps mebuf2t_take.simps mebuf2T_take.simps mebufn_take.simps
    mebufnt_take.simps meprev_next.simps mebuf2S_add.simps)
end
