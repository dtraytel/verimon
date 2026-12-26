(*<*)
theory Indexed_Eval_Simulation
  imports "Monitor_Exec.Indexed_Eval" Exec_Eval_Simulation Indexed_Views_Simulation Indexed_Windows_Simulation "Monitor_Impl_Proof.Monitor_Instance_Valid"
begin
(*>*)

section \<open>Correctness of indexed evaluation\<close>

subsection \<open>Forgetting the indices\<close>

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

lemma eabs_iplain[simp]: "eabs (iplain \<phi>) = \<phi>"
  by (induct \<phi> rule: iplain.induct)
    (auto simp: comp_def option.map_comp option.map_ident intro!: map_idI)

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

subsection \<open>Evaluator\<close>

text \<open>Evaluation over indexed tables computes what @{const eeval} computes once the indices are
  forgotten.\<close>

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

lemma ieval_fallback: "map_prod (map (\<lambda>X. vtab X)) iplain E = (xs, \<phi>') \<Longrightarrow> E = (map vset xs, eabs \<phi>')"
  by (cases E) (auto simp: comp_def)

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
  obtain zs buf' aux' where 3: "iuedsx_eval_since rq dags []
      (mebuf2S_add (map vset xs1) (map vset ys1) ts buf) aux = (zs, buf', aux')"
    by (metis prod_cases3)
  have t: "uedsx_eval_since dags [] (mebuf2S_add (map vset xs1) (map vset ys1) ts buf) (riu aux)
      = (map iset zs, buf', riu aux')"
    using iuedsx_eval_since_abs[of dags "[]" "mebuf2S_add (map vset xs1) (map vset ys1) ts buf"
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
  case (27 j ts db x)
  then show ?case by (cases "eeval j ts (dabs db) x") (auto simp: comp_def)
next
  case 20
  then show ?case by (intro ieval_fallback) (simp only: ieval.simps)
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
  case 28
  then show ?case
    by (simp only: eabs.simps) (intro ieval_fallback, simp only: ieval.simps)
next
  case (29 j ts db p m lin \<phi> \<psi> i ybuf)
  let ?pm = "(p, m)"
  let ?evi = "\<lambda>ts db w. map_prod (map vset) IWrap (ieval j ts (demb db) (unwrap w))"
  let ?db0 = "Mapping.map_values (\<lambda>_ _. []) db :: database"
  obtain ys0 \<phi>0 where b: "ieval j ts (Mapping.update ?pm [] db) \<phi> = (ys0, \<phi>0)" by fastforce
  have e0: "eeval j ts (Mapping.update ?pm [] (dabs db)) (eabs \<phi>) = (map vset ys0, eabs \<phi>0)"
    using 29(1)[OF b] by simp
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
      using 29(2)[OF b[symmetric] refl _ that, of "[]" d] True
      by (cases "ieval j [] (demb d) (unwrap w)") simp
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
    by (rule 29(3)[OF b[symmetric] refl lr[symmetric] refl refl refl e])
  then show ?case using 29(4) b lr e body by (auto simp: comp_def)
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
