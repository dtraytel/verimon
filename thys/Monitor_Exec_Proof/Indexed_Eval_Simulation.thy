(*<*)
theory Indexed_Eval_Simulation
  imports "Monitor_Exec.Indexed_Eval" Exec_Eval_Simulation Indexed_Windows_Simulation "Monitor_Impl_Proof.Monitor_Instance_Valid"
begin
(*>*)

section \<open>Correctness of indexed evaluation\<close>

subsection \<open>Forgetting the indices\<close>

text \<open>A bucket of an index has the tuples of the one that a join step builds, but maybe in another
  order.  A step then picks the same operand to extend a tuple, as this depends on the lengths only,
  and collects the same set.\<close>

definition same_tuples :: "event_data tuple list \<Rightarrow> event_data tuple list \<Rightarrow> bool" where
  "same_tuples xs ys \<longleftrightarrow> set xs = set ys \<and> length xs = length ys"

lemma ibuckets_key_index:
  assumes "ibuckets B rk = Some h" "a \<in> set (csl A)"
  shows "same_tuples (h (eproj lk a)) (bucket (key_index lk rk A (iset B)) (eproj lk a))"
proof -
  obtain m where fin: "finite (iset B)" and m: "iidx B rk = Some m" and h: "h = (\<lambda>k. csl (ebucket m k))"
    using assms(1) by (auto simp: ibuckets_def split: if_splits)
  let ?S = "{b \<in> iset B. eproj rk b = eproj lk a}"
  let ?l = "bucket (key_index lk rk A (iset B)) (eproj lk a)"
  have 1: "h (eproj lk a) = csl ?S" by (simp add: h iidx_eidx[OF m] ebucket_eidx)
  have 2: "set (csl ?S) = ?S" using fin by (simp add: set_csl_ed)
  have 3: "set ?l = ?S" "distinct ?l"
    using fin by (auto simp: bucket_key_index[OF assms(2)] set_csl_ed distinct_csl_edl)
  show ?thesis
    using distinct_card[OF 3(2)] distinct_card[OF distinct_csl_edl[of ?S]]
    by (simp only: same_tuples_def 1 2 3)
qed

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
  shows "extend_tuple ts ops e es a = extend_tuple ts ops e' es' a"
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

lemma iset_operand: "iset (operand itab us i) = operand (\<lambda>T. T) (map iset us) i"
  by (simp add: operand_def drop_map split: list.split)

lemma extenders_same:
  "list_all2 (same_extender A) (extenders iset itab ibuckets us ops A)
    (set_extenders (map iset us) ops A)"
proof (induct ops)
  case (Cons e ops)
  obtain i p msk where "e = (i, p, msk)" by (cases e)
  then show ?case
    using Cons ibuckets_key_index[of "operand itab us i"]
    by (cases p) (auto simp: extenders_def same_extender_def Let_def iset_operand[symmetric] same_tuples_def split: option.split)
qed (simp add: extenders_def)

lemma iset_join_step: "iset (join_step iset itab ijoin ibuckets us (map iset us) ops A) =
    set_step (map iset us) ops (iset A)"
proof (cases ops)
  case (Cons e ops')
  obtain i p msk where e: "e = (i, p, msk)" by (cases e)
  let ?E = "extenders iset itab ibuckets us ops (iset A)"
  let ?E' = "set_extenders (map iset us) ops (iset A)"
  have same: "fold (extend_tuple ts ops x xs) (csl (iset A)) {} = fold (extend_tuple ts ops x' xs') (csl (iset A)) {}"
    if "?E = x # xs" "?E' = x' # xs'" for ts x xs x' xs'
    using extenders_same[of "iset A" us ops] that by (intro fold_cong extend_tuple_same) auto
  have "?E = [] \<longleftrightarrow> ?E' = []"
    using extenders_same[of "iset A" us ops] by (auto dest: list_all2_lengthD)
  then show ?thesis
    using same by (cases ?E; cases ?E')
      (simp_all add: join_step_def Cons e ijoin_eq iset_operand)
qed (simp add: join_step_def)

lemma iset_eval_group:
  assumes "ts = map iset us"
  shows "iset (eval_group iset itab ijoin ibuckets us ts g) = eval_tables ts g"
proof -
  have "iset (fold (join_step iset itab ijoin ibuckets us (map iset us)) sts A) =
      fold (set_step (map iset us)) sts (iset A)" for sts A
    by (induct sts arbitrary: A) (simp_all add: iset_join_step)
  then show ?thesis by (simp add: assms eval_group_def Let_def iset_operand split: prod.split)
qed

lemma igmulti_join_eq: "iset (igmulti_join ps ns us) = gmulti_join ps ns (map iset us)"
proof -
  have neg: "iset (fold (\<lambda>(p, u) A. ijoin p A False u) (zip ps us) A) =
      fold (\<lambda>(p, u) A. gbin_join p A False u) (zip ps (map iset us)) (iset A)" for ps us A
    by (induct ps us arbitrary: A rule: list_induct2') (simp_all add: ijoin_eq)
  show ?thesis
    by (simp add: igmulti_join_def gmulti_join_def multi_join_def Let_def neg iset_eval_group take_map
        drop_map comp_def split: prod.split)
qed

lemma lookup_dabs: "Mapping.lookup (dabs db) k = map_option (map iset) (Mapping.lookup db k)"
  by (simp add: dabs_def Mapping.lookup_map_values)

lemma dabs_update[simp]: "dabs (Mapping.update k xs db) = Mapping.update k (map iset xs) (dabs db)"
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

lemma map_zip_eq: "length Q = length L \<Longrightarrow> (\<And>q x. (q, x) \<in> set (zip Q L) \<Longrightarrow> f q x = x) \<Longrightarrow>
    map (\<lambda>(q, x). f q x) (zip Q L) = L"
  by (induct Q L rule: list_induct2) auto

lemma eabs_ipin[simp]: "eabs (ipin S \<phi>) = eabs \<phi>"
  by (induct S \<phi> rule: ipin.induct) auto

lemma eabs_eemb[simp]: "eabs (eemb ix rq \<phi>) = \<phi>"
proof (induct ix rq \<phi> rule: eemb.induct)
  case (13 ix rq ps ns Ld dbuf)
  have "map (\<lambda>(q, \<phi>). eabs (eemb ix q \<phi>)) (zip (ands_req ps ns rq (length Ld)) Ld) = Ld"
    by (rule map_zip_eq) (auto intro: 13)
  then show ?case by (simp add: comp_def case_prod_unfold)
qed (auto simp: Let_def comp_def option.map_comp option.map_ident intro!: map_idI)

subsection \<open>Buffers\<close>

lemma mbuf_t_cases_map: "mbuf_t_cases (mbuf_t_map f b) = map_prod (map_option f) (mbuf_t_map f) (mbuf_t_cases b)"
  by transfer (auto split: list.splits)

lemma imebufn_take_ibn:
  "imebufn_take g z buf = (z', buf') \<Longrightarrow> (\<forall>xs z. h (g xs z) = f (map iset xs) (h z)) \<Longrightarrow>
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
    have hd: "map (the \<circ> fst \<circ> mbuf_t_cases) (ibn buf) = map iset (map (the \<circ> fst \<circ> mbuf_t_cases) buf)"
      unfolding ibn_def map_map
    proof (rule map_cong[OF refl])
      fix x
      assume "x \<in> set buf"
      then have "fst (mbuf_t_cases x) \<noteq> None" using False ne by blast
      then show "(the \<circ> fst \<circ> mbuf_t_cases \<circ> mbuf_t_map iset) x = (iset \<circ> (the \<circ> fst \<circ> mbuf_t_cases)) x"
        by (simp add: mbuf_t_cases_map option.map_sel)
    qed
    have t: "map (snd \<circ> mbuf_t_cases) (ibn buf) = ibn (map (snd \<circ> mbuf_t_cases) buf)"
      by (auto simp: ibn_def mbuf_t_cases_map split: prod.splits)
    have u: "imebufn_take g (g (map (the \<circ> fst \<circ> mbuf_t_cases) buf) z) (map (snd \<circ> mbuf_t_cases) buf)
        = (z', buf')"
      using 1(2) False by (simp add: imebufn_take.simps[of g z buf])
    have g: "h (g (map (the \<circ> fst \<circ> mbuf_t_cases) buf) z) = f (map iset (map (the \<circ> fst \<circ> mbuf_t_cases) buf)) (h z)"
      using 1(3) by blast
    have IH: "mebufn_take f (f (map iset (map (the \<circ> fst \<circ> mbuf_t_cases) buf)) (h z))
        (ibn (map (snd \<circ> mbuf_t_cases) buf)) = (h z', ibn buf')"
      using 1(1)[OF False u 1(3)] unfolding g .
    have ne2: "\<not> (ibn buf = [] \<or> (\<exists>x \<in> set (ibn buf). mbuf_t_is_empty x))"
      using False e by blast
    show ?thesis
      by (subst mebufn_take.simps) (simp only: if_not_P[OF ne2] hd t IH)
  qed
qed

lemma map_iset_ipin1[simp]: "map iset (ipin1 q xs) = map iset xs"
  by (simp add: ipin1_def comp_def)

lemma map_iset_ipinl[simp]: "map (map iset) (ipinl qs xss) = map (map iset) xss"
  by (induct qs xss rule: ipinl.induct) simp_all

lemma ibn_add: "ibn (List.map2 (@@) dbuf xss) = mebufn_add (map (map iset) xss) (ibn dbuf)"
  unfolding ibn_def mebufn_add.simps
  by (induct dbuf xss rule: list_induct2') simp_all

lemma mebuf2_take_ib2:
  "mebuf2_take g b = (zs, b') \<Longrightarrow> (\<forall>x y. iset (g x y) = f (iset x) (iset y)) \<Longrightarrow>
   mebuf2_take f (ib2 b) = (map iset zs, ib2 b')"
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
    meprev_next_rev I (mbuf_t_map iset xs) ts (map iset zs) = (map iset zs', mbuf_t_map iset xs', ts')"
proof (induct I xs ts zs arbitrary: zs' xs' ts' rule: iprev_next.induct)
  case (1 I xs ts zs)
  obtain x xr where x: "mbuf_t_cases xs = (x, xr)" by fastforce
  obtain t tr where t: "mbuf_t_cases ts = (t, tr)" by fastforce
  obtain t2 tr2 where t2: "mbuf_t_cases tr = (t2, tr2)" by fastforce
  show ?case
    using 1(1)[OF x[symmetric] _ t[symmetric] _ t2[symmetric]] 1(2)[unfolded iprev_next.simps[of I xs ts zs]]
    by (subst meprev_next_rev.simps)
      (cases x; cases t; cases t2;
        auto simp: x t t2 mbuf_t_cases_map rev_map if_distrib[of iset] empty_table_def cong: if_cong
          split del: if_split)
qed

lemma meprev_next_iset:
  "iprev_next I xs ts [] = (zs, xs', ts') \<Longrightarrow>
    meprev_next I (mbuf_t_map iset xs) ts = (map iset zs, mbuf_t_map iset xs', ts')"
  using iprev_next[of I xs ts "[]"] by (simp add: queue_code(4) del: meprev_next.simps)

subsection \<open>The loop of a past let under a map of tables and state\<close>

lemma letpast_meval0_map:
  fixes g :: "'e1::size \<Rightarrow> 'e2::size"
  assumes sz: "\<And>\<psi>. size (g \<psi>) = size \<psi>"
    and nat: "\<And>ts db \<psi>. size \<psi> = size \<phi> \<Longrightarrow>
      eval' ts (dabs db) (g \<psi>) = map_prod (map iset) g (eval ts db \<psi>)"
  shows "letpast_meval0 eval' j i (map iset ys) (map iset xs) p ts (dabs db) (g \<phi>) =
    map_prod (map iset) (map_prod id (map_prod (map_option iset) g)) (letpast_meval0 eval j i ys xs p ts db \<phi>)"
  using nat
proof (induct eval j i ys xs p ts db \<phi> rule: letpast_meval0.induct)
  case (1 eval j i ys xs p ts db \<phi>)
  obtain ys' \<phi>' where ev: "eval ts (Mapping.update p xs db) \<phi> = (ys', \<phi>')" by fastforce
  have ev': "eval' ts (Mapping.update p (map iset xs) (dabs db)) (g \<phi>) = (map iset ys', g \<phi>')"
    using 1(2)[OF refl, of ts "Mapping.update p xs db"] ev by simp
  show ?case
  proof (cases ys')
    case Nil
    then show ?thesis using ev ev' sz by (subst (1 2) letpast_meval0.simps) simp
  next
    case (Cons y ys'')
    have "letpast_meval0 eval' j (i + length xs) (map iset (ys @ ys')) (map iset ys') p []
        (Mapping.map_values (\<lambda>_ _. []) (dabs db)) (g \<phi>') =
      map_prod (map iset) (map_prod id (map_prod (map_option iset) g))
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
    eeval j ts (dabs db) (eabs x) = (map iset xs, eabs \<phi>')"
  shows "map (\<lambda>x. eeval j ts (dabs db) (eabs x)) Ld = map (\<lambda>x. map_prod (map iset) eabs (ieval j ts db x)) Ld"
proof (rule map_cong[OF refl])
  fix x
  assume x: "x \<in> set Ld"
  obtain xs \<phi>' where "ieval j ts db x = (xs, \<phi>')"
    by (cases "ieval j ts db x")
  then show "eeval j ts (dabs db) (eabs x) = map_prod (map iset) eabs (ieval j ts db x)"
    using assms[OF x] by simp
qed

lemma ieval_fallback: "map_prod (map itab) (eemb IxNone None) E = (xs, \<phi>') \<Longrightarrow> E = (map iset xs, eabs \<phi>')"
  by (cases E) (auto simp: comp_def)

theorem ieval_eeval:
  "ieval j ts db \<phi> = (xs, \<phi>') \<Longrightarrow> eeval j ts (dabs db) (eabs \<phi>) = (map iset xs, eabs \<phi>')"
proof (induction j ts db \<phi> arbitrary: xs \<phi>' rule: ieval.induct)
  case (9 j ts db \<phi> \<psi> q buf)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain ys1 \<psi>1 where 2: "ieval j ts db \<psi> = (ys1, \<psi>1)" by fastforce
  obtain zs buf' where 3: "mebuf2_take iunion (mebuf2_add xs1 ys1 buf) = (zs, buf')"
    by (cases "mebuf2_take iunion (mebuf2_add xs1 ys1 buf)") auto
  have t: "mebuf2_take (\<union>) (ib2 (mebuf2_add xs1 ys1 buf)) = (map iset zs, ib2 buf')"
    by (rule mebuf2_take_ib2[OF 3]) simp
  show ?case
    using 9(3) 9(1)[OF 1] 9(2)[OF refl 1[symmetric] 2] t by (auto simp: 1 2 3)
next
  case (10 j ts db pl \<phi> pos \<psi> q buf)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain ys1 \<psi>1 where 2: "ieval j ts db \<psi> = (ys1, \<psi>1)" by fastforce
  let ?xs = "ipin1 (fst q) xs1"
  let ?ys = "ipin1 (snd q) ys1"
  obtain zs buf' where 3: "mebuf2_take (\<lambda>r1 r2. ijoin pl r1 pos r2) (mebuf2_add ?xs ?ys buf) = (zs, buf')"
    by (cases "mebuf2_take (\<lambda>r1 r2. ijoin pl r1 pos r2) (mebuf2_add ?xs ?ys buf)") auto
  have t: "mebuf2_take (\<lambda>r1 r2. gbin_join pl r1 pos r2) (ib2 (mebuf2_add ?xs ?ys buf)) = (map iset zs, ib2 buf')"
    by (rule mebuf2_take_ib2[OF 3]) (simp add: ijoin_eq)
  then have t': "mebuf2_take (\<lambda>r1 r2. gbin_join pl r1 pos r2) (mebuf2_add (map iset xs1) (map iset ys1) (ib2 buf))
      = (map iset zs, ib2 buf')"
    by (simp only: ib2_add map_iset_ipin1)
  show ?case
    using 10(3) 10(1)[OF 1] 10(2)[OF refl 1[symmetric] 2] t' by (auto simp: 1 2 3)
next
  case (14 j ts db dags \<phi> \<psi> buf rq aux)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain ys1 \<psi>1 where 2: "ieval j ts db \<psi> = (ys1, \<psi>1)" by fastforce
  obtain zs buf' aux' where 3: "iuedsx_eval_since rq dags []
      (mebuf2S_add (map iset xs1) (map iset ys1) ts buf) aux = (zs, buf', aux')"
    by (metis prod_cases3)
  have t: "uedsx_eval_since dags [] (mebuf2S_add (map iset xs1) (map iset ys1) ts buf) (riu aux)
      = (map iset zs, buf', riu aux')"
    using iuedsx_eval_since_abs[of dags "[]" "mebuf2S_add (map iset xs1) (map iset ys1) ts buf"
      aux rq] 3 by simp
  show ?case
    using 14(3) 14(1)[OF 1] 14(2)[OF refl 1[symmetric] 2] t by (auto simp: 1 2 3)
next
  case (15 j ts db dags msk \<phi> \<psi> buf nts t rq aux)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain ys1 \<psi>1 where 2: "ieval j ts db \<psi> = (ys1, \<psi>1)" by fastforce
  let ?B = "mebuf2_add (map iset xs1) (map iset ys1) buf"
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
    using 15(3) 15(1)[OF 1] 15(2)[OF refl 1[symmetric] 2] t u by (auto simp: 1 2 3 4)
next
  case (13 j ts db ps ns Ld pins dbuf)
  let ?R = "map (ieval j ts db) Ld"
  let ?F = "\<lambda>as zs. zs @@ [gmulti_join ps ns as]"
  let ?G = "\<lambda>as zs. zs @@ [igmulti_join ps ns as]"
  have R: "map (\<lambda>x. eeval j ts (dabs db) (eabs x)) Ld =
      map (\<lambda>x. map_prod (map iset) eabs (ieval j ts db x)) Ld"
    by (rule map_eeval_eabs) (rule 13(1))
  obtain zs dbuf' where 3: "imebufn_take ?G mbuf_t_empty (List.map2 (@@) dbuf (ipinl pins (map fst ?R))) = (zs, dbuf')"
    by fastforce
  have t: "mebufn_take ?F mbuf_t_empty (mebufn_add (map (map iset \<circ> fst) ?R) (ibn dbuf)) =
      (mbuf_t_map iset zs, ibn dbuf')"
    using imebufn_take_ibn[OF 3, of "mbuf_t_map iset" ?F] by (simp add: igmulti_join_eq ibn_add comp_def)
  have i: "ieval j ts db (EAnds ps ns Ld (pins, dbuf)) = (Rep_mbuf_t zs, EAnds ps ns (map snd ?R) (pins, dbuf'))"
    using 3 by (simp add: Let_def)
  have e: "eeval j ts (dabs db) (eabs (EAnds ps ns Ld (pins, dbuf))) =
      (map iset (Rep_mbuf_t zs), EAnds ps ns (map (eabs \<circ> snd) ?R) (ibn dbuf'))"
    using t by (simp add: Let_def R comp_def case_prod_beta del: mebufn_take.simps mebufn_add.simps)
  from 13(2) i have xs: "xs = Rep_mbuf_t zs" and \<phi>': "\<phi>' = EAnds ps ns (map snd ?R) (pins, dbuf')"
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
    using 11(2) 11(1)[OF 1] meprev_next_iset[OF 2] by (auto simp: 1 2 simp del: meprev_next.simps)
next
  case (12 j ts db I \<phi> first nts)
  obtain xs1 \<phi>1 where 1: "ieval j ts db \<phi> = (xs1, \<phi>1)" by fastforce
  obtain xs2 first' where f: "(case (xs1, first) of (_ # xs', True) \<Rightarrow> (xs', False) | a \<Rightarrow> a) = (xs2, first')"
    by fastforce
  then have f': "(case (map iset xs1, first) of (_ # xs', True) \<Rightarrow> (xs', False) | a \<Rightarrow> a) = (map iset xs2, first')"
    by (auto split: list.splits bool.splits)
  obtain zs buf' nts' where 2: "iprev_next I (mbuf_t_empty @@ xs2) (nts @@ ts) [] = (zs, buf', nts')"
    by (metis prod_cases3)
  show ?case
    using 12(2) 12(1)[OF 1] f f' meprev_next_iset[OF 2] by (auto simp: 1 2 simp del: meprev_next.simps)
next
  case (21 j ts db p m \<phi> \<psi> i rq buf)
  let ?evi = "\<lambda>ts db w. apsnd IWrap (ieval j ts db (unwrap w))"
  obtain xs1 i1 buf1 w1 where lp:
    "letpast_meval0 ?evi j i [] (list_of_option buf) (p, m) ts db (IWrap \<phi>) = (xs1, i1, buf1, w1)"
    by (metis prod_cases4)
  have nat: "eeval j ts (dabs db) ((eabs \<circ> unwrap) w) = map_prod (map iset) (eabs \<circ> unwrap) (?evi ts db w)"
    if "size w = size (IWrap \<phi>)" for ts db w
    using 21(1)[OF that] by (cases "ieval j ts db (unwrap w)") simp
  have "letpast_meval0 (eeval j) j i (map iset []) (map iset (list_of_option buf)) (p, m) ts (dabs db)
      ((eabs \<circ> unwrap) (IWrap \<phi>)) = (map iset xs1, i1, map_option iset buf1, eabs (unwrap w1))"
    by (subst letpast_meval0_map[where eval = ?evi]) (simp_all only: size_iwrap_eabs comp_def nat[unfolded comp_def], simp add: lp)
  then have body: "letpast_meval0 (eeval j) j i [] (list_of_option (map_option iset buf)) (p, m) ts (dabs db)
      (eabs \<phi>) = (map iset xs1, i1, map_option iset buf1, eabs (unwrap w1))"
    by (cases buf) simp_all
  obtain ys \<psi>1 where e: "ieval j ts (Mapping.update (p, m) xs1 db) \<psi> = (ys, \<psi>1)" by fastforce
  show ?case
    using 21(3) 21(2)[OF lp[symmetric] refl refl refl e] body
    by (auto simp: lp e option.map_comp comp_def)
next
  case 28
  then show ?case
    by (simp only: eabs.simps) (intro ieval_fallback, simp only: ieval.simps)
next
  case (29 j ts db p m lin \<phi> \<psi> i ybuf)
  let ?pm = "(p, m)"
  let ?evi = "\<lambda>ts db w. map_prod (map iset) IWrap (ieval j ts (demb db) (unwrap w))"
  let ?db0 = "Mapping.map_values (\<lambda>_ _. []) db :: database"
  obtain ys0 \<phi>0 where b: "ieval j ts (Mapping.update ?pm [] db) \<phi> = (ys0, \<phi>0)" by fastforce
  have e0: "eeval j ts (Mapping.update ?pm [] (dabs db)) (eabs \<phi>) = (map iset ys0, eabs \<phi>0)"
    using 29(1)[OF b] by simp
  obtain xs1 i1 ybuf1 w1 where lr:
    "(if isize \<phi>0 \<noteq> isize \<phi> then ([], i, ybuf, IWrap \<phi>)
      else letrec_meval0 lin ?evi j ?pm i (ybuf @ map iset ys0) [] ?db0 (IWrap \<phi>0)) = (xs1, i1, ybuf1, w1)"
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
    have "letrec_meval0 lin (eeval j) j ?pm i (ybuf @ map iset ys0) [] ?db0 ((eabs \<circ> unwrap) (IWrap \<phi>0)) =
        apsnd (apsnd (apsnd (eabs \<circ> unwrap))) (letrec_meval0 lin ?evi j ?pm i (ybuf @ map iset ys0) [] ?db0 (IWrap \<phi>0))"
      by (rule letrec_meval0_map[where eval = ?evi]) (simp_all only: size_iwrap_eabs comp_def nat[unfolded comp_def])
    with lr True have "letrec_meval0 lin (eeval j) j ?pm i (ybuf @ map iset ys0) [] ?db0 (eabs \<phi>0) =
        (xs1, i1, ybuf1, eabs (unwrap w1))"
      by simp
    then show ?thesis using e0 True by (simp add: letrec_meval1_def isize_eabs)
  qed
  obtain ys \<psi>1 where e: "ieval j ts (Mapping.update ?pm (map itab xs1) db) \<psi> = (ys, \<psi>1)" by fastforce
  have "eeval j ts (dabs (Mapping.update ?pm (map itab xs1) db)) (eabs \<psi>) = (map iset ys, eabs \<psi>1)"
    by (rule 29(3)[OF b[symmetric] refl lr[symmetric] refl refl refl e])
  then show ?case using 29(4) b lr e body by (auto simp: comp_def)
next
  case (24 j ts db m I mr mrs pls Ld dbuf nts daux)
  have R: "map (\<lambda>x. eeval j ts (dabs db) (eabs x)) Ld = map (\<lambda>x. map_prod (map iset) eabs (ieval j ts db x)) Ld"
    by (rule map_eeval_eabs) (rule 24(1))
  show ?case
    using 24(2) by (auto simp add: Let_def comp_def R case_prod_beta simp del: mebufnt_take.simps)
next
  case (25 j ts db m I mr mrs pls Ld dbuf nts t daux)
  have R: "map (\<lambda>x. eeval j ts (dabs db) (eabs x)) Ld = map (\<lambda>x. map_prod (map iset) eabs (ieval j ts db x)) Ld"
    by (rule map_eeval_eabs) (rule 25(1))
  show ?case
    using 25(2) by (auto simp add: Let_def comp_def R case_prod_beta simp del: mebufnt_take.simps)
qed (auto simp: Let_def lookup_dabs split: prod.splits option.splits
  simp del: mebuf2_take.simps mebuf2t_take.simps mebuf2T_take.simps mebufn_take.simps
    mebufnt_take.simps meprev_next.simps mebuf2S_add.simps)
end
