(*<*)
theory Indexed_Views_Simulation
  imports "Monitor_Exec.Indexed_Views" Multiway_Join_Correctness
begin
(*>*)

section \<open>Correctness of the operations on views\<close>

subsection \<open>Sizes, keys, and building\<close>

lemma vroom_where_eq: "vfin V \<Longrightarrow> vroom_where p n V = n - card (Set.filter p (vset V))"
proof (induct p n V rule: vroom_where.induct)
  case (2 p n V W)
  have "Set.filter p (vset V \<union> vset W) =
      Set.filter p (vset V) \<union> Set.filter (\<lambda>x. x \<notin> vset V \<and> p x) (vset W)" by auto
  then have "card (Set.filter p (vset V \<union> vset W)) =
      card (Set.filter p (vset V)) + card (Set.filter (\<lambda>x. x \<notin> vset V \<and> p x) (vset W))"
    using 2(3) by (auto simp: vfin_finite intro!: card_Un_disjoint)
  then show ?case
    using 2 by (simp add: Let_def vmem_iff)
next
  case (3 p n V t)
  have "Set.filter (\<lambda>x. passes t x \<and> p x) (vset V) = Set.filter p (vset (VSel V t))" by auto
  then show ?case using 3 by (simp add: Let_def vtest_passes)
qed (simp_all add: room_where_def)

lemma vkeys_left: "vfin V \<Longrightarrow> finite K \<Longrightarrow>
    vkeys f V (keys_left n K) = keys_left n (K \<union> Option.these (f ` vset V))"
proof (induct f V "keys_left n K" arbitrary: K rule: vkeys.induct)
  case (1 f V W)
  have "finite (Option.these (f ` vset V))" using 1(3) vfin_finite[of V] by (simp add: Option.these_def)
  then show ?case using 1 by (simp add: image_Un these_Un Un_assoc)
next
  case (2 f V t)
  have "Option.these ((\<lambda>x. if passes t x then f x else None) ` X) = Option.these (f ` Set.filter (passes t) X)" for X
    by (auto simp: in_these_eq image_iff split: if_splits)
  then show ?case using 2 by (simp add: vtest_passes)
qed (simp_all add: add_keys_left vfin_finite finite_uagg)

lemma card_uagg:
  assumes "\<not> g0"
  shows "card (uagg (g0, \<omega>, f, k, pos) T) = card (Option.these (gkey k pos ` T))"
proof -
  have "Option.these (gkey k pos ` T) = {g. grp k pos T g \<noteq> {}}" by (force simp: in_these_eq image_iff)
  moreover have "uagg (g0, \<omega>, f, k, pos) T =
      (\<lambda>g. mkr pos g (eval_agg_op \<omega> (uagg_values f (grp k pos T g)))) ` {g. grp k pos T g \<noteq> {}}"
    using assms by (auto simp only: uagg_eq image_iff simp_thms if_False mem_Collect_eq)
  ultimately show ?thesis by (simp add: card_image inj_on_def)
qed

lemma vroom_eq: "vroom n V = room n (vset V)"
proof -
  have "(case vkeys (gkey k pos) W (keys_left n {}) of None \<Rightarrow> 0 | Some (m, _) \<Rightarrow> m) =
      n - card (uagg (False, \<omega>, f, k, pos) (vset W))" if "vfin W" for \<omega> f k pos W
    using vkeys_left[OF that, of "{}" "gkey k pos" n] card_uagg[of False \<omega> f k pos "vset W"]
    by (simp add: keys_left_def)
  moreover have "vroom_where (\<lambda>_. True) n V = n - card (vset V)" if "vfin V"
    using vroom_where_eq[OF that, of "\<lambda>_. True" n] by (simp add: Set.filter_eq)
  ultimately show ?thesis
    by (cases V) (auto simp: vroom_def room_eq simp del: vroom_where.simps split: bool.split)
qed

lemma kimg_mono: "\<not> is_agg f \<Longrightarrow> X \<subseteq> Y \<Longrightarrow> kimg f X \<subseteq> kimg f Y"
  by (fastforce simp: kimg_iff)

lemma vset_vimg: "\<not> is_agg f \<Longrightarrow> vset (vimg f V) = kimg f (vset V)"
proof (induct f V rule: vimg.induct)
  case (3 f V t)
  have "vset (VSel V t) \<subseteq> vset (vtop V)" using vtop_sub[of "VSel V t"] by simp
  then show ?case
    using 3 kimg_mono[OF 3(2), of "vset (VSel V t)" "vset (vtop V)"] by (auto simp: Let_def split: option.split)
qed (auto simp: kimg_iff)

lemma fold_union_image: "fold (\<lambda>x acc. acc \<union> f x) l acc = acc \<union> (\<Union>x \<in> set l. f x)"
  by (induct l arbitrary: acc) auto

lemma hits_eq:
  assumes "finite K" "\<And>y. h y = {x \<in> T. kapp (KProj msk) x = Some y}"
  shows "hits h K = {x \<in> T. eproj msk x \<in> K}"
  using assms by (auto simp: hits_def fold_union_image set_csl_ed)

lemma removed_eq: "removed A t = Some D \<Longrightarrow> iset A - D = Set.filter (passes t) (iset A)"
  by (induct A t rule: removed.induct)
    (auto simp: hits_eq[unfolded kapp.simps] vfin_finite finite_uagg ibucket_icluster
      dest!: iclu_cluster split: option.splits if_splits)

lemma iset_imat[simp]: "iset (imat V) = vset V"
  by (induct V rule: imat.induct) (auto simp: Let_def set_eq_iff dest!: removed_eq split: option.split)

lemma vkept_iset: "vkept p V = Some A \<Longrightarrow> iset A = vset V"
  by (induct p V arbitrary: A rule: vkept.induct)
    (auto simp: set_eq_iff dest!: removed_eq split: if_splits option.splits)

lemma vset_vagg[simp]: "vset (vagg p V) = uagg p (vset V)"
  by (simp add: vagg_def Let_def vkept_iset split: option.split)

lemma vset_vview[simp]: "vset (vview f V) = kimg f (vset V)"
  by (auto simp: vview_def vset_vimg split: tkey.split view.split)

subsection \<open>Joins\<close>

lemma vsemi_eq:
  assumes "vfin W"
  shows "vsemi msk V W = {x \<in> vset V. eproj msk x \<in> vset W}"
  using assms by (auto simp: vsemi_def hits_eq vclu_Some vfin_finite vmem_iff split: option.split)

lemma vjoin_pos_eq:
  assumes "vfin V" "vfin W"
  shows "vset (vjoin_pos pl V W) = gbin_join0 pl (vset V) True (vset W)"
proof (cases pl)
  case (EJGen p lk rk)
  note f = set_csl_ed[OF vfin_finite[OF assms(1)]] set_csl_ed[OF vfin_finite[OF assms(2)]]
  let ?J = "{emerge p a b | a b. a \<in> vset V \<and> b \<in> vset W \<and> eproj lk a = eproj rk b}"
  have 1: "probe p lk h (vset V) = ?J" if "vclu W (KProj rk) = Some h" for h
    by (auto simp: probe_def fold_union_image f vclu_Some[OF that]) metis
  have 2: "probe_l p rk h (vset W) = ?J" if "vclu V (KProj lk) = Some h" for h
    by (simp add: probe_l_def fold_union_image f vclu_Some[OF that]) blast
  have 3: "ggen_join p lk rk (hits h (eproj rk ` vset W)) (vset W) = ?J" if "vclu V (KProj lk) = Some h" for h
    by (subst ggen_join_eq) (auto simp: hits_eq vclu_Some[OF that] set_csl_ed vfin_finite assms)
  have 4: "ggen_join p lk rk (vset V) (hits h (eproj lk ` vset V)) = ?J" if "vclu W (KProj rk) = Some h" for h
    by (subst ggen_join_eq) (auto simp: hits_eq vclu_Some[OF that] set_csl_ed vfin_finite assms, force)
  show ?thesis by (simp add: EJGen vpart_def 1 2 3 4 ggen_join_eq[OF f] split: option.split)
qed (auto simp: vmem_iff vsemi_eq assms esemi_def)

lemma vjoin_neg_eq: "vset (vjoin_neg pl V W) = gbin_join0 pl (vset V) False (vset W)"
  by (induct pl V W rule: vjoin_neg.induct) (auto simp: vmem_iff esemi_def)

lemma gbin_join_empty: "gbin_join pl {} pos B = {}" "gbin_join pl A pos {} = (if pos then {} else A)"
  by (auto simp: gbin_join_def)

lemma gbin_join_neg: "gbin_join pl A False B = gbin_join0 pl A False (B :: utable)"
  by (cases pl) (auto simp: gbin_join_def esemi_def)

lemma gbin_join_pos:
  assumes "finite (A :: utable)" "finite B"
  shows "gbin_join pl A True B = gbin_join0 pl A True B"
  using ggen_join_eq[OF assms[THEN set_csl_ed]] by (cases pl) (auto simp: gbin_join_def esemi_def)

theorem vset_vjoin: "vset (vjoin pl V pos W) = gbin_join pl (vset V) pos (vset W)"
  by (cases pos) (auto simp: vjoin_def vnone_empty gbin_join_empty vjoin_neg_eq vjoin_pos_eq
    vfin_finite simp flip: gbin_join_neg gbin_join_pos)

global_interpretation view_tables: join_tables vset "\<lambda>X. vtab X" vroom vmem vjoin vbuckets
  by standard (auto simp: vroom_eq vmem_iff vset_vjoin vbuckets_def vfin_finite vclu_Some
      split: if_splits)

theorem vset_vmulti_join: "vset (vmulti_join ps ns Vs) = gmulti_join ps ns (map vset Vs)"
  unfolding vmulti_join_def by (rule view_tables.st_multi_join)

(*<*)
end
(*>*)
