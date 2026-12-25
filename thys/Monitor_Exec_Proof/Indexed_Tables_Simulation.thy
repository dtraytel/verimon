(*<*)
theory Indexed_Tables_Simulation
  imports "Monitor_Exec.Indexed_Tables" Exec_Until_Simulation "Monitor_Impl_Proof.Monitor_Instance_Valid"
begin
(*>*)

section \<open>Correctness of the indexed join\<close>

subsection \<open>Indices and probes\<close>

lemma fold_union_image: "fold (\<lambda>x acc. acc \<union> f x) l acc = acc \<union> (\<Union>x \<in> set l. f x)"
  by (induct l arbitrary: acc) auto

lemma ebucket_eidx: "ebucket (eidx msk T) k = {y \<in> T. eproj msk y = k}"
  by (auto simp: ebucket_def lookup_eidx)

lemma iprobe_eq:
  "set (csl A) = A \<Longrightarrow>
   iprobe p lk (eidx rk B) A = {emerge p a b | a b. a \<in> A \<and> b \<in> B \<and> eproj lk a = eproj rk b}"
  by (auto simp: iprobe_def fold_union_image ebucket_eidx) metis

lemma iprobe_l_eq:
  "set (csl B) = B \<Longrightarrow>
   iprobe_l p rk (eidx lk A) B = {emerge p a b | a b. a \<in> A \<and> b \<in> B \<and> eproj lk a = eproj rk b}"
  by (simp add: iprobe_l_def fold_union_image ebucket_eidx) blast

lemma ihits_eq: "set (csl K) = K \<Longrightarrow> ihits (eidx msk A) K = {a \<in> A. eproj msk a \<in> K}"
  by (auto simp: ihits_def fold_union_image ebucket_eidx)

subsection \<open>Join of indexed tables\<close>

text \<open>The finiteness test is free on the tree-based sets of the Containers framework, which are
  finite by construction.\<close>

lemma iuse_SomeD:
  assumes "iuse X msk A = Some m \<or> iuse_semi X msk A = Some m"
  shows "m = eidx msk (iset A)" and "set (csl X) = X" and "set (csl (iset A)) = iset A"
  using assms by (auto simp: iuse_semi_def iuse_def set_csl_ed dest!: iidx_eidx split: option.splits if_splits)

theorem ijoin0_eq: "iset (ijoin0 pl A pos B) = gbin_join0 pl (iset A) pos (iset B)"
proof (cases pos)
  case True
  note [simp del] = One_nat_def
  show ?thesis
  proof (cases pl)
    case (EJSub msk)
    show ?thesis
    proof (cases "iuse_semi (iset B) msk A")
      case (Some m)
      note D = iuse_SomeD[OF disjI2[OF Some]]
      show ?thesis by (auto simp: EJSub True Some D(1) ihits_eq[OF D(2)] esemi_def)
    qed (simp add: EJSub True)
  next
    case (EJSup msk)
    show ?thesis
    proof (cases "iuse_semi (iset A) msk B")
      case (Some m)
      note D = iuse_SomeD[OF disjI2[OF Some]]
      show ?thesis by (auto simp: EJSup True Some D(1) ihits_eq[OF D(2)])
    qed (simp add: EJSup True)
  next
    case (EJGen p lk rk)
    show ?thesis
    proof (cases "iuse (iset A) rk B = None \<and> iuse (iset B) lk A = None")
      case False
      let ?J = "{emerge p a b | a b. a \<in> iset A \<and> b \<in> iset B \<and> eproj lk a = eproj rk b}"
      have r: "iprobe p lk m (iset A) = ?J" if "iuse (iset A) rk B = Some m" for m
        using iuse_SomeD[OF disjI1[OF that]] by (simp add: iprobe_eq)
      have l: "iprobe_l p rk m (iset B) = ?J" if "iuse (iset B) lk A = Some m" for m
        using iuse_SomeD[OF disjI1[OF that]] by (simp add: iprobe_l_eq)
      have "set (csl (iset A)) = iset A" "set (csl (iset B)) = iset B"
        using False by (auto dest: iuse_SomeD[OF disjI1])
      note g = ggen_join_eq[OF this]
      show ?thesis using False
        by (cases "iuse (iset A) rk B"; cases "iuse (iset B) lk A")
          (simp_all add: EJGen True r l g)
    qed (simp add: EJGen True)
  qed simp_all
next
  case False
  show ?thesis
  proof (cases pl)
    case (EJSub msk)
    show ?thesis
    proof (cases "iuse_semi (iset B) msk A")
      case (Some m)
      note D = iuse_SomeD[OF disjI2[OF Some]]
      show ?thesis using False by (auto simp: EJSub Some D(1) ihits_eq[OF D(2)] esemi_def)
    qed (simp add: EJSub)
  qed (use False in simp_all)
qed

theorem ijoin_eq: "iset (ijoin pl A pos B) = gbin_join pl (iset A) pos (iset B)"
  by (simp add: ijoin_def gbin_join_def ijoin0_eq)
(*<*)
end
(*>*)
