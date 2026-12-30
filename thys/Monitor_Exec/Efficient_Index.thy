(*<*)
theory Efficient_Index
  imports Exec_Until "Monitor_Impl.Monomorphic_Instance"
begin
(*>*)

section \<open>Updates of maps by sets of keys\<close>

text \<open>Code equations that change a map once for each key in a set, instead of walking the whole
  map.\<close>

subsection \<open>Restriction to a key set\<close>

definition mfilter_keys :: "bool \<Rightarrow> 'k set \<Rightarrow> ('k, 'v) mapping \<Rightarrow> ('k, 'v) mapping" where
  "mfilter_keys pos Y m = Mapping.filter (\<lambda>k _. (k \<in> Y) = pos) m"

lemma lookup_mfilter_keys: "Mapping.lookup (mfilter_keys pos Y m) k =
  (if (k \<in> Y) = pos then Mapping.lookup m k else None)"
  by (auto simp: mfilter_keys_def Mapping.lookup_filter split: option.splits)

lemma mfilter_keys_False: "mfilter_keys False Y m = mapping_delete_set m Y"
  by (intro mapping_eqI) (simp add: lookup_mfilter_keys delete_set_lookup)

definition mrestrict1 :: "('k, 'v) mapping \<Rightarrow> 'k \<Rightarrow> ('k, 'v) mapping \<Rightarrow> ('k, 'v) mapping" where
  "mrestrict1 m k acc = (case Mapping.lookup m k of None \<Rightarrow> acc | Some v \<Rightarrow> Mapping.update k v acc)"

lemma lookup_mrestrict1: "Mapping.lookup (mrestrict1 m k acc) k' =
  (if k' = k \<and> Mapping.lookup m k \<noteq> None then Mapping.lookup m k else Mapping.lookup acc k')"
  by (auto simp: mrestrict1_def Mapping.lookup_update' split: option.splits)

lemma comp_fun_idem_mrestrict1: "comp_fun_idem (mrestrict1 m)"
  by unfold_locales (auto simp: fun_eq_iff lookup_mrestrict1 intro!: mapping_eqI)

lift_definition mrestrict1_cfi :: "('k, 'v) mapping \<Rightarrow> ('k, ('k, 'v) mapping) comp_fun_idem"
  is mrestrict1
  by (rule comp_fun_idem_mrestrict1)

lemma lookup_fold_mrestrict1:
  assumes "finite Y"
  shows "Mapping.lookup (Finite_Set.fold (mrestrict1 m) Mapping.empty Y) k =
    (if k \<in> Y then Mapping.lookup m k else None)"
  using assms
proof (induction Y)
  case empty
  then show ?case by simp
next
  case (insert x Y)
  interpret comp_fun_idem "mrestrict1 m" by (rule comp_fun_idem_mrestrict1)
  show ?case
    unfolding fold_insert[OF insert.hyps] lookup_mrestrict1 insert.IH by auto
qed

lemma mfilter_keys_True_fold:
  "finite Y \<Longrightarrow> mfilter_keys True Y m = Finite_Set.fold (mrestrict1 m) Mapping.empty Y"
  by (intro mapping_eqI) (simp add: lookup_mfilter_keys lookup_fold_mrestrict1)

lemma mfilter_keys_code:
  "mfilter_keys pos Y m = (if pos then
     (if finite Y then set_fold_cfi (mrestrict1_cfi m) Mapping.empty Y
      else Code.abort (STR ''mfilter_keys: infinite'') (\<lambda>_. mfilter_keys pos Y m))
   else mapping_delete_set m Y)"
  by (simp add: set_fold_cfi.rep_eq mrestrict1_cfi.rep_eq mfilter_keys_True_fold mfilter_keys_False)

lemma mfilter_keys_RBT_code[code]:
  fixes rbt :: "'k :: ccompare set_rbt"
  shows "mfilter_keys pos (RBT_set rbt) m = (case ID CCOMPARE('k) of
      None \<Rightarrow> Code.abort (STR ''mfilter_keys: ccompare = None'')
        (\<lambda>_. mfilter_keys pos (RBT_set rbt) m)
    | Some _ \<Rightarrow> (if pos then RBT_Set2.fold (mrestrict1 m) rbt Mapping.empty
        else mapping_delete_set m (RBT_set rbt)))"
proof (cases "ID CCOMPARE('k)")
  case None
  then show ?thesis by simp
next
  case (Some c)
  then have "finite (RBT_set rbt)" by (subst RBT_set_conv_keys) auto
  with Some show ?thesis
    by (subst mfilter_keys_code)
      (simp add: set_fold_cfi_RBT[OF mrestrict1_cfi.rep_eq, where s = "STR ''x''"])
qed

lemmas mfilter_keys_fallback_code[code] =
  mfilter_keys_code[of _ "DList_set _"] mfilter_keys_code[of _ "Set_Monad _"]
  mfilter_keys_code[of _ "Collect_set _"] mfilter_keys_code[of _ "Complement _"]

subsection \<open>Key-set folds on trees\<close>

text \<open>On a tree the fold applies its step directly, so that the step's specialisation at the
  monitor's types reaches it.\<close>

declare [[code drop: mapping_delete_set]]

lemma mapping_delete_set_RBT_code[code]:
  fixes rbt :: "'k :: ccompare set_rbt"
  shows "mapping_delete_set m (RBT_set rbt) = (case ID CCOMPARE('k) of
      None \<Rightarrow> Code.abort (STR ''mapping_delete_set: ccompare = None'')
        (\<lambda>_. mapping_delete_set m (RBT_set rbt))
    | Some _ \<Rightarrow> RBT_Set2.fold (\<lambda>k. Mapping.delete k) rbt m)"
proof (cases "ID CCOMPARE('k)")
  case None
  then show ?thesis by simp
next
  case (Some c)
  then have "finite (RBT_set rbt)" by (subst RBT_set_conv_keys) auto
  with Some show ?thesis
    by (subst mapping_delete_set_code)
      (simp add: set_fold_cfi_RBT[OF mapping_delete_set_cfi.rep_eq, where s = "STR ''x''"])
qed

lemmas mapping_delete_set_fallback_code[code] =
  mapping_delete_set_code[of _ "DList_set _"] mapping_delete_set_code[of _ "Set_Monad _"]
  mapping_delete_set_code[of _ "Collect_set _"] mapping_delete_set_code[of _ "Complement _"]

declare [[code drop: upd_set]]

lemma upd_set_RBT_code[code]:
  fixes rbt :: "'k :: ccompare set_rbt"
  shows "upd_set m f (RBT_set rbt) = (case ID CCOMPARE('k) of
      None \<Rightarrow> Code.abort (STR ''upd_set: ccompare = None'') (\<lambda>_. upd_set m f (RBT_set rbt))
    | Some _ \<Rightarrow> RBT_Set2.fold (\<lambda>a. Mapping.update a (f a)) rbt m)"
proof (cases "ID CCOMPARE('k)")
  case None
  then show ?thesis by simp
next
  case (Some c)
  then have "finite (RBT_set rbt)" by (subst RBT_set_conv_keys) auto
  with Some show ?thesis
    by (subst upd_set_code) (simp add: set_fold_cfi_RBT[OF upd_cfi.rep_eq, where s = "STR ''x''"])
qed

lemmas upd_set_fallback_code[code] =
  upd_set_code[of _ _ "DList_set _"] upd_set_code[of _ _ "Set_Monad _"]
  upd_set_code[of _ _ "Collect_set _"] upd_set_code[of _ _ "Complement _"]

subsection \<open>Until's left operand map\<close>

text \<open>The map is restricted to the latest left table by @{const mfilter_keys}.\<close>

declare [[code drop: gadd_new_dq]]

lemma gadd_new_dq_code[code]:
  "gadd_new_dq args msk rel1 rel2 nt aux =
    (let (tp, tss, tables, len, result, a1_map, a2_dq, tstp_dq, dn) =
       gshift_dq args nt aux;
     I = args_ivl args; pos = args_pos args; inz = memL I 0;
     new_tstp = (if inz then Inr tp else Inl nt);
     tstp_dq = dq_push nt tstp_dq;
     P = (\<lambda>t. memL I (nt - dq_nth_s tstp_dq (t - (tp - len)) 0));
     (tbl, a2_dq') = fold (guntil_elem_step_dq a1_map msk pos tp len inz P new_tstp)
       (csl rel2) ({}, a2_dq);
     tables = append_queue (tbl, new_tstp) tables;
     a2_dq = dq_push Mapping.empty a2_dq';
     a1_map = (if pos then mfilter_keys True rel1
       (upd_set a1_map (\<lambda>_. tp) (rel1 - Mapping.keys a1_map)) else upd_set a1_map (\<lambda>_. tp) rel1);
     tss = append_queue nt tss in
     (tp + 1, tss, tables, len + 1, result, a1_map, a2_dq, tstp_dq, dn))"
  unfolding gadd_new_dq_def mfilter_keys_def eq_True ..

(*<*)
end
(*>*)
