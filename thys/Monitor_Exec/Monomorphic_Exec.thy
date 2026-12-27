(*<*)
theory Monomorphic_Exec
  imports Exec_Compiler Efficient_Index "Monitor_Impl.Monomorphic_Instance"
begin
(*>*)



section \<open>Monomorphic executable monitor code\<close>

subsection \<open>Entry points\<close>

text \<open>The front end passes sorted lists to @{text utable_of_list}, which builds the tree in one
  pass, and prints verdicts with @{text urbt_fold}.\<close>

type_synonym udatabase = database

definition utable_of_list :: "event_data list list \<Rightarrow> utable" where
  "utable_of_list xs = set xs"

lemma utable_of_list_code[code]: "utable_of_list xs = RBT_set (rbt_of_sorted_list xs)"
  by (simp add: utable_of_list_def RBT_set_rbt_of_sorted_list ID_ccompare_etuple)

definition uempty_db :: udatabase where "uempty_db = Mapping.empty"

definition urbt_fold :: "_ \<Rightarrow> event_data list set_rbt \<Rightarrow> _ \<Rightarrow> _" where
  "urbt_fold = RBT_Set2.fold"

definition uinsert_table_into_db :: "string8 \<times> nat \<Rightarrow> utable \<Rightarrow> udatabase \<Rightarrow> udatabase" where
  "uinsert_table_into_db p X db = update_mapping_with (\<lambda>_ tbl _. map ((\<union>) X) tbl) p [X] db"

subsection \<open>Join index operations\<close>

text \<open>Lookup and update at the join index's value type, @{typ "event_data tuple list"}, get
  fixed dictionaries and @{const ed_comparator}.\<close>

setup \<open>Monomorphize.monomorphize_cmd
  (let val etuple = "event_data tuple"; val tl = "event_data tuple list" in
    [("Mapping.lookup", "ed_lookup_tuples", [etuple, tl]),
     ("Mapping.update", "ed_update_tuples", [etuple, tl]),
     ("RBT_Mapping2.lookup", "ed_rbt_lookup_tuples", [etuple, tl]),
     ("RBT_Mapping2.insert", "ed_rbt_insert_tuples", [etuple, tl])] end)
  ["etuple_dict_simps"]\<close>

text \<open>The tree's projection is boxed too, or the dictionary is built in it per call.\<close>

setup \<open>Monomorphize.box_cmd
  [("RBT_Mapping2.impl_of", "ed_impl_of_tuples_v", ["event_data tuple", "event_data tuple list"])]\<close>

subsection \<open>Tree primitives at the comparator\<close>

text \<open>Copies of the tree primitives at @{const ed_comparator} call it directly rather than as an
  unknown function argument.\<close>

definition ed_rbtc_lookup :: "(event_data tuple, 'v) rbt \<Rightarrow> event_data tuple \<Rightarrow> 'v option" where
  "ed_rbtc_lookup = rbt_comp_lookup ed_comparator"

lemma ed_rbtc_lookup_simps[code]:
  "ed_rbtc_lookup RBT_Impl.Empty k = None"
  "ed_rbtc_lookup (RBT_Impl.Branch cc l x y r) k =
     (case ed_comparator k x of Lt \<Rightarrow> ed_rbtc_lookup l k | Gt \<Rightarrow> ed_rbtc_lookup r k
        | Eq \<Rightarrow> Some y)"
  unfolding ed_rbtc_lookup_def by simp_all

lemma ed_rbtc_lookup_unfold[code_unfold]: "rbt_comp_lookup ed_comparator = ed_rbtc_lookup"
  by (simp add: ed_rbtc_lookup_def)

definition ed_rbtc_ins :: "(event_data tuple \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> event_data tuple \<Rightarrow> 'v \<Rightarrow>
    (event_data tuple, 'v) rbt \<Rightarrow> (event_data tuple, 'v) rbt" where
  "ed_rbtc_ins = rbt_comp_ins ed_comparator"

lemma ed_rbtc_ins_simps[code]:
  "ed_rbtc_ins f k v RBT_Impl.Empty =
     RBT_Impl.Branch RBT_Impl.R RBT_Impl.Empty k v RBT_Impl.Empty"
  "ed_rbtc_ins f k v (RBT_Impl.Branch RBT_Impl.B l x y r) =
     (case ed_comparator k x of Lt \<Rightarrow> balance (ed_rbtc_ins f k v l) x y r
        | Gt \<Rightarrow> balance l x y (ed_rbtc_ins f k v r)
        | Eq \<Rightarrow> RBT_Impl.Branch RBT_Impl.B l x (f k y v) r)"
  "ed_rbtc_ins f k v (RBT_Impl.Branch RBT_Impl.R l x y r) =
     (case ed_comparator k x of Lt \<Rightarrow> RBT_Impl.Branch RBT_Impl.R (ed_rbtc_ins f k v l) x y r
        | Gt \<Rightarrow> RBT_Impl.Branch RBT_Impl.R l x y (ed_rbtc_ins f k v r)
        | Eq \<Rightarrow> RBT_Impl.Branch RBT_Impl.R l x (f k y v) r)"
  unfolding ed_rbtc_ins_def by simp_all

lemma ed_rbtc_ins_unfold[code_unfold]: "rbt_comp_ins ed_comparator = ed_rbtc_ins"
  by (simp add: ed_rbtc_ins_def)

definition ed_rbtc_insert_with_key :: "(event_data tuple \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> event_data tuple \<Rightarrow>
    'v \<Rightarrow> (event_data tuple, 'v) rbt \<Rightarrow> (event_data tuple, 'v) rbt" where
  "ed_rbtc_insert_with_key = rbt_comp_insert_with_key ed_comparator"

lemma ed_rbtc_insert_with_key_code[code]:
  "ed_rbtc_insert_with_key f k v t = RBT_Impl.paint RBT_Impl.B (ed_rbtc_ins f k v t)"
  by (simp add: ed_rbtc_insert_with_key_def ed_rbtc_ins_def rbt_comp_insert_with_key_def)

lemma ed_rbtc_insert_with_key_unfold[code_unfold]:
  "rbt_comp_insert_with_key ed_comparator = ed_rbtc_insert_with_key"
  by (simp add: ed_rbtc_insert_with_key_def)

definition ed_rbtc_insert :: "event_data tuple \<Rightarrow> 'v \<Rightarrow> (event_data tuple, 'v) rbt \<Rightarrow>
    (event_data tuple, 'v) rbt" where
  "ed_rbtc_insert = rbt_comp_insert ed_comparator"

lemma ed_rbtc_insert_code[code]:
  "ed_rbtc_insert k v t = ed_rbtc_insert_with_key (\<lambda>_ _ nv. nv) k v t"
  by (simp add: ed_rbtc_insert_def ed_rbtc_insert_with_key_def rbt_comp_insert_def)

lemma ed_rbtc_insert_unfold[code_unfold]: "rbt_comp_insert ed_comparator = ed_rbtc_insert"
  by (simp add: ed_rbtc_insert_def)

definition ed_rbtc_del :: "event_data tuple \<Rightarrow> (event_data tuple, 'v) rbt \<Rightarrow>
    (event_data tuple, 'v) rbt" where
  "ed_rbtc_del = rbt_comp_del ed_comparator"

definition ed_rbtc_del_from_left :: "event_data tuple \<Rightarrow> (event_data tuple, 'v) rbt \<Rightarrow>
    event_data tuple \<Rightarrow> 'v \<Rightarrow> (event_data tuple, 'v) rbt \<Rightarrow> (event_data tuple, 'v) rbt" where
  "ed_rbtc_del_from_left = rbt_comp_del_from_left ed_comparator"

definition ed_rbtc_del_from_right :: "event_data tuple \<Rightarrow> (event_data tuple, 'v) rbt \<Rightarrow>
    event_data tuple \<Rightarrow> 'v \<Rightarrow> (event_data tuple, 'v) rbt \<Rightarrow> (event_data tuple, 'v) rbt" where
  "ed_rbtc_del_from_right = rbt_comp_del_from_right ed_comparator"

lemma ed_rbtc_del_simps[code]:
  "ed_rbtc_del x RBT_Impl.Empty = RBT_Impl.Empty"
  "ed_rbtc_del x (RBT_Impl.Branch cc a y s b) =
     (case ed_comparator x y of Lt \<Rightarrow> ed_rbtc_del_from_left x a y s b
        | Gt \<Rightarrow> ed_rbtc_del_from_right x a y s b | Eq \<Rightarrow> RBT_Impl.combine a b)"
  unfolding ed_rbtc_del_def ed_rbtc_del_from_left_def ed_rbtc_del_from_right_def by simp_all

lemma ed_rbtc_del_from_left_simps[code]:
  "ed_rbtc_del_from_left x (RBT_Impl.Branch RBT_Impl.B lt z v rt) y s b =
     balance_left (ed_rbtc_del x (RBT_Impl.Branch RBT_Impl.B lt z v rt)) y s b"
  "ed_rbtc_del_from_left x RBT_Impl.Empty y s b =
     RBT_Impl.Branch RBT_Impl.R (ed_rbtc_del x RBT_Impl.Empty) y s b"
  "ed_rbtc_del_from_left x (RBT_Impl.Branch RBT_Impl.R va vb vc vd) y s b =
     RBT_Impl.Branch RBT_Impl.R
       (ed_rbtc_del x (RBT_Impl.Branch RBT_Impl.R va vb vc vd)) y s b"
  unfolding ed_rbtc_del_def ed_rbtc_del_from_left_def by simp_all

lemma ed_rbtc_del_from_right_simps[code]:
  "ed_rbtc_del_from_right x a y s (RBT_Impl.Branch RBT_Impl.B lt z v rt) =
     balance_right a y s (ed_rbtc_del x (RBT_Impl.Branch RBT_Impl.B lt z v rt))"
  "ed_rbtc_del_from_right x a y s RBT_Impl.Empty =
     RBT_Impl.Branch RBT_Impl.R a y s (ed_rbtc_del x RBT_Impl.Empty)"
  "ed_rbtc_del_from_right x a y s (RBT_Impl.Branch RBT_Impl.R va vb vc vd) =
     RBT_Impl.Branch RBT_Impl.R a y s
       (ed_rbtc_del x (RBT_Impl.Branch RBT_Impl.R va vb vc vd))"
  unfolding ed_rbtc_del_def ed_rbtc_del_from_right_def by simp_all

lemma ed_rbtc_del_unfold[code_unfold]:
  "rbt_comp_del ed_comparator = ed_rbtc_del"
  "rbt_comp_del_from_left ed_comparator = ed_rbtc_del_from_left"
  "rbt_comp_del_from_right ed_comparator = ed_rbtc_del_from_right"
  by (simp_all add: ed_rbtc_del_def ed_rbtc_del_from_left_def ed_rbtc_del_from_right_def)

definition ed_rbtc_delete :: "event_data tuple \<Rightarrow> (event_data tuple, 'v) rbt \<Rightarrow>
    (event_data tuple, 'v) rbt" where
  "ed_rbtc_delete = rbt_comp_delete ed_comparator"

lemma ed_rbtc_delete_code[code]: "ed_rbtc_delete k t = RBT_Impl.paint RBT_Impl.B (ed_rbtc_del k t)"
  by (simp add: ed_rbtc_delete_def ed_rbtc_del_def rbt_comp_delete_def)

lemma ed_rbtc_delete_unfold[code_unfold]: "rbt_comp_delete ed_comparator = ed_rbtc_delete"
  by (simp add: ed_rbtc_delete_def)

subsection \<open>Set operations\<close>

text \<open>The set operations are monomorphised rather than boxed, so that their comparator becomes
  @{const ed_comparator} (@{thm [source] ccomp_etuple}).\<close>

setup \<open>Monomorphize.monomorphize_cmd
  (let val etuple = "event_data tuple" in
    [("sup :: _ set \<Rightarrow> _", "ed_union", [etuple]),
     ("inf :: _ set \<Rightarrow> _", "ed_inter", [etuple]),
     ("Groups.minus_class.minus :: _ set \<Rightarrow> _", "ed_minus", [etuple]),
     ("Set.filter", "ed_filter", [etuple]),
     ("image", "ed_image", [etuple, etuple])] end)
  ["etuple_dict_simps"]\<close>

text \<open>The tree primitives they call are monomorphised with them.\<close>

setup \<open>Monomorphize.monomorphize_cmd
  (let val etuple = "event_data tuple" in
    [("RBT_Mapping2.join", "ed_rbt_join_unit", [etuple, "unit"]),
     ("RBT_Mapping2.meet", "ed_rbt_meet_unit", [etuple, "unit"]),
     ("RBT_Set2.minus", "ed_rbt_set_minus", [etuple]),
     ("RBT_Set2.inter_list", "ed_rbt_inter_list", [etuple])] end)
  ["etuple_dict_simps"]\<close>

subsection \<open>Remaining set and mapping operations\<close>

ML \<open>
val edl = "event_data list"
val edl_value_types =
  [("gcnt", "nat \<times> (event_data list, nat) mapping"),
   ("gsum", "(nat \<times> integer) \<times> (event_data list, nat) mapping"),
   ("asum", "asum")]
\<close>

setup \<open>Monomorphize.monomorphize_cmd
  ([("Set.remove", "edl_remove", [edl])]
   @ maps (fn (tn, ty) =>
       [("Mapping.lookup", "edl_lookup_" ^ tn, [edl, ty]),
        ("Mapping.update", "edl_update_" ^ tn, [edl, ty]),
        ("Mapping.delete", "edl_delete_" ^ tn, [edl, ty]),
        ("RBT_Mapping2.lookup", "edl_rbt_lookup_" ^ tn, [edl, ty]),
        ("RBT_Mapping2.insert", "edl_rbt_insert_" ^ tn, [edl, ty]),
        ("RBT_Mapping2.delete", "edl_rbt_delete_" ^ tn, [edl, ty]),
        ("RBT_Mapping2.join", "edl_rbt_join_" ^ tn, [edl, ty])]) edl_value_types)
  ["etuple_dict_simps"]\<close>

text \<open>On a tree, an image names the specialised insertion, which its unapplied step misses.\<close>

lemma ed_image_rbt[code]:
  "ed_image h (RBT_set rbt) = RBT_Set2.fold (\<lambda>x. ed_insert (h x)) rbt {}"
  unfolding ed_image_def ed_insert_def
  by (simp add: Set_image_code(1) ID_ccompare_etuple ccomp_etuple ID_ceq_etuple comp_def)

text \<open>The other representations reach the image only from a formula the kernel evaluates
  (\<open>EKernel\<close>); a list becomes a tree.\<close>

lemma ed_image_other[code]:
  "ed_image h (Set_Monad xs) = fold (\<lambda>x. ed_insert (h x)) xs {}"
  "ed_image h (DList_set d) = h ` DList_set d"
  "ed_image h (Collect_set P) = h ` Collect_set P"
  "ed_image h (Complement Q) = h ` Complement Q"
proof -
  have "fold (\<lambda>x. Set.insert (h x)) xs A = A \<union> h ` set xs" for A
    by (induct xs arbitrary: A) auto
  then show "ed_image h (Set_Monad xs) = fold (\<lambda>x. ed_insert (h x)) xs {}"
    by (simp add: ed_image_def ed_insert_def Set_Monad_def)
qed (simp_all add: ed_image_def)

text \<open>On a tree, matching a predicate's table is one fold inserting the matches.\<close>

lemma these_image_fold:
  "fold (\<lambda>x acc. case u x of None \<Rightarrow> acc | Some f \<Rightarrow> Set.insert (h f) acc) xs A
   = A \<union> Option.these ((\<lambda>x. map_option h (u x)) ` set xs)"
  by (induct xs arbitrary: A) (auto split: option.splits)

lemma umatch_table_rbt:
  "umatch_table tms cs (RBT_set rbt) = RBT_Set2.fold (\<lambda>x acc. case umatch tms x of None \<Rightarrow> acc
     | Some f \<Rightarrow> ed_insert (map (\<lambda>c. the (f c)) cs) acc) rbt {}"
proof -
  have i: "ID CCOMPARE(event_data list) \<noteq> None" by (simp add: ID_ccompare_etuple)
  show ?thesis
    unfolding umatch_table_def RBT_set_conv_keys[OF i] RBT_Set2.fold_conv_fold_keys' ed_insert_def
      these_image_fold RBT_Set2.keys.rep_eq by simp
qed

subsubsection \<open>Staged matching\<close>

text \<open>A pattern is compiled once per table into one instruction per argument (check a constant,
  bind, or compare with the first argument of the same variable) and the positions of the output
  columns; each tuple is then matched in one walk, without building a binding.\<close>

datatype uins = UConst event_data | UBind | UEq nat | UFail

fun upos :: "Formula.trm list \<Rightarrow> nat \<Rightarrow> nat" where
  "upos [] c = 0"
| "upos (t # ts) c = (if t = Formula.Var c then 0 else Suc (upos ts c))"

definition uins_at :: "Formula.trm list \<Rightarrow> nat \<times> Formula.trm \<Rightarrow> uins" where
  "uins_at tms kt = (case kt of (k, Formula.Const c) \<Rightarrow> UConst c
     | (k, Formula.Var v) \<Rightarrow> (if upos tms v = k then UBind else UEq (upos tms v))
     | _ \<Rightarrow> UFail)"

fun urun :: "event_data list \<Rightarrow> uins list \<Rightarrow> event_data list \<Rightarrow> bool" where
  "urun x [] [] = True"
| "urun x (UConst c # is) (y # ys) = (y = c \<and> urun x is ys)"
| "urun x (UBind # is) (y # ys) = urun x is ys"
| "urun x (UEq k # is) (y # ys) = (y = x ! k \<and> urun x is ys)"
| "urun x _ _ = False"

definition umok :: "Formula.trm list \<Rightarrow> event_data list \<Rightarrow> bool" where
  "umok tms x \<longleftrightarrow> length x = length tms \<and> (\<forall>k < length tms. case tms ! k of
     Formula.Const c \<Rightarrow> x ! k = c | Formula.Var v \<Rightarrow> x ! k = x ! upos tms v | _ \<Rightarrow> False)"

lemma upos_in: "Formula.Var v \<in> set ts \<Longrightarrow> upos ts v < length ts \<and> ts ! upos ts v = Formula.Var v"
  by (induct ts) auto

lemma umok_Nil[simp]: "umok [] x \<longleftrightarrow> x = []"
  by (simp add: umok_def)

lemma umok_Cons_Const: "umok (Formula.Const c # ts) (y # ys) \<longleftrightarrow> y = c \<and> umok ts ys"
  by (auto simp: umok_def All_less_Suc2 nth_Cons' split: trm.splits)

lemma umok_Cons_Var: "umok (Formula.Var w # ts) (y # ys) \<longleftrightarrow>
    umok ts ys \<and> (Formula.Var w \<in> set ts \<longrightarrow> y = ys ! upos ts w)"
proof
  assume A: "umok (Formula.Var w # ts) (y # ys)"
  then have l: "length ys = length ts"
    and B: "\<forall>k < length ts. case ts ! k of Formula.Const c \<Rightarrow> ys ! k = c
      | Formula.Var v \<Rightarrow> ys ! k = (if v = w then y else ys ! upos ts v) | _ \<Rightarrow> False"
    by (auto simp: umok_def All_less_Suc2 split: trm.splits)
  have yw: "y = ys ! upos ts w" if "Formula.Var w \<in> set ts"
    using B[rule_format, of "upos ts w"] upos_in[OF that] by simp
  have "umok ts ys"
    unfolding umok_def
  proof (intro conjI allI impI)
    fix k
    assume k: "k < length ts"
    show "case ts ! k of Formula.Const c \<Rightarrow> ys ! k = c | Formula.Var v \<Rightarrow> ys ! k = ys ! upos ts v
      | _ \<Rightarrow> False"
    proof (cases "ts ! k")
      case (Var v)
      then have "Formula.Var v \<in> set ts"
        using k by (metis nth_mem)
      with B[rule_format, OF k] Var yw show ?thesis
        by (auto split: if_splits)
    qed (use B[rule_format, OF k] in auto)
  qed (rule l)
  then show "umok ts ys \<and> (Formula.Var w \<in> set ts \<longrightarrow> y = ys ! upos ts w)"
    using yw by blast
next
  assume A: "umok ts ys \<and> (Formula.Var w \<in> set ts \<longrightarrow> y = ys ! upos ts w)"
  then have l: "length ys = length ts"
    and B: "\<forall>k < length ts. case ts ! k of Formula.Const c \<Rightarrow> ys ! k = c
      | Formula.Var v \<Rightarrow> ys ! k = ys ! upos ts v | _ \<Rightarrow> False"
    by (auto simp: umok_def)
  have C: "case ts ! k of Formula.Const c \<Rightarrow> ys ! k = c
      | Formula.Var v \<Rightarrow> ys ! k = (if v = w then y else ys ! upos ts v) | _ \<Rightarrow> False"
    if k: "k < length ts" for k
  proof (cases "ts ! k")
    case (Var v)
    then have "Formula.Var v \<in> set ts"
      using k by (metis nth_mem)
    with B[rule_format, OF k] Var A show ?thesis
      by auto
  qed (use B[rule_format, OF k] in auto)
  have C': "\<forall>k < length ts. case ts ! k of Formula.Const c \<Rightarrow> ys ! k = c
      | Formula.Var v \<Rightarrow> ys ! k = (y # ys) ! upos (Formula.Var w # ts) v | _ \<Rightarrow> False"
  proof (intro allI impI)
    fix k
    assume k: "k < length ts"
    show "case ts ! k of Formula.Const c \<Rightarrow> ys ! k = c
      | Formula.Var v \<Rightarrow> ys ! k = (y # ys) ! upos (Formula.Var w # ts) v | _ \<Rightarrow> False"
      using C[OF k] by (cases "ts ! k") auto
  qed
  show "umok (Formula.Var w # ts) (y # ys)"
    using l C' by (simp add: umok_def All_less_Suc2 cong: trm.case_cong)
qed

lemma umatch_umok: "umatch tms x = (if umok tms x
    then Some (\<lambda>v. if Formula.Var v \<in> set tms then Some (x ! upos tms v) else None) else None)"
proof (induct tms x rule: umatch.induct)
  case (2 c ts y ys)
  then show ?case
    by (auto simp: umok_Cons_Const fun_eq_iff)
next
  case (3 w ts y ys)
  then show ?case
    by (auto simp: umok_Cons_Var fun_eq_iff)
qed (auto simp: umok_def)

lemma urun_enumerate: "urun x (map (uins_at tms) (List.indexed_from n ts)) ys \<longleftrightarrow>
    length ys = length ts \<and> (\<forall>k < length ts. case ts ! k of Formula.Const c \<Rightarrow> ys ! k = c
      | Formula.Var v \<Rightarrow> upos tms v = n + k \<or> ys ! k = x ! upos tms v | _ \<Rightarrow> False)"
proof (induct ts arbitrary: n ys)
  case Nil
  then show ?case
    by (cases ys) simp_all
next
  case (Cons t ts)
  note IH = Cons.hyps
  show ?case
  proof (cases ys)
    case Nil
    then show ?thesis
      by (cases t) (simp_all add: uins_at_def)
  next
    case (Cons y ys')
    have step: "urun x (map (uins_at tms) (List.indexed_from n (t # ts))) (y # ys') \<longleftrightarrow>
        (case t of Formula.Const c \<Rightarrow> y = c | Formula.Var v \<Rightarrow> upos tms v = n \<or> y = x ! upos tms v
          | _ \<Rightarrow> False) \<and>
        urun x (map (uins_at tms) (List.indexed_from (Suc n) ts)) ys'"
      by (cases t) (auto simp: uins_at_def)
    show ?thesis
      unfolding Cons step IH[of "Suc n" ys'] by (auto simp: All_less_Suc2 cong: trm.case_cong)
  qed
qed

lemma urun_umok: "urun x (map (uins_at tms) (List.indexed_from 0 tms)) x \<longleftrightarrow> umok tms x"
  unfolding urun_enumerate umok_def
  by (auto split: trm.splits)

lemma umatch_table_rbt_staged[code]:
  "umatch_table tms cs (RBT_set rbt) = (if list_all (\<lambda>c. Formula.Var c \<in> set tms) cs
     then (let is = map (uins_at tms) (List.indexed_from 0 tms); ps = map (upos tms) cs in
       RBT_Set2.fold (\<lambda>x acc. if urun x is x then ed_insert (map ((!) x) ps) acc else acc) rbt {})
     else RBT_Set2.fold (\<lambda>x acc. case umatch tms x of None \<Rightarrow> acc
       | Some f \<Rightarrow> ed_insert (map (\<lambda>c. the (f c)) cs) acc) rbt {})"
proof -
  have m: "(case umatch tms x of None \<Rightarrow> acc | Some f \<Rightarrow> ed_insert (map (\<lambda>c. the (f c)) cs) acc)
      = (if urun x (map (uins_at tms) (List.indexed_from 0 tms)) x
         then ed_insert (map ((!) x) (map (upos tms) cs)) acc else acc)"
    if "list_all (\<lambda>c. Formula.Var c \<in> set tms) cs" for x acc
    using that by (auto simp: umatch_umok urun_umok list_all_iff intro!: arg_cong2[of _ _ _ _ ed_insert])
  show ?thesis
    using m by (simp add: umatch_table_rbt Let_def cong: if_cong)
qed

lemma umatch_table_other[code]:
  "umatch_table tms cs (DList_set d) = Option.these ((\<lambda>x. map_option (\<lambda>f. map (\<lambda>c. the (f c)) cs)
     (umatch tms x)) ` DList_set d)"
  "umatch_table tms cs (Set_Monad xs) = Option.these ((\<lambda>x. map_option (\<lambda>f. map (\<lambda>c. the (f c)) cs)
     (umatch tms x)) ` Set_Monad xs)"
  "umatch_table tms cs (Collect_set P) = Option.these ((\<lambda>x. map_option (\<lambda>f. map (\<lambda>c. the (f c)) cs)
     (umatch tms x)) ` Collect_set P)"
  "umatch_table tms cs (Complement Q) = Option.these ((\<lambda>x. map_option (\<lambda>f. map (\<lambda>c. the (f c)) cs)
     (umatch tms x)) ` Complement Q)"
  by (simp_all add: umatch_table_def)

text \<open>The tree's projection is boxed at these value types too.\<close>

setup \<open>Monomorphize.box_cmd
  (map (fn (tn, ty) => ("RBT_Mapping2.impl_of", "edl_impl_of_" ^ tn ^ "_v", [edl, ty]))
     edl_value_types)\<close>

subsection \<open>Specialised evaluator operations\<close>

text \<open>Specialised at @{typ event_data}, the evaluator's operations take no dictionary and do not
  rebuild the comparator at every call.\<close>

ML \<open>
val exec_elem_consts =
  ["gbin_join", "gbin_join0", "ggen_join", "gindex", "gindex_step",
   "gprobe_step", "gprobe_step_l",
   "esemi", "esemi_idx",
   "ginit_dq", "geval_step_dq", "gshift_dq", "geval_dq",
   "guntil_step_dq", "guntil_elem_step_dq", "gadd_new_dq",
   "tcomp", "tw_init", "tw_push", "tw_update", "tw_result", "tw_empty", "ecomp", "esum_of", "eunion",
   "eraux_shift", "eraux_update", "eraux_eval",
   "rw_init", "rw_front", "rw_move", "rw_pop", "rw_shift", "rw_update", "rw_eval",
   "gnth", "glookup", "gmrtabulate", "geps_lax", "greps_strict", "gleps_strict",
   "grdelta", "gldelta", "gupdate_matchP", "gupdate_matchF_base", "gupdate_matchF_step",
   "gupdate_matchF", "geval_matchF",
   "eidx_add1", "eidx_add", "eidx_del1", "eidx_del", "ebucket", "fold_filter_set",
   "einit_msaux", "ejoin_msaux", "eadd_new_ts_msaux'", "eadd_new_ts_msaux",
   "eadd_new_table_msaux", "eadd_new_table_lz", "egc_msaux", "egc_join_msaux", "egc_join_lz",
   "eshift_end", "eidx_upd", "eidx"]
fun mono_name pre c = pre ^ String.translate (fn #"'" => "a" | ch => String.str ch) c

(* The indexed tables and window structures are defined at event_data already; specialising them still
   fixes the dictionaries of the operations they call, and must happen in the same call as the
   rest, before the operations they call are redirected to their own specialisations. *)
val iwindow_consts =
  ["key_index_step", "key_index", "extenders", "in_operands", "extend_tuple", "join_step",
   "itab", "iset", "iclu", "iderived", "iview", "iensure", "iextend", "iins", "idel", "iadd", "isub",
   "iunion", "iminus",
   "room_where", "room", "leaves_room", "vfew", "vsmall", "vfin", "vnone", "clu_or", "has_key",
   "vclu", "vmem", "vtest", "vset", "vroom_where", "add_key", "add_keys", "vkeys", "vroom", "igroups", "groups_room",
   "hits", "removed", "imat",
   "ikeeps", "vkept", "vagg", "vimg", "vview", "vpart",
   "probe", "probe_l", "vsemi", "vjoin_pos", "vjoin_neg", "vjoin", "vbuckets", "vmulti_join",
   "wtab", "wset", "wins", "wdel", "wadd", "wsub", "wclear", "wtune",
   "icnt_add1", "icnt_del1", "icnt_add", "icnt_del",
   "isw_move", "isw_expire", "isw_add_new_ts", "isw_join", "isw_add_new_table", "isw_result",
   "isw_tune",
   "ieshift_end", "ieadd_new_ts_msaux'", "ieadd_new_ts_msaux", "iegc_msaux",
   "ieadd_new_table_msaux", "ieadd_new_table_lz", "iejoin_msaux", "iegc_join_msaux",
   "iegc_join_lz", "ieresult_msaux", "iems_tune",
   "iuw_extend", "iuw_step", "iuw_shift", "iuw_add_new", "iuw_eval", "iuw_tune"]
\<close>

setup \<open>Monomorphize.monomorphize_cmd
  (map (fn c => (c, mono_name "de_" c, ["event_data"])) exec_elem_consts
   @ [("gupd_nested_step_dq", "de_gupd_nested_step_dq", ["nat + nat", "event_data list"]),
      ("mapping_delete_set", "de_mapping_delete_set_tstp", ["event_data list", "nat + nat"]),
      ("mrestrict1", "de_mrestrict1_nat", ["event_data list", "nat"]),
      ("mrestrict1", "de_mrestrict1_table", ["event_data list", "event_data list set"]),
      ("mfilter_keys", "de_mfilter_keys_nat", ["event_data list", "nat"]),
      ("mfilter_keys", "de_mfilter_keys_table", ["event_data list", "event_data list set"]),
      ("upd_set", "de_upd_set_nat", ["event_data list", "nat"]),
      ("upd_set_keys", "de_upd_set_keys", ["event_data list set", "nat", "event_data list"]),
      ("minus_keys", "de_minus_keys", ["event_data list", "nat"]),
      ("filter_set", "de_filter_set", ["nat", "event_data list"]),
      ("filter_cfi", "de_filter_cfi", ["nat", "event_data list"]),
      ("del_buckets", "de_del_buckets_nat", ["event_data list", "event_data list", "nat"]),
      ("del_buckets1", "de_del_buckets1_nat", ["event_data list", "event_data list", "nat"]),
      ("gjoin_idx", "de_gjoin_idx_nat", ["event_data list", "event_data list", "nat"]),
      ("gjoin_idx1", "de_gjoin_idx1_nat", ["event_data list", "event_data list", "nat"]),
      ("mapping_delete_set", "de_mapping_delete_set_table",
        ["event_data list", "event_data list set"])]
   @ [("wsub_idx", "de_wsub_idx", ["event_data list"]),
      ("igjoin_idx", "de_igjoin_idx_nat", ["event_data list", "nat"])]
   @ map (fn c => (c, mono_name "de_" c, [])) iwindow_consts)
  ["etuple_dict_simps"]\<close>

text \<open>The multi-way join takes its binary join as an argument, where the specialisation redirects
  applied occurrences only, and so do the other operations on tables that it takes.\<close>

lemmas de_join_arguments[code_unfold] = de_gbin_join_def[symmetric] de_room_def[symmetric]
  de_vset_def[symmetric] de_vroom_def[symmetric] de_vmem_def[symmetric] de_vjoin_def[symmetric]
  de_vbuckets_def[symmetric]

text \<open>The deletion of a key set gets the specialised deletion by hand.\<close>

lemma de_mapping_delete_set_table_rbt[code]:
  "de_mapping_delete_set_table m (RBT_set rbt) = RBT_Set2.fold ed_delete_table rbt m"
  by (simp add: de_mapping_delete_set_table_def ed_delete_table_def mapping_delete_set_RBT_code
      ID_ccompare_etuple ccomp_etuple)

subsection \<open>Boxed mapping operations\<close>

text \<open>The unspecialised operations that these call are boxed at the evaluator's value types, so
  that their dictionaries are built once.\<close>

definition edl_mempty_tuples :: "(event_data list, event_data list list) mapping" where
  "edl_mempty_tuples = Mapping.empty"
lemma edl_mempty_tuples_code[code]: "edl_mempty_tuples = RBT_Mapping RBT_Mapping2.empty"
  by (simp only: edl_mempty_tuples_def RBT_Mapping_empty)
lemma edl_mempty_tuples_unfold[code_unfold]:
  "(Mapping.empty :: (event_data list, event_data list list) mapping) = edl_mempty_tuples"
  "(mapping_empty (of_phantom MAPPING_IMPL(event_data list))
      :: (event_data list, event_data list list) mapping) = edl_mempty_tuples"
  by (simp_all add: edl_mempty_tuples_def)

setup \<open>Monomorphize.box_cmd
  (maps (fn (c, nm) => map (fn (tn, ty) => (c, "edl_" ^ nm ^ "_" ^ tn ^ "_v", [edl, ty]))
     (("tuples", "event_data list list") :: edl_value_types))
   [("Mapping.filter", "mfilter"), ("Mapping.keys", "keys"),
    ("Mapping.is_empty", "mis_empty"), ("Mapping.combine", "combine")])\<close>

(*<*)
end
(*>*)
