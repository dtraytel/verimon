(*<*)
theory Optimized_Agg_Temporal_Valid
  imports "Monitor_Impl.Optimized_Agg_Temporal" Optimized_Since_Valid Optimized_Until_Valid "Monitor_Impl.Optimized_Agg_Valid"
begin
(*>*)

section \<open>Correctness of aggregating Since\<close>

subsection \<open>Since with aggregation\<close>

lemma valid_init_mmasaux: 
  assumes "set L \<subseteq> set R" "distinct L" "distinct R"
  shows "valid_mmasaux (init_args I n L R b agg) 0
  (init_mmasaux (init_args I n L R b agg)) []"
proof(cases agg)
  case None
  then show ?thesis using valid_init_mmsaux[OF assms, of I n b agg] by(simp only:init_args_def init_mmasaux.simps) simp
next
  case (Some aggargs)
  show ?thesis using Some valid_init_mmsaux[OF assms, of I n b agg] 
     valid_init_maggaux[of aggargs] by(cases "type_restr aggargs {}") (auto simp: init_args_def) 
qed

lemma valid_add_new_table_mmasaux_unfolded:
  assumes "valid_mmasaux args cur ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) auxlist"
  and "table (args_R args) rel2"
  shows "valid_mmasaux args cur (add_new_table_mmasaux args rel2 ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux))
    (case auxlist of [] => [(cur, rel2)] | 
    ((t, y) # ts) \<Rightarrow> if t = cur then (t, y \<union> rel2) # ts else (cur, rel2) # auxlist)"
proof -
  let ?msaux = "(nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since)"
  let ?msaux' = "add_new_table_mmsaux args rel2 ?msaux"
  obtain nt' gc' data_prev' data_in' table_in' wf_table_in' tuple_in' wf_table_since' tuple_since'
    where split: "?msaux' = (nt', gc', data_prev', data_in', table_in', wf_table_in', tuple_in', wf_table_since', tuple_since')" by fastforce 
  have valid_msaux: "valid_mmsaux args cur ?msaux auxlist" using assms(1) by(auto split:option.splits) 
  note valid_msaux' = valid_add_new_table_mmsaux[OF valid_msaux assms(2)] 
  show ?thesis
  proof(cases "memL (args_ivl args) 0")
    case True
    then have tuple_in_eq: "Mapping.keys tuple_in' = Mapping.keys tuple_in \<union> (rel2 - Mapping.keys tuple_in)" 
      using split Mapping_upd_set_keys[of tuple_in] by auto
    have table_in'_def: "table_in' = Mapping.keys tuple_in \<union> rel2" 
      using True split valid_msaux by simp
    show ?thesis
    proof(cases "args_agg args")
      case None
      then show ?thesis using True valid_msaux' assms(1) by(auto simp del:valid_mmsaux.simps split:option.splits)
    next
      case (Some aggargs)
      then have some_aggargs: "args_agg args = Some aggargs" by auto
      then obtain msaux' aggaux' where new_def: "(msaux', aggaux') = add_new_table_mmasaux args rel2 (?msaux, aggaux)"
        by(auto split:prod.splits)
      show ?thesis
      proof(cases aggaux')
        case None
        then show ?thesis using Some new_def valid_msaux' by(auto simp del:valid_mmsaux.simps)
      next
        case (Some a)
        then obtain aux where [simp]: "aggaux = Some aux" using new_def some_aggargs by(cases aggaux) (auto split:if_splits) 
        then have valid_maggaux: "valid_maggaux aggargs aux (Mapping.keys tuple_in)" 
          using assms(1) some_aggargs
          by auto
        show ?thesis
        proof(cases "memL (args_ivl args) 0")
          case True
          then have finite: "finite (rel2 - Mapping.keys tuple_in)" 
            using new_def some_aggargs Some by(simp del:insert_maggaux.simps split:prod.splits if_splits)
          then show ?thesis using True Some some_aggargs new_def valid_msaux' valid_insert_maggaux[OF valid_maggaux finite] split tuple_in_eq
            by(simp add: table_in'_def del:valid_mmsaux.simps split:prod.splits if_splits)
        next
          case False
          then show ?thesis using assms(1) valid_maggaux some_aggargs valid_msaux' by simp
        qed
      qed
    qed
  next
    case False
    then have "Mapping.keys tuple_in' = Mapping.keys tuple_in" using split by auto
    then show ?thesis using False valid_msaux' assms(1) by(auto simp del:valid_mmsaux.simps split:option.splits)
  qed
qed

lemma valid_add_new_table_mmasaux:
  assumes valid_before: "valid_mmasaux args cur (mmsaux, aux) auxlist"
  and table_X: "table (args_R args) X"
  shows "valid_mmasaux args cur (add_new_table_mmasaux args X (mmsaux, aux))
    (case auxlist of
      [] => [(cur, X)]
    | ((t, y) # ts) \<Rightarrow> if t = cur then (t, y \<union> X) # ts else (cur, X) # auxlist)"
  using valid_add_new_table_mmasaux_unfolded assms
  by (cases mmsaux) fast

subsubsection \<open>Join and garbage collection\<close>

lemma valid_join_mmasaux_unfolded:
  assumes "valid_mmasaux args cur ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) auxlist"
  and "table (args_L args) rel1"
  shows "valid_mmasaux args cur (join_mmasaux args rel1 ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux))
    (map (\<lambda>(t, rel). (t, join (args_R args) rel (args_pos args) (args_L args) rel1)) auxlist)"
proof -
  let ?msaux = "(nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since)"
  let ?msaux' = "join_mmsaux args rel1 ?msaux"
  let ?p1 = "join_filter_cond (args_pos args) rel1"
  let ?p2 = "\<lambda>k _. join_cond (args_pos args) rel1 (restrict (args_L args) (args_R args) k)"
  have valid_msaux: "valid_mmsaux args cur ?msaux auxlist" using assms(1) by(auto split:option.splits) 
  note valid_msaux' = valid_join_mmsaux[OF valid_msaux assms(2)]
  have keys_in: "Mapping.keys tuple_in = table_in"
    using valid_msaux
    by auto
  show ?thesis
  proof(cases "args_agg args")
    case None
    then show ?thesis using valid_msaux' by(auto simp del:valid_mmsaux.simps split:if_splits) 
  next
    case (Some aggargs)
    then have some_aggargs: "args_agg args = Some aggargs" by auto
    show ?thesis 
    proof(cases "args_L args = []")
      case True
      let ?temp = "let take_all = (args_pos args \<longleftrightarrow> [] \<in> rel1); 
      table_in' = (if take_all then table_in else {});
      wf_table_in' = (if take_all then wf_table_in else wf_table_of_set_args args {});
      tuple_in' = (if take_all then tuple_in else Mapping.empty);
      aggaux' = (if take_all then aggaux else init_maggaux' aggargs);
      wf_table_since' = (if take_all then wf_table_since else wf_table_of_set_args args {});
      tuple_since = (if take_all then tuple_since else Mapping.empty) in
      ((nt, gc, data_prev, data_in, table_in', wf_table_in', tuple_in', wf_table_since', tuple_since), aggaux')"
      have *: "join_mmasaux args rel1 ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) = ?temp" 
        using Some True by auto
      have "valid_mmasaux args cur ?temp (map (\<lambda>(t, rel). (t, join (args_R args) rel (args_pos args) (args_L args) rel1)) auxlist)"
        using valid_msaux' True valid_init_maggaux assms(1) some_aggargs
        by(simp del:valid_mmsaux.simps init_maggaux.simps split:if_splits option.splits prod.splits) (metis case_prodD)
      then show ?thesis using * by presburger
    next
      case False
      show ?thesis
      proof (cases "args_L args = args_R args")
        case eq: True
        let ?temp = "let in_del = (if args_pos args then table_in - rel1 else table_in \<inter> rel1);
          tuple_in' = mapping_delete_set tuple_in in_del;
          table_in' = table_in - in_del;
          wf_table_in' = wf_table_upd args tuple_in' (\<lambda>_. wf_table_of_set_args args table_in');
          tuple_since' = Mapping.filter (\<lambda>as _. join_cond (args_pos args) rel1 as) tuple_since;
          wf_table_since' = wf_table_upd args tuple_since' (\<lambda>_. wf_table_of_set_args args (Mapping.keys tuple_since')) in
          ((nt, gc, data_prev, data_in, table_in', wf_table_in', tuple_in', wf_table_since', tuple_since'), delete_maggaux' aggargs in_del aggaux)"
        have *: "join_mmasaux args rel1 ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) = ?temp"
          using False eq some_aggargs by auto
        have "valid_mmasaux args cur ?temp (map (\<lambda>(t, rel). (t, join (args_R args) rel (args_pos args) (args_L args) rel1)) auxlist)"
        proof(cases aggaux)
          case None
          then show ?thesis using some_aggargs valid_msaux' False eq by(simp del:valid_mmsaux.simps)
        next
          case (Some a)
          then have valid_maggaux: "valid_maggaux aggargs a (Mapping.keys tuple_in)" using some_aggargs assms(1) by auto
          have in_del_sub: "(if args_pos args then table_in - rel1 else table_in \<inter> rel1) \<subseteq> Mapping.keys tuple_in"
            by (auto simp: keys_in)
          show ?thesis using valid_delete_maggaux[OF valid_maggaux in_del_sub] some_aggargs Some valid_msaux' False eq
            by (auto simp del:delete_maggaux.simps valid_mmsaux.simps simp: keys_in split:option.splits prod.splits if_splits)
        qed
        then show ?thesis using * by presburger
      next
        case neq: False
      let ?temp = "let wf_X = wf_table_of_idx (wf_idx_of_set (args_L args) (args_L args) rel1);
        wf_in_del = (if args_pos args then wf_table_antijoin else wf_table_join) wf_table_in wf_X;
        in_del = wf_table_set wf_in_del;
        tuple_in' = mapping_delete_set tuple_in in_del;
        table_in' = table_in - in_del;
        wf_table_in' = wf_table_antijoin wf_table_in wf_in_del;
        wf_since_del = (if args_pos args then wf_table_antijoin else wf_table_join) wf_table_since wf_X;
        since_del = wf_table_set wf_since_del;
        tuple_since' = mapping_delete_set tuple_since since_del;
        wf_table_since' = wf_table_antijoin wf_table_since wf_since_del in
        ((nt, gc, data_prev, data_in, table_in', wf_table_in', tuple_in', wf_table_since', tuple_since'), delete_maggaux' aggargs in_del aggaux)"
      have *: "join_mmasaux args rel1 ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) = ?temp" 
        using False neq some_aggargs by auto
      have "valid_mmasaux args cur ?temp (map (\<lambda>(t, rel). (t, join (args_R args) rel (args_pos args) (args_L args) rel1)) auxlist)" 
      proof(cases aggaux)
        case None
        then show ?thesis using some_aggargs valid_msaux' False neq by(simp del:valid_mmsaux.simps) 
      next
        case (Some a)
        then have valid_maggaux: "valid_maggaux aggargs a (Mapping.keys tuple_in)" using some_aggargs assms(1) by auto
        have L_R: "set (args_L args) \<subseteq> set (args_R args)"
          and distL: "distinct (args_L args)" and distR: "distinct (args_R args)"
          and sig_in: "wf_table_sig wf_table_in = args_R args"
          and table_in: "wf_table_set wf_table_in = table_in"
          and tab_in: "table (args_R args) table_in"
          using valid_msaux keys_in
          by auto
        have aux: "wf_idx_sig (wf_idx_of_set (args_L args) (args_L args) rel1) = args_L args"
          by (simp add: wf_idx_sig_of_set distL)
        have aux_set: "wf_idx_set (wf_idx_of_set (args_L args) (args_L args) rel1) = rel1"
          using assms(2) by (auto simp: wf_idx_set_of_set distL dest: tableD)
        note sub = join_sub[OF distR distL tab_in assms(2) L_R]
        have cols: "cols_union (args_R args) (args_L args) = args_R args"
          using L_R by (rule cols_union_subset)
        show ?thesis using
            valid_delete_maggaux[OF valid_maggaux,
              where ?Y="wf_table_set ((if args_pos args then wf_table_antijoin else wf_table_join) wf_table_in (wf_table_of_idx (wf_idx_of_set (args_L args) (args_L args) rel1)))"]
              some_aggargs Some valid_msaux' False neq mapping_filter_keys_diff[of _ tuple_in, symmetric]
          by (auto simp del:delete_maggaux.simps valid_mmsaux.simps simp: keys_in table_in
              wf_table_set_antijoin wf_table_set_join sig_in aux aux_set L_R sub split:option.splits prod.splits if_splits)
      qed
      then show ?thesis using * by presburger
      qed
    qed
  qed
qed

lemma valid_join_mmasaux: "valid_mmasaux args cur (mmsaux, aux) auxlist \<Longrightarrow>
  table (args_L args) X \<Longrightarrow> valid_mmasaux args cur
  (join_mmasaux args X (mmsaux, aux)) (map (\<lambda>(t, rel). (t, join (args_R args) rel (args_pos args) (args_L args) X)) auxlist)"
  using valid_join_mmasaux_unfolded by (cases mmsaux) fast

lemma gc_join_mmasaux_alt: "gc_join_mmasaux args rel1 (mmsaux, aux) = join_mmasaux args rel1 ((gc_mmsaux args mmsaux), aux) \<or>
  gc_join_mmasaux args rel1 (mmsaux, aux) = join_mmasaux args rel1 (mmsaux, aux)"
  by(cases mmsaux) (auto simp only: gc_join_mmasaux.simps split: if_splits)

lemma valid_gc_mmasaux_unfolded:
  assumes valid_before: "valid_mmasaux args cur ((nt, gc, data_prev, data_in, table_in, wf_table_in,
    tuple_in, wf_table_since, tuple_since), aux) ys"
  shows "valid_mmasaux args cur (gc_mmsaux args (nt, gc, data_prev, data_in, table_in, wf_table_in,
    tuple_in, wf_table_since, tuple_since), aux) ys"
proof -
  have valid_msaux: "valid_mmsaux args cur (nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since) ys" using valid_before
    by(simp del:valid_mmsaux.simps split:option.splits)
  note valid_msaux' = valid_gc_mmsaux_unfolded[OF valid_msaux]
  show ?thesis using valid_gc_mmsaux_unfolded[OF valid_msaux] valid_before
    by(simp split:option.splits prod.splits) 
qed

lemma valid_gc_mmasaux: "valid_mmasaux args cur (mmsaux, aux) ys \<Longrightarrow> valid_mmasaux args cur ((gc_mmsaux args mmsaux), aux) ys"
  using valid_gc_mmasaux_unfolded by (cases mmsaux) fast

lemma valid_gc_join_mmasaux:
  assumes "valid_mmasaux args cur (mmsaux, aux) auxlist" "table (args_L args) rel1"
  shows "valid_mmasaux args cur (gc_join_mmasaux args rel1 (mmsaux, aux))
    (map (\<lambda>(t, rel). (t, join (args_R args) rel (args_pos args) (args_L args) rel1)) auxlist)"
  using gc_join_mmasaux_alt[of args rel1 mmsaux aux]
  valid_gc_mmasaux[OF assms(1)] valid_join_mmasaux using assms by presburger

subsubsection \<open>New timestamps and result\<close>

lemma valid_shift_end_mmasaux_unfolded:
  assumes valid_before: "valid_mmasaux args cur
    ((ot, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) auxlist"
  and nt_mono: "nt \<ge> cur"
  shows "valid_mmasaux args cur (shift_end_mmasaux args nt
    ((ot, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux))
    (filter (\<lambda>(t, rel). memR (args_ivl args) (nt - t)) auxlist)"
proof -
  let ?msaux = "(ot, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since)"
  obtain data_in' discard where takedrop_def: "(data_in', discard) = takedropWhile_queue (\<lambda>(t, X). \<not> memR (args_ivl args) (nt - t)) data_in"
    by (metis old.prod.exhaust)
  obtain msaux' aggaux' where updated_def: "shift_end_mmasaux args nt ((ot, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) = (msaux', aggaux')"
    by fastforce
  then obtain ot' gc' data_prev' data_in' table_in' wf_table_in' tuple_in' wf_table_since' tuple_since' where split:
    "msaux' = (ot', gc', data_prev', data_in', table_in', wf_table_in', tuple_in', wf_table_since', tuple_since')"
    by (cases msaux') auto
  have tbl: "table_in = Mapping.keys tuple_in" using valid_before by auto
  have valid_msaux: "valid_mmsaux args cur ?msaux auxlist" using assms(1) by(auto split:option.splits) 
  show ?thesis
  proof(cases "args_agg args")
    case None
    then show ?thesis using valid_shift_end_mmsaux[OF valid_msaux assms(2)] takedrop_def
      by(auto simp del:valid_mmsaux.simps split:prod.splits) 
  next
    case (Some aggargs)
    have valid_maggaux: "valid_maggaux' aggargs aggaux (Mapping.keys tuple_in)" using valid_before Some by auto
    define empty where "empty = ({} :: event_data table)"
    obtain to_del where *: "(tuple_in', to_del) = fold filter_set discard (tuple_in, empty)" 
      "aggaux' = delete_maggaux' aggargs to_del aggaux" 
      "table_in' = table_in - to_del"
      using split updated_def Some takedrop_def empty_def 
      by(auto simp del: takedropWhile_queue.simps dropWhile_queue.simps split:prod.splits option.splits)
    then have "msaux' = shift_end args nt (ot, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since)"
      using  valid_before Some split updated_def takedrop_def
      by(auto simp del: valid_mmsaux.simps dropWhile_queue.simps takedropWhile_queue.simps split:prod.splits)
    then have valid_msaux': "valid_mmsaux args cur msaux' (filter (\<lambda>(t, rel). memR (args_ivl args) (nt - t)) auxlist)"
      using valid_shift_end_mmsaux[OF valid_msaux assms(2)] by simp
    have subs: "to_del \<subseteq> Mapping.keys tuple_in" using *(1) empty_def
    proof(induction discard arbitrary: empty tuple_in)
      case Nil
      then show ?case using Nil by auto
    next
      case (Cons a discard)
      then obtain X t where aux: "a = (t, X)" by fastforce
      then show ?case using Cons.IH[OF Cons(2)[unfolded aux fold.simps comp_def filter_set.simps Let_def]]
      by auto (metis (no_types, opaque_lifting) Cons.prems(1) Cons.prems(2) Mapping_keys_intro empty_iff fold_filter_set_None)
  qed
    have "valid_maggaux' aggargs aggaux' table_in'"
    proof(cases aggaux)
      case None
      then show ?thesis using *(2) by auto
    next
      case (Some a)
      then have **: "valid_maggaux aggargs a (Mapping.keys tuple_in)" using valid_maggaux by auto
      show ?thesis unfolding *(2-3) tbl using valid_delete_maggaux[OF ** subs] Some
        by (auto simp del:delete_maggaux.simps split:if_splits)
    qed
    then show ?thesis using Some valid_msaux' takedrop_def updated_def split
      by(auto simp del:shift_end_mmasaux.simps valid_maggaux.simps takedropWhile_queue.simps dropWhile_queue.simps valid_mmsaux.simps split:option.splits prod.splits)
  qed
qed

lemma valid_shift_end_mmasaux: "valid_mmasaux args cur (mmsaux, aux) auxlist \<Longrightarrow> nt \<ge> cur \<Longrightarrow>
  valid_mmasaux args cur (shift_end_mmasaux args nt (mmsaux, aux))
  (filter (\<lambda>(t, rel). memR (args_ivl args) (nt - t)) auxlist)"
  using valid_shift_end_mmasaux_unfolded by (cases mmsaux) fast

lemma valid_add_new_ts_mmasaux'_unfolded:
  assumes valid_before: "valid_mmasaux args cur ((ot, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) auxlist"
  and nt_mono: "nt \<ge> cur"
  shows "valid_mmasaux args nt (add_new_ts_mmasaux' args nt
    ((ot, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux)) auxlist"
proof -
  let ?msaux = "(ot, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since)"
  obtain data_prev' move where takedrop_def: "(data_prev', move) = takedropWhile_queue (\<lambda>(t, X). memL (args_ivl args) (nt - t)) data_prev"
    by (metis old.prod.exhaust)
  obtain msaux' aggaux' where updated_def: "add_new_ts_mmasaux' args nt ((ot, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) = (msaux', aggaux')"
    by fastforce
  then obtain ot' gc' data_prev' data_in' table_in' wf_table_in' tuple_in' wf_table_since' tuple_since' where split:
    "msaux' = (ot', gc', data_prev', data_in', table_in', wf_table_in', tuple_in', wf_table_since', tuple_since')"
    by (cases msaux') auto
  have valid_msaux: "valid_mmsaux args cur ?msaux auxlist" using assms(1) by(auto split:option.splits) 
  have tbl: "Mapping.keys tuple_in = table_in" using valid_before by auto
  show ?thesis
  proof(cases "args_agg args")
    case None
    show ?thesis using None valid_add_new_ts_mmsaux'[OF valid_msaux assms(2)] takedrop_def
      by(auto simp del:valid_mmsaux.simps split:prod.splits) 
  next
    case (Some aggargs)
    let ?lambda = "(upd_set_keys (\<lambda>X t. {as \<in> X. valid_tuple tuple_since (t, as)}))"
    define empty where empty_def: "empty = ({} :: event_data table)"
    obtain add where *: "(tuple_in', add) = fold ?lambda move (tuple_in, empty)" "table_in' = table_in \<union> add"
      using split updated_def Some takedrop_def by(auto simp: empty_def split:prod.splits)
    then have agg': "aggaux' = insert_maggaux' aggargs (add - table_in) aggaux"
      using split updated_def Some takedrop_def tbl by(auto simp: empty_def split:prod.splits)
    have "msaux' = add_new_ts_mmsaux' args nt (ot, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since)"
      using valid_before Some split updated_def takedrop_def
      by(auto simp del: valid_mmsaux.simps dropWhile_queue.simps takedropWhile_queue.simps split:prod.splits)
    then have valid_msaux': "valid_mmsaux args nt msaux' auxlist"
      using valid_add_new_ts_mmsaux'[OF valid_msaux assms(2)] by simp
    have valid_maggaux: "valid_maggaux' aggargs aggaux (Mapping.keys tuple_in)" using valid_before Some by auto
    then have valid_maggaux': "valid_maggaux' aggargs aggaux' table_in'" 
    proof(cases aggaux)
      case None
      then show ?thesis unfolding agg' by auto
    next
      case (Some a)
      then have **: "valid_maggaux aggargs a (Mapping.keys tuple_in)" using valid_maggaux by auto
      then show ?thesis unfolding agg' using valid_insert_maggaux[OF **, of "add - table_in"] tbl  Some *(2)
        by(auto simp del:insert_maggaux.simps split:prod.splits if_splits option.splits)
    qed
    show ?thesis using valid_maggaux' valid_msaux' updated_def Some split by(auto simp del:shift_end_mmasaux.simps)
  qed
qed

lemma valid_add_new_ts_mmasaux': "valid_mmasaux args cur (mmsaux, aux) auxlist \<Longrightarrow> nt \<ge> cur \<Longrightarrow>
  valid_mmasaux args nt (add_new_ts_mmasaux' args nt (mmsaux, aux)) auxlist"
  using valid_add_new_ts_mmasaux'_unfolded by (cases mmsaux) fast

lemma valid_add_new_ts_mmasaux:
  assumes "valid_mmasaux args cur (mmsaux, aux) auxlist" "nt \<ge> cur"
  shows "valid_mmasaux args nt (add_new_ts_mmasaux args nt (mmsaux, aux))
    (filter (\<lambda>(t, rel). memR (args_ivl args) (nt - t)) auxlist)"
proof -
  obtain mmsaux' aux' where shift: "shift_end_mmasaux args nt (mmsaux, aux) = (mmsaux', aux')"
    by (cases "shift_end_mmasaux args nt (mmsaux, aux)")
  have "valid_mmasaux args cur (mmsaux', aux') (filter (\<lambda>(t, rel). memR (args_ivl args) (nt - t)) auxlist)"
    using valid_shift_end_mmasaux[OF assms] unfolding shift .
  then show ?thesis
    unfolding add_new_ts_mmasaux_def shift by (rule valid_add_new_ts_mmasaux'[OF _ assms(2)])
qed

lemma valid_result_mmasaux_unfolded:
  assumes "valid_mmasaux args cur ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) auxlist"
  shows "result_mmasaux args ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) = eval_args_agg args (foldr (\<union>) [rel. (t, rel) \<leftarrow> auxlist, memL (args_ivl args) (cur - t)] {})"
proof -
  let ?msaux = "(nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since)"
  have valid_msaux: "valid_mmsaux args cur ?msaux auxlist" using assms by(auto split:option.splits) 
  have tuple_in_rel: "foldr (\<union>) [rel. (t, rel) \<leftarrow> auxlist, memL (args_ivl args) (cur - t)] {} = table_in"
    using valid_result_mmsaux[OF valid_msaux] by auto
  show ?thesis
  proof(cases "args_agg args")
    case None
    then show ?thesis using tuple_in_rel assms by(simp add: eval_args_agg_def split:option.splits) 
  next
    case (Some a)
    then show ?thesis using tuple_in_rel assms valid_result_maggaux 
      by(auto simp del: valid_mmsaux.simps simp add: eval_args_agg_def split:option.splits)
  qed
qed

lemma valid_result_mmasaux: "valid_mmasaux args cur (mmsaux, aux) auxlist \<Longrightarrow>
  result_mmasaux args (mmsaux, aux) = eval_args_agg args (foldr (\<union>) (concat (map (\<lambda>(t, rel). if memL (args_ivl args) (cur - t) then [rel] else []) auxlist)) {})"
  using valid_result_mmasaux_unfolded by (cases mmsaux) fast

interpretation default_mmasaux: msaux valid_mmasaux init_mmasaux add_new_ts_mmasaux gc_join_mmasaux
  add_new_table_mmasaux result_mmasaux
  using valid_init_mmasaux valid_add_new_ts_mmasaux valid_gc_join_mmasaux valid_add_new_table_mmasaux
    valid_result_mmasaux
  by unfold_locales (auto simp del: valid_mmasaux.simps split:prod.splits)

end
