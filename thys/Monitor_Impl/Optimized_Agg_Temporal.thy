theory Optimized_Agg_Temporal
  imports 
    Optimized_Agg
    Optimized_Since
    Optimized_Until
begin

section \<open>Aggregation in Since\<close>

subsection \<open>Since with aggregation\<close>

type_synonym mmasaux = "event_data mmsaux \<times> aggaux option"

fun init_maggaux' where
  "init_maggaux' args = (let (v', aux') = init_maggaux args in
                        if v' then Some aux' else None)"

fun insert_maggaux' :: "aggargs \<Rightarrow> event_data table \<Rightarrow> aggaux option \<Rightarrow> aggaux option" where
  "insert_maggaux' args X None = None" |
  "insert_maggaux' args X (Some aux) = (let (v', aux') = insert_maggaux args X aux in
                                       if v' \<and> finite X then Some aux' else None)"

fun delete_maggaux' :: "aggargs \<Rightarrow> event_data table \<Rightarrow> aggaux option \<Rightarrow> aggaux option" where
  "delete_maggaux' args X None = None" |
  "delete_maggaux' args X (Some aux) = (let (v', aux') = delete_maggaux args X aux in
                                       if v' then Some aux' else None)"


fun valid_maggaux' :: "aggargs \<Rightarrow> aggaux option \<Rightarrow> event_data table \<Rightarrow> bool" where
  "valid_maggaux' args None X = True" |
  "valid_maggaux' args (Some aux) X = valid_maggaux args aux X"

fun valid_mmasaux :: "args \<Rightarrow> ts \<Rightarrow> mmasaux \<Rightarrow> event_data Monitor.msaux \<Rightarrow> bool" where
  "valid_mmasaux args cur ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) ys =
   (valid_mmsaux args cur (nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since) ys \<and>
    (case args_agg args of
      Some aggargs \<Rightarrow> valid_maggaux' aggargs aggaux table_in |
      None \<Rightarrow> True))"

fun init_mmasaux :: "args \<Rightarrow> mmasaux" where
  "init_mmasaux args =  (case args_agg args of
      Some aggargs \<Rightarrow> (init_mmsaux args, init_maggaux' aggargs) |
      None \<Rightarrow> (init_mmsaux args, None))"

fun add_new_table_mmasaux :: "args \<Rightarrow> event_data table \<Rightarrow> mmasaux \<Rightarrow> mmasaux" where
  "add_new_table_mmasaux args X ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) = 
    (let msaux' = add_new_table_mmsaux args X (nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since) in
    (case args_agg args of 
      None \<Rightarrow> (msaux', aggaux) |
      Some aggargs \<Rightarrow> (msaux', if (memL (args_ivl args) 0) 
                                      then insert_maggaux' aggargs (X - Mapping.keys tuple_in) aggaux
                                      else aggaux)))" 

fun join_mmasaux :: "args \<Rightarrow> event_data table \<Rightarrow> mmasaux \<Rightarrow> mmasaux" where
  "join_mmasaux args X ((t, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) =
    (case args_agg args of 
      None \<Rightarrow> (join_mmsaux args X (t, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) |
      Some aggargs \<Rightarrow> (let pos = args_pos args in
        (if args_L args = [] then
          (let take_all = (pos \<longleftrightarrow> [] \<in> X);
          table_in' = (if take_all then table_in else {});
          wf_table_in' = (if take_all then wf_table_in else wf_table_of_set_args args {});
          tuple_in' = (if take_all then tuple_in else Mapping.empty);
          aggaux' = (if take_all then aggaux else init_maggaux' aggargs);
          wf_table_since' = (if take_all then wf_table_since else wf_table_of_set_args args {});
          tuple_since' = (if take_all then tuple_since else Mapping.empty) in
          ((t, gc, data_prev, data_in, table_in', wf_table_in', tuple_in', wf_table_since', tuple_since'), aggaux'))
       else if args_L args = args_R args then
          (let in_del = (if pos then table_in - X else table_in \<inter> X);
          tuple_in' = mapping_delete_set tuple_in in_del;
          table_in' = table_in - in_del;
          wf_table_in' = wf_table_upd args tuple_in' (\<lambda>_. wf_table_of_set_args args table_in');
          tuple_since' = Mapping.filter (\<lambda>as _. join_cond pos X as) tuple_since;
          wf_table_since' = wf_table_upd args tuple_since' (\<lambda>_. wf_table_of_set_args args (Mapping.keys tuple_since')) in
          ((t, gc, data_prev, data_in, table_in', wf_table_in', tuple_in', wf_table_since', tuple_since'), delete_maggaux' aggargs in_del aggaux))
       else (let wf_X = wf_table_of_idx (wf_idx_of_set (args_L args) (args_L args) X);
          wf_in_del = (if pos then wf_table_antijoin else wf_table_join) wf_table_in wf_X;
          in_del = wf_table_set wf_in_del;
          tuple_in' = mapping_delete_set tuple_in in_del;
          table_in' = table_in - in_del;
          wf_table_in' = wf_table_antijoin wf_table_in wf_in_del;
          wf_since_del = (if pos then wf_table_antijoin else wf_table_join) wf_table_since wf_X;
          since_del = wf_table_set wf_since_del;
          tuple_since' = mapping_delete_set tuple_since since_del;
          wf_table_since' = wf_table_antijoin wf_table_since wf_since_del in
          ((t, gc, data_prev, data_in, table_in', wf_table_in', tuple_in', wf_table_since', tuple_since'), delete_maggaux' aggargs in_del aggaux)))))"

fun gc_join_mmasaux :: "args \<Rightarrow> event_data table \<Rightarrow> mmasaux \<Rightarrow> mmasaux" where
  "gc_join_mmasaux args X ((t, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aux) =
    (if \<not> memR (args_ivl args) (t - gc) then join_mmasaux args X ((gc_mmsaux args (t, gc,
      data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aux))
    else join_mmasaux args X ((t, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aux))"

fun shift_end_mmasaux :: "args \<Rightarrow> ts \<Rightarrow> mmasaux \<Rightarrow> mmasaux" where
  "shift_end_mmasaux args nt ((t, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) =
    (case args_agg args of 
      None \<Rightarrow> (shift_end args nt (t, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) |
      Some aggargs \<Rightarrow>
        (let I = args_ivl args;
         data_prev' = dropWhile_queue (\<lambda>(t, X). \<not> memR I (nt - t)) data_prev;
         (data_in, discard) = takedropWhile_queue (\<lambda>(t, X). \<not> memR I (nt - t)) data_in;
         (tuple_in, del) = fold filter_set discard (tuple_in, {}) in
         ((t, gc, data_prev', data_in,
          table_in - del, wf_table_upd args tuple_in (\<lambda>_. wf_table_antijoin wf_table_in (wf_table_of_set_args args del)), tuple_in,
          wf_table_since, tuple_since), delete_maggaux' aggargs del aggaux)))"

fun add_new_ts_mmasaux' :: "args \<Rightarrow> ts \<Rightarrow> mmasaux \<Rightarrow> mmasaux" where
  "add_new_ts_mmasaux' args nt ((t, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) =
    (case args_agg args of 
      None \<Rightarrow> (add_new_ts_mmsaux' args nt (t, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) |
      Some aggargs \<Rightarrow>
        (let I = args_ivl args;
         (data_prev, move) = takedropWhile_queue (\<lambda>(t, X). memL I (nt - t)) data_prev;
          data_in = fold (\<lambda>(t, X) data_in. append_queue (t, X) data_in) move data_in;
         (tuple_in', add) = fold (upd_set_keys (\<lambda>X t. {as \<in> X. valid_tuple tuple_since (t, as)})) move (tuple_in, {}) in
         ((nt, gc, data_prev, data_in, table_in \<union> add, wf_table_upd args tuple_in' (\<lambda>_. wf_table_union wf_table_in (wf_table_of_set_args args add)), tuple_in', wf_table_since, tuple_since),
         insert_maggaux' aggargs (add - Mapping.keys tuple_in) aggaux)))"

definition add_new_ts_mmasaux :: "args \<Rightarrow> ts \<Rightarrow> mmasaux \<Rightarrow> mmasaux" where
  "add_new_ts_mmasaux args nt aux = add_new_ts_mmasaux' args nt (shift_end_mmasaux args nt aux)"

fun result_mmasaux :: "args \<Rightarrow> mmasaux \<Rightarrow> event_data table" where
  "result_mmasaux args ((nt, gc, data_prev, data_in, table_in, wf_table_in, tuple_in, wf_table_since, tuple_since), aggaux) =
    (case (args_agg args, aggaux) of 
      (Some aggargs, Some aux) \<Rightarrow> result_maggaux aggargs aux |
      (Some aggargs, None) \<Rightarrow> eval_aggargs aggargs table_in |
      (None, _) \<Rightarrow> table_in)"

end
