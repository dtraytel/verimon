theory Optimized_Agg_Temporal
  imports 
    Optimized_Agg
    Optimized_Since
    Optimized_Until
begin

section \<open>Aggregation in Since\<close>

text \<open>The aggregation structure that observes the tuples entering and leaving a window; the
  executable layer's Since uses it.\<close>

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

text \<open>The kernel's Since evaluates an aggregation anew from the window's result, as its Until does;
  the kernel runs only inside recursive definitions.\<close>

type_synonym mmasaux = "event_data mmsaux"

abbreviation init_mmasaux :: "args \<Rightarrow> mmasaux" where
  "init_mmasaux \<equiv> init_mmsaux"

abbreviation valid_mmasaux :: "args \<Rightarrow> ts \<Rightarrow> mmasaux \<Rightarrow> event_data Monitor.msaux \<Rightarrow> bool" where
  "valid_mmasaux \<equiv> valid_mmsaux"

abbreviation add_new_ts_mmasaux :: "args \<Rightarrow> ts \<Rightarrow> mmasaux \<Rightarrow> mmasaux" where
  "add_new_ts_mmasaux \<equiv> add_new_ts_mmsaux"

abbreviation gc_join_mmasaux :: "args \<Rightarrow> event_data table \<Rightarrow> mmasaux \<Rightarrow> mmasaux" where
  "gc_join_mmasaux \<equiv> gc_join_mmsaux"

abbreviation add_new_table_mmasaux :: "args \<Rightarrow> event_data table \<Rightarrow> mmasaux \<Rightarrow> mmasaux" where
  "add_new_table_mmasaux \<equiv> add_new_table_mmsaux"

abbreviation result_mmasaux :: "args \<Rightarrow> mmasaux \<Rightarrow> event_data table" where
  "result_mmasaux \<equiv> result_mmsaux'"

end
