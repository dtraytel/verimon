(*<*)
theory Optimized_Agg_Temporal_Valid
  imports "Monitor_Impl.Optimized_Agg_Temporal" Optimized_Since_Valid Optimized_Until_Valid "Monitor_Impl.Optimized_Agg_Valid"
begin
(*>*)

section \<open>Correctness of the kernel's Since\<close>

lemmas valid_init_mmasaux = valid_init_mmsaux

interpretation default_mmasaux: msaux valid_mmsaux init_mmsaux add_new_ts_mmsaux gc_join_mmsaux
  add_new_table_mmsaux result_mmsaux'
  using valid_init_mmsaux valid_add_new_ts_mmsaux valid_gc_join_mmsaux valid_add_new_table_mmsaux
    valid_result_mmsaux'
  by unfold_locales assumption+

(*<*)
end
(*>*)
