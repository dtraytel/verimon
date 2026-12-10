(*<*)
theory Optimized_Agg_Temporal_Valid
  imports "Monitor_Impl.Optimized_Agg_Temporal" Optimized_Since_Valid Optimized_Until_Valid "Monitor_Impl.Optimized_Agg_Valid"
begin
(*>*)

section \<open>Correctness of the kernel's Since\<close>

lemmas valid_init_mmasaux = valid_init_mmsaux

(*<*)
end
(*>*)
