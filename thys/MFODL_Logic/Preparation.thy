(*<*)
theory Preparation
  imports
    Rewriting
    Typing
    Multiway
    Specification
begin
(*>*)

section \<open>Preparation of formulas\<close>

subsection \<open>Negated right operands\<close>

text \<open>With 0 in the interval, a since with a negated right operand becomes a negated trigger, which
is safe in a conjunction without freezing. Dually, an until becomes a negated release.\<close>

definition neg_dual :: "'t Formula.formula \<Rightarrow> 't Formula.formula" where
  "neg_dual \<phi> = (case \<phi> of Formula.Neg \<phi>' \<Rightarrow> \<phi>' | _ \<Rightarrow> Formula.Neg \<phi>)"

fun dual_since :: "'t Formula.formula \<Rightarrow> 't Formula.formula" where
  "dual_since (Formula.Since \<phi> I (Formula.Neg \<psi>)) = (if mem I 0
     then Formula.Neg (Formula.Trigger (neg_dual (dual_since \<phi>)) I (dual_since \<psi>))
     else Formula.Since (dual_since \<phi>) I (Formula.Neg (dual_since \<psi>)))"
| "dual_since (Formula.Until \<phi> I (Formula.Neg \<psi>)) = (if mem I 0
     then Formula.Neg (Formula.Release (neg_dual (dual_since \<phi>)) I (dual_since \<psi>))
     else Formula.Until (dual_since \<phi>) I (Formula.Neg (dual_since \<psi>)))"
| "dual_since (Formula.Let p \<phi> \<psi>) = Formula.Let p (dual_since \<phi>) (dual_since \<psi>)"
| "dual_since (Formula.Frz p \<phi> \<psi>) = Formula.Frz p (dual_since \<phi>) (dual_since \<psi>)"
| "dual_since (Formula.LetPast p \<phi> \<psi>) = Formula.LetPast p (dual_since \<phi>) (dual_since \<psi>)"
| "dual_since (Formula.LetRec p \<gamma> \<phi> \<psi>) = Formula.LetRec p (dual_since \<gamma>) (dual_since \<phi>) (dual_since \<psi>)"
| "dual_since (Formula.Neg \<phi>) = Formula.Neg (dual_since \<phi>)"
| "dual_since (Formula.Or \<phi> \<psi>) = Formula.Or (dual_since \<phi>) (dual_since \<psi>)"
| "dual_since (Formula.And \<phi> \<psi>) = Formula.And (dual_since \<phi>) (dual_since \<psi>)"
| "dual_since (Formula.Ands l) = Formula.Ands (map dual_since l)"
| "dual_since (Formula.Exists t \<phi>) = Formula.Exists t (dual_since \<phi>)"
| "dual_since (Formula.Agg y \<omega> tys f \<phi>) = Formula.Agg y \<omega> tys f (dual_since \<phi>)"
| "dual_since (Formula.Prev I \<phi>) = Formula.Prev I (dual_since \<phi>)"
| "dual_since (Formula.Next I \<phi>) = Formula.Next I (dual_since \<phi>)"
| "dual_since (Formula.Since \<phi> I \<psi>) = Formula.Since (dual_since \<phi>) I (dual_since \<psi>)"
| "dual_since (Formula.Until \<phi> I \<psi>) = Formula.Until (dual_since \<phi>) I (dual_since \<psi>)"
| "dual_since (Formula.MatchP I r) = Formula.MatchP I (regex.map_regex dual_since r)"
| "dual_since (Formula.MatchF I r) = Formula.MatchF I (regex.map_regex dual_since r)"
| "dual_since \<phi> = \<phi>"

lemma neg_dual_fvi[simp]: "Formula.fvi b (neg_dual \<phi>) = Formula.fvi b \<phi>"
  by (cases \<phi>) (auto simp: neg_dual_def)

lemma neg_dual_sat[simp]: "Formula.sat \<sigma> V v i (neg_dual \<phi>) \<longleftrightarrow> \<not> Formula.sat \<sigma> V v i \<phi>"
  by (cases \<phi>) (auto simp: neg_dual_def)

lemma dual_since_fvi: "Formula.fvi b (dual_since \<phi>) = Formula.fvi b \<phi>"
  by (induction \<phi> arbitrary: b rule: dual_since.induct) (auto simp: fv_regex_alt regex.set_map)

lemma dual_since_nfv: "Formula.nfv (dual_since \<phi>) = Formula.nfv \<phi>"
  unfolding Formula.nfv_def dual_since_fvi by auto

lemma dual_since_sat: "Formula.sat \<sigma> V v i (dual_since \<phi>) = Formula.sat \<sigma> V v i \<phi>"
proof (induction \<phi> arbitrary: V v i rule: dual_since.induct)
  case (3 p \<phi> \<psi>)
  then show ?case unfolding dual_since.simps Formula.sat.simps 3 dual_since_nfv by auto
next
  case (4 p \<phi> \<psi>)
  then show ?case unfolding dual_since.simps Formula.sat.simps 4 dual_since_nfv by auto
next
  case (5 p \<phi> \<psi>)
  then show ?case unfolding dual_since.simps Formula.sat.simps 5 dual_since_nfv by auto
next
  case (6 p \<gamma> \<phi> \<psi>)
  then show ?case unfolding dual_since.simps Formula.sat.simps 6 dual_since_nfv by auto
qed (auto simp: match_map_regex_cong dual_since_fvi split: nat.splits)

lemma wty_neg_dual: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> neg_dual \<phi>"
  by (cases \<phi>) (auto simp: neg_dual_def intro: wty_formula.Neg dest: wty_formula_NegD)

lemma dual_since_Since_not_Neg:
  "(\<And>\<psi>'. \<psi> \<noteq> Formula.Neg \<psi>') \<Longrightarrow>
   dual_since (Formula.Since \<phi> I \<psi>) = Formula.Since (dual_since \<phi>) I (dual_since \<psi>)"
  by (cases \<psi>) auto

lemma dual_since_Until_not_Neg:
  "(\<And>\<psi>'. \<psi> \<noteq> Formula.Neg \<psi>') \<Longrightarrow>
   dual_since (Formula.Until \<phi> I \<psi>) = Formula.Until (dual_since \<phi>) I (dual_since \<psi>)"
  by (cases \<psi>) auto

lemma wty_dual_since: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> dual_since \<phi>"
proof (induction S E \<phi> rule: wty_formula.induct)
  case (Let S E' \<phi> p E \<psi>)
  then show ?case
    by (auto simp del: fun_upd_apply simp: dual_since_nfv intro!: wty_formula.Let)
next
  case (Frz S E' \<phi> p E \<psi>)
  then show ?case
    by (auto simp del: fun_upd_apply simp: dual_since_nfv intro!: wty_formula.Frz)
next
  case (LetPast S p \<phi> E' E \<psi>)
  then show ?case
    by (auto simp del: fun_upd_apply simp: dual_since_nfv intro!: wty_formula.LetPast)
next
  case (LetRec S p \<gamma> E' \<phi> E \<psi>)
  then show ?case
    by (auto simp del: fun_upd_apply simp: dual_since_nfv intro!: wty_formula.LetRec)
next
  case (Since S E \<phi> \<psi> I)
  show ?case
  proof (cases "\<exists>\<psi>'. \<psi> = Formula.Neg \<psi>'")
    case True
    then obtain \<psi>' where \<psi>: "\<psi> = Formula.Neg \<psi>'"
      by blast
    with Since.IH(2) have "S, E \<turnstile> dual_since \<psi>'"
      by (auto dest: wty_formula_NegD)
    with Since.IH(1) show ?thesis
      unfolding \<psi> by (auto intro!: wty_formula.Neg wty_formula.Trigger wty_formula.Since wty_neg_dual)
  next
    case False
    with Since.IH show ?thesis
      by (auto simp: dual_since_Since_not_Neg intro!: wty_formula.Since)
  qed
next
  case (Until S E \<phi> \<psi> I)
  show ?case
  proof (cases "\<exists>\<psi>'. \<psi> = Formula.Neg \<psi>'")
    case True
    then obtain \<psi>' where \<psi>: "\<psi> = Formula.Neg \<psi>'"
      by blast
    with Until.IH(2) have "S, E \<turnstile> dual_since \<psi>'"
      by (auto dest: wty_formula_NegD)
    with Until.IH(1) show ?thesis
      unfolding \<psi> by (auto intro!: wty_formula.Neg wty_formula.Release wty_formula.Until wty_neg_dual)
  next
    case False
    with Until.IH show ?thesis
      by (auto simp: dual_since_Until_not_Neg intro!: wty_formula.Until)
  qed
next
  case (MatchP S E r I)
  then show ?case
    by (auto simp: regex.pred_map comp_def intro!: wty_formula.MatchP elim: regex.pred_mono_strong)
next
  case (MatchF S E r I)
  then show ?case
    by (auto simp: regex.pred_map comp_def intro!: wty_formula.MatchF elim: regex.pred_mono_strong)
qed (auto intro!: wty_formula.intros)

lemma safe_letpast_neg_dual[simp]: "safe_letpast p (neg_dual \<phi>) = safe_letpast p \<phi>"
  by (cases \<phi>) (auto simp: neg_dual_def)

lemma safe_letpast_dual_since[simp]: "safe_letpast (p, n) (dual_since \<phi>) = safe_letpast (p, n) \<phi>"
  by (induction \<phi> arbitrary: p n rule: dual_since.induct)
    (auto simp: dual_since_nfv image_image regex.set_map)

lemma future_bounded_neg_dual[simp]: "Safety.future_bounded (neg_dual \<phi>) = Safety.future_bounded \<phi>"
  by (cases \<phi>) (auto simp: neg_dual_def)

lemma future_bounded_dual_since: "Safety.future_bounded (dual_since \<phi>) \<Longrightarrow> Safety.future_bounded \<phi>"
  by (induction \<phi> rule: dual_since.induct)
    (auto simp: dual_since_nfv list.pred_map regex.pred_map elim: list.pred_mono_strong regex.pred_mono_strong
      split: if_splits)

subsection \<open>Preparation function\<close>

text \<open>If a type-checked formula is not monitorable and @{text rw} holds, its normalization, duals
and rewriting are tried in turn. The duals come first, as the rewriting would freeze needlessly.\<close>

definition "prepare_verimon rw sig \<phi> =
  (case type_check sig \<phi> of Inl err \<Rightarrow> Inl err
    | Inr \<phi> \<Rightarrow>
      (if mmonitorable_exec \<phi> then Inr \<phi> else
        (if rw then
          let n\<phi> = normalize \<phi> in
            if mmonitorable_exec n\<phi> then Inr n\<phi> else
              let d\<phi> = dual_since n\<phi> in
                if mmonitorable_exec d\<phi> then Inr d\<phi> else
                  let r\<phi> = rrewrite n\<phi> in
                    if mmonitorable_exec r\<phi> then Inr r\<phi> else Inl STR ''not monitorable''
         else Inl STR ''not monitorable'')))"

subsection \<open>Preservation of typing\<close>

inductive_cases wty_formula_PredE[elim!]: "S, E \<turnstile> Formula.Pred p tms"
inductive_cases wty_formula_EqE[elim!]: "S, E \<turnstile> Formula.Eq t1 t2"
inductive_cases wty_formula_LessE[elim!]: "S, E \<turnstile> Formula.Less t1 t2"
inductive_cases wty_formula_LessEqE[elim!]: "S, E \<turnstile> Formula.LessEq t1 t2"
inductive_cases wty_formula_LetE[elim!]: "S, E \<turnstile> Formula.Let p \<phi>1 \<phi>2"
inductive_cases wty_formula_FrzE[elim!]: "S, E \<turnstile> Formula.Frz p \<phi>1 \<phi>2"
inductive_cases wty_formula_LetPastE[elim!]: "S, E \<turnstile> Formula.LetPast p \<phi>1 \<phi>2"
inductive_cases wty_formula_LetRecE[elim!]: "S, E \<turnstile> Formula.LetRec p \<gamma> \<phi>1 \<phi>2"
inductive_cases wty_formula_NegE[elim!]: "S, E \<turnstile> Formula.Neg \<phi>"
inductive_cases wty_formula_OrE[elim!]: "S, E \<turnstile> Formula.Or \<phi>1 \<phi>2"
inductive_cases wty_formula_AndE[elim!]: "S, E \<turnstile> Formula.And \<phi>1 \<phi>2"
inductive_cases wty_formula_AndsE[elim!]: "S, E \<turnstile> Formula.Ands \<phi>"
inductive_cases wty_formula_ExistsE[elim!]: "S, E \<turnstile> Formula.Exists t \<phi>"
inductive_cases wty_formula_AggE[elim!]: "S, E \<turnstile> Formula.Agg y \<omega> tys f \<phi>"
inductive_cases wty_formula_PrevE[elim!]: "S, E \<turnstile> Formula.Prev I \<phi>"
inductive_cases wty_formula_NextE[elim!]: "S, E \<turnstile> Formula.Next I \<phi>"
inductive_cases wty_formula_SinceE[elim!]: "S, E \<turnstile> Formula.Since \<phi>1 I \<phi>2"
inductive_cases wty_formula_UntilE[elim!]: "S, E \<turnstile> Formula.Until \<phi>1 I \<phi>2"
inductive_cases wty_formula_TriggerE[elim!]: "S, E \<turnstile> Formula.Trigger \<phi>1 I \<phi>2"
inductive_cases wty_formula_RelaseE[elim!]: "S, E \<turnstile> Formula.Release \<phi>1 I \<phi>2"
inductive_cases wty_formula_MatchFE[elim!]: "S, E \<turnstile> Formula.MatchF I \<phi>"
inductive_cases wty_formula_MatchPE[elim!]: "S, E \<turnstile> Formula.MatchP I \<phi>"
inductive_cases wty_formula_TSE[elim!]: "S, E \<turnstile> Formula.TS t"
inductive_cases wty_formula_TPE[elim!]: "S, E \<turnstile> Formula.TP t"

subsubsection \<open>Normalization\<close>

lemma wty_trm_st: "E \<turnstile> tm :: ty \<Longrightarrow>  E \<turnstile> st tm :: ty"
  by (induction tm ty rule: wty_trm.induct)
    (auto 0 3 simp: st_def ty_of_eval_trm ty_of_plus ty_of_minus ty_of_mult ty_of_div ty_of_mod elim: wty_trm.cases intro!: wty_trm.intros intro: ty_of_uminus)

lemma wty_simplify_terms: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> simplify_terms \<phi>"
proof (induction S E \<phi> rule: wty_formula.induct)
  case (Pred S p tms tys E)
  then show ?case
    by (auto simp: list.rel_map wty_trm_st intro!: wty_formula.Pred elim!: list.rel_mono_strong)
next
  case (Let S E' \<phi> p E \<psi>)
  then show ?case
    by (auto simp del: fun_upd_apply simp: simplify_terms_nfv intro!: wty_formula.Let)
next
  case (Frz S E' \<phi> p E \<psi>)
  then show ?case
    by (auto simp del: fun_upd_apply simp: simplify_terms_nfv intro!: wty_formula.Frz)
next
  case (LetPast S p \<phi> E' E \<psi>)
  then show ?case
    by (auto simp del: fun_upd_apply simp: simplify_terms_nfv intro!: wty_formula.LetPast)
next
  case (LetRec S p \<gamma> E' \<phi> E \<psi>)
  then show ?case
    by (auto simp del: fun_upd_apply simp: simplify_terms_nfv intro!: wty_formula.LetRec)
next
  case (MatchP S E r I)
  then show ?case
    by (auto simp: regex.pred_map comp_def intro!: wty_formula.MatchP elim: regex.pred_mono_strong)
next
  case (MatchF S E r I)
  then show ?case
    by (auto simp: regex.pred_map comp_def intro!: wty_formula.MatchF elim: regex.pred_mono_strong)
qed  (auto intro!: wty_formula.intros wty_trm_st)

lemma wty_push_negation: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> push_negation \<phi>"
proof (induction \<phi> arbitrary: S E rule: push_negation.induct)
  case (4 p \<phi> \<psi>)
  then show ?case
    by (auto simp: push_negation_nfv intro!: wty_formula.Let)
next
  case (5 p \<phi> \<psi>)
  then show ?case
    by (auto simp: push_negation_nfv intro!: wty_formula.Frz)
next
  case (6 p \<phi> \<psi>)
  then show ?case
    by (auto simp: push_negation_nfv intro!: wty_formula.LetPast)
next
  case (19 p \<gamma> \<phi> \<psi>)
  then show ?case
    by (auto simp: push_negation_nfv intro!: wty_formula.LetRec)
next
  case ("7_2" v va vb)
  then show ?case
    by (fastforce intro!: wty_formula.Let wty_formula.Neg)
next
  case ("7_3" v va vb)
  then show ?case
    by (fastforce intro!: wty_formula.Frz wty_formula.Neg)
next
  case ("7_4" v va vb)
  then show ?case
    by (fastforce intro!: wty_formula.Neg wty_formula.LetPast)
next
  case ("7_21" v va vb vc)
  then show ?case
    by (fastforce intro!: wty_formula.Neg wty_formula.LetRec)
next
  case (17 I r)
  then show ?case 
    by (fastforce simp: regex.pred_map intro!: wty_formula.MatchP elim: regex.pred_mono_strong)
next
  case (18 I r)
  then show ?case
    by (fastforce simp: regex.pred_map intro!: wty_formula.MatchF elim: regex.pred_mono_strong)
qed (auto intro!: wty_formula.intros)

lemma wty_elim_double_negation: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> elim_double_negation \<phi>"
proof (induction \<phi> arbitrary: S E rule: elim_double_negation.induct)
  case (2 p \<phi> \<psi>)
  then show ?case
    by (auto simp: elim_double_negation_nfv intro!: wty_formula.Let)
next
  case (3 p \<phi> \<psi>)
  then show ?case
    by (auto simp: elim_double_negation_nfv intro!: wty_formula.Frz)
next
  case (4 p \<phi> \<psi>)
  then show ?case
    by (auto simp: elim_double_negation_nfv intro!: wty_formula.LetPast)
next
  case (17 p \<gamma> \<phi> \<psi>)
  then show ?case
    by (auto simp: elim_double_negation_nfv intro!: wty_formula.LetRec)
next
  case ("5_2" v va vb)
  then show ?case
    by (fastforce intro!: wty_formula.Let wty_formula.Neg)
next
  case ("5_3" v va vb)
  then show ?case
    by (fastforce intro!: wty_formula.Frz wty_formula.Neg)
next
  case ("5_4" v va vb)
  then show ?case
    by (fastforce intro!: wty_formula.LetPast wty_formula.Neg)
next
  case ("5_23" v va vb vc)
  then show ?case
    by (fastforce intro!: wty_formula.LetRec wty_formula.Neg)
next
  case (15 I r)
  then show ?case
    by (fastforce simp: regex.pred_map intro!: wty_formula.MatchP elim: regex.pred_mono_strong)
next
  case (16 I r)
  then show ?case
    by (fastforce simp: regex.pred_map intro!: wty_formula.MatchF elim: regex.pred_mono_strong)
qed (auto intro!: wty_formula.intros)

lemma wty_and_app: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> \<psi> \<Longrightarrow> S, E \<turnstile> and_app \<phi> \<psi>"
proof (induction \<psi> arbitrary: \<phi> rule: conjuncts.induct)
  case (1 \<psi>1 \<psi>2)
  then show ?case
    by (auto simp: and_app_And dest: wty_formula_AndD)
qed (simp_all add: and_app_def wty_formula.And)

lemma wty_assoc_and: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> assoc_and \<phi>"
proof (induction \<phi> arbitrary: S E rule: assoc_and.induct)
  case (1 \<phi> \<psi>)
  then show ?case
    by (auto intro!: wty_and_app dest: wty_formula_AndD)
next
  case (2 p \<phi> \<psi>)
  then show ?case
    by (auto simp: assoc_and_nfv intro!: wty_formula.Let)
next
  case (3 p \<phi> \<psi>)
  then show ?case
    by (auto simp: assoc_and_nfv intro!: wty_formula.Frz)
next
  case (4 p \<phi> \<psi>)
  then show ?case
    by (auto simp: assoc_and_nfv intro!: wty_formula.LetPast)
next
  case (16 p \<gamma> \<phi> \<psi>)
  then show ?case
    by (auto simp: assoc_and_nfv intro!: wty_formula.LetRec)
next
  case (14 I r)
  then show ?case
    by (fastforce simp: regex.pred_map intro!: wty_formula.MatchP elim: regex.pred_mono_strong)
next
  case (15 I r)
  then show ?case
    by (fastforce simp: regex.pred_map intro!: wty_formula.MatchF elim: regex.pred_mono_strong)
qed (auto intro!: wty_formula.intros)

lemma wty_normalize: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> normalize \<phi>"
  unfolding normalize_def using wty_push_negation wty_simplify_terms wty_elim_double_negation
    wty_assoc_and
  by auto


subsubsection \<open>Rewriting\<close>

lemma wty_trm_shiftTI:
  "E \<turnstile> t :: T \<Longrightarrow> (\<lambda>i. if i < n then E i else if i = n then k else E (i - 1)) \<turnstile> shiftTI n t :: T"
  by (induct t T rule: wty_trm.induct) (auto intro!: wty_trm.intros)

lemma wty_formula_shiftI_r: 
  "S, E \<turnstile> project \<phi> \<Longrightarrow>
     S, (\<lambda>i. if i < n then E i else if i = n then k else E (i - 1)) \<turnstile> project (shiftI_r n \<phi>)"
proof (induction \<phi> arbitrary: n E S rule: Rewriting.formula.induct)
  case (Exists T \<alpha>)
    have "(\<lambda>i. if i < Suc n then case i of 0 \<Rightarrow> T | Suc x \<Rightarrow> E x 
            else if i = Suc n then k else case i - 1 of 0 \<Rightarrow> T | Suc x \<Rightarrow> E x) =
           case_nat T (\<lambda>i. if i < n then E i else if i = n then k else E (i - 1))"
    by (auto simp: fun_eq_iff split: nat.splits)
  with Exists(2) Exists(1)[of S "case_nat T E" "Suc n"] show ?case
    by (auto intro!: wty_formula.Exists)
next
  case (Agg y \<omega> tys f \<alpha>)
  have "(\<lambda>i. if i < n + length tys then agg_env E tys i
 else if i = n + length tys then k else agg_env E tys (i - 1)) =
    agg_env (\<lambda>i. if i < n then E i else if i = n then k else E (i - 1)) tys"
    by (auto simp: fun_eq_iff simp: agg_env_def)
  with Agg(2) Agg(1)[of S "agg_env E tys" "n + length tys"] show ?case
    by (auto intro!: wty_formula.Agg dest!: wty_trm_shiftTI[of "agg_env E tys" f _ "n + length tys" k])
next
  case (Frz p \<alpha> \<beta>)
  then show ?case
    by (auto intro!: wty_formula.Frz)
next
  case (MatchF I r)
  then show ?case
    by (auto intro!: wty_formula.MatchF simp: regex.pred_map elim!: regex.pred_mono_strong)
next
  case (MatchP I r)
  then show ?case
    by (auto intro!: wty_formula.MatchP simp: regex.pred_map elim!: regex.pred_mono_strong)
qed (auto 0 4 simp: list.rel_map once_def eventually_def historically_def always_def
    elim!: list.rel_mono_strong intro: wty_formula.intros wty_trm_shiftTI)

lemma wty_formula_fun_upd_fresh: "S, E \<turnstile> \<phi> \<Longrightarrow> p \<notin> preds \<phi> \<Longrightarrow> S(p \<mapsto> x), E \<turnstile> \<phi>"
proof (induction S E \<phi> rule: wty_formula.induct)
  case (Pred S q tms tys E)
  then show ?case
    by (auto intro!: wty_formula.Pred)
next
  case (Let S E' \<phi> q E \<psi>)
  let ?q = "(q, Formula.nfv \<phi>)"
  let ?t = "tabulate E' 0 (Formula.nfv \<phi>)"
  from Let.prems have p: "p \<notin> preds \<phi>" "p \<noteq> ?q \<Longrightarrow> p \<notin> preds \<psi>"
    by auto
  have "S(p \<mapsto> x, ?q \<mapsto> ?t), E \<turnstile> \<psi>"
  proof (cases "p = ?q")
    case True
    then have "S(p \<mapsto> x, ?q \<mapsto> ?t) = S(?q \<mapsto> ?t)"
      by simp
    then show ?thesis
      using Let.hyps(2) by (simp only:)
  next
    case False
    then have "S(p \<mapsto> x, ?q \<mapsto> ?t) = S(?q \<mapsto> ?t, p \<mapsto> x)"
      by (rule fun_upd_twist)
    then show ?thesis
      using Let.IH(2)[OF p(2)[OF False]] by (simp only:)
  qed
  then show ?case
    by (rule wty_formula.Let[OF Let.IH(1)[OF p(1)]])
next
  case (Frz S E' \<phi> q E \<psi>)
  let ?q = "(q, Formula.nfv \<phi>)"
  let ?t = "tabulate E' 0 (Formula.nfv \<phi>)"
  from Frz.prems have p: "p \<notin> preds \<phi>" "p \<noteq> ?q \<Longrightarrow> p \<notin> preds \<psi>"
    by auto
  have "S(p \<mapsto> x, ?q \<mapsto> ?t), E \<turnstile> \<psi>"
  proof (cases "p = ?q")
    case True
    then have "S(p \<mapsto> x, ?q \<mapsto> ?t) = S(?q \<mapsto> ?t)"
      by simp
    then show ?thesis
      using Frz.hyps(2) by (simp only:)
  next
    case False
    then have "S(p \<mapsto> x, ?q \<mapsto> ?t) = S(?q \<mapsto> ?t, p \<mapsto> x)"
      by (rule fun_upd_twist)
    then show ?thesis
      using Frz.IH(2)[OF p(2)[OF False]] by (simp only:)
  qed
  then show ?case
    by (rule wty_formula.Frz[OF Frz.IH(1)[OF p(1)]])
next
  case (LetPast S q \<phi> E' E \<psi>)
  let ?q = "(q, Formula.nfv \<phi>)"
  let ?t = "tabulate E' 0 (Formula.nfv \<phi>)"
  have "S(p \<mapsto> x, ?q \<mapsto> ?t), E' \<turnstile> \<phi> \<and> S(p \<mapsto> x, ?q \<mapsto> ?t), E \<turnstile> \<psi>"
  proof (cases "p = ?q")
    case True
    then have "S(p \<mapsto> x, ?q \<mapsto> ?t) = S(?q \<mapsto> ?t)"
      by simp
    then show ?thesis
      using LetPast.hyps by (simp only: simp_thms)
  next
    case False
    with LetPast.prems have "p \<notin> preds \<phi>" "p \<notin> preds \<psi>"
      by auto
    moreover from False have "S(p \<mapsto> x, ?q \<mapsto> ?t) = S(?q \<mapsto> ?t, p \<mapsto> x)"
      by (rule fun_upd_twist)
    ultimately show ?thesis
      using LetPast.IH by (simp only: simp_thms)
  qed
  then show ?case
    by (blast intro: wty_formula.LetPast[where E'=E'])
next
  case (LetRec S q \<gamma> E' \<phi> E \<psi>)
  let ?q = "(q, Formula.nfv \<gamma>)"
  let ?t = "tabulate E' 0 (Formula.nfv \<gamma>)"
  have "S(p \<mapsto> x, ?q \<mapsto> ?t), E' \<turnstile> \<gamma> \<and> S(p \<mapsto> x, ?q \<mapsto> ?t), E' \<turnstile> \<phi> \<and> S(p \<mapsto> x, ?q \<mapsto> ?t), E \<turnstile> \<psi>"
  proof (cases "p = ?q")
    case True
    then have "S(p \<mapsto> x, ?q \<mapsto> ?t) = S(?q \<mapsto> ?t)"
      by simp
    then show ?thesis
      using LetRec.hyps by (simp only: simp_thms)
  next
    case False
    with LetRec.prems have "p \<notin> preds \<gamma>" "p \<notin> preds \<phi>" "p \<notin> preds \<psi>"
      by auto
    moreover from False have "S(p \<mapsto> x, ?q \<mapsto> ?t) = S(?q \<mapsto> ?t, p \<mapsto> x)"
      by (rule fun_upd_twist)
    ultimately show ?thesis
      using LetRec.IH by (simp only: simp_thms)
  qed
  then show ?case
    by (blast intro: wty_formula.LetRec[where E'=E'])
next
  case (MatchP S E r I)
  then show ?case
    by (auto simp: fv_regex_alt regex.pred_set intro!: wty_formula.MatchP)
next
  case (MatchF S E r I)
  then show ?case
    by (auto simp: fv_regex_alt regex.pred_set intro!: wty_formula.MatchF)
qed (auto intro!: wty_formula.intros)

lemma wty_frz_atom: "S (q, n) = Some (tabulate E 0 n) \<Longrightarrow> S, E \<turnstile> project (frz_atom q n)"
  by (auto simp: frz_atom_def tabulate_alt list.rel_map intro!: wty_formula.Pred wty_trm.Var list.rel_refl)

lemma wty_frz_and:
  assumes "S, E \<turnstile> project \<alpha>'" "(q, nfv \<alpha>') \<notin> preds (project \<alpha>')"
    and "S((q, nfv \<alpha>') \<mapsto> tabulate E 0 (nfv \<alpha>')), E \<turnstile> project \<psi>"
  shows "S, E \<turnstile> project (Frz q \<alpha>' (And \<alpha>' \<psi>))"
  unfolding project.simps
  by (rule wty_formula.Frz[where E'=E, OF assms(1)], rule wty_formula.And)
    (use assms in \<open>simp_all add: nfv_project wty_formula_fun_upd_fresh\<close>)

lemma wty_frz_atom_and:
  assumes "S, E \<turnstile> project \<beta>" "(q, n) \<notin> preds (project \<beta>)"
  shows "S((q, n) \<mapsto> tabulate E 0 n), E \<turnstile> project (And (frz_atom q n) \<beta>)"
  unfolding project.simps
  by (rule wty_formula.And[OF wty_frz_atom wty_formula_fun_upd_fresh[OF assms]]) simp

lemma wty_fresh_rewrite:
  "S, E \<turnstile> project (rewrite \<gamma> t) \<Longrightarrow> (q, n) \<notin> preds (project \<gamma>) \<Longrightarrow>
   S((q, n) \<mapsto> x), E \<turnstile> project (rewrite \<gamma> t)"
  by (simp add: wty_formula_fun_upd_fresh)

lemma wty_frz_conj_rw:
  assumes "S, E \<turnstile> project (rewrite \<alpha> Same)" "(q, nfv \<alpha>) \<notin> preds (project \<alpha>)"
    "S((q, nfv \<alpha>) \<mapsto> tabulate E 0 (nfv \<alpha>)), E \<turnstile> project X"
  shows "S, E \<turnstile> project (Frz q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) X))"
  using wty_frz_and[of S E "rewrite \<alpha> Same" q X] assms by simp

lemma wty_rewrite: "S, E \<turnstile> project \<phi> \<Longrightarrow> S, E \<turnstile> project (rewrite \<phi> t)"
proof (induction \<phi> t arbitrary: S E rule: rewrite.induct)
  case (1 \<alpha> \<beta> \<gamma> t)
  then show ?case
    by (auto intro!: wty_formula.intros)
next
  case (2 \<alpha> \<beta> I \<gamma> t)
  from "2.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
    and w\<gamma>: "S, E \<turnstile> project \<gamma>"
    by auto
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
    let ?S = "S((?q, nfv \<alpha>) \<mapsto> tabulate E 0 (nfv \<alpha>))"
    have w1: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)"
      by (rule "2.IH"(2)[OF True refl refl refl wty_frz_atom_and[OF w\<beta>]]) (simp add: frz_name_fresh)
    have w2: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)"
      by (rule "2.IH"(3)[OF True refl refl refl wty_frz_atom_and[OF w\<gamma>]]) (simp add: frz_name_fresh)
    from w1 w2 have body: "?S, E \<turnstile> project (Release (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I
      (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same))"
      by (auto intro!: wty_formula.intros)
    have eq: "rewrite (And \<alpha> (Release \<beta> I \<gamma>)) t = Frz ?q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) (Release (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I
      (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)))"
      using True by (simp add: Let_def)
    show ?thesis
      unfolding eq by (rule wty_frz_conj_rw[OF "2.IH"(1)[OF True w\<alpha>] _ body]) (simp add: frz_name_fresh)
  next
    case False
    with 2 w\<alpha> w\<beta> w\<gamma> show ?thesis
      by (auto intro!: wty_formula.intros)
  qed
next
  case (3 \<alpha> \<beta> I \<gamma> t)
  from "3.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
    and w\<gamma>: "S, E \<turnstile> project \<gamma>"
    by auto
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
    let ?S = "S((?q, nfv \<alpha>) \<mapsto> tabulate E 0 (nfv \<alpha>))"
    have w1: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)"
      by (rule "3.IH"(2)[OF True refl refl refl wty_frz_atom_and[OF w\<beta>]]) (simp add: frz_name_fresh)
    have w2: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)"
      by (rule "3.IH"(3)[OF True refl refl refl wty_frz_atom_and[OF w\<gamma>]]) (simp add: frz_name_fresh)
    from w1 w2 have body: "?S, E \<turnstile> project (Trigger (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I
      (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same))"
      by (auto intro!: wty_formula.intros)
    have eq: "rewrite (And \<alpha> (Trigger \<beta> I \<gamma>)) t = Frz ?q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) (Trigger (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I
      (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)))"
      using True by (simp add: Let_def)
    show ?thesis
      unfolding eq by (rule wty_frz_conj_rw[OF "3.IH"(1)[OF True w\<alpha>] _ body]) (simp add: frz_name_fresh)
  next
    case False
    with 3 w\<alpha> w\<beta> w\<gamma> show ?thesis
      by (auto intro!: wty_formula.intros)
  qed
next
  case (4 \<alpha> k \<beta> t)
  have "(\<lambda>i. if i = 0 then k else E (i - 1)) = case_nat k E"
    by (auto simp: fun_eq_iff split: nat.splits)
  with 4(2-4) show ?case
    using wty_formula_shiftI_r[of S E \<alpha> 0 k]
    by (auto intro!: wty_formula.Exists wty_formula.And 4(1))
next
  case (6 \<alpha> \<beta> I \<gamma> t)
  from "6.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
    and w\<gamma>: "S, E \<turnstile> project \<gamma>"
    by auto
  let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
  let ?S = "S((?q, nfv \<alpha>) \<mapsto> tabulate E 0 (nfv \<alpha>))"
  consider (a) "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>"
    | (b) "\<not> (prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)" "prop_cond \<alpha> \<gamma> \<and> frz_ok \<alpha>"
    | (c) "\<not> (prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)" "\<not> (prop_cond \<alpha> \<gamma> \<and> frz_ok \<alpha>)"
    by blast
  then show ?case
  proof cases
    case a
    have w1: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)"
      by (rule "6.IH"(2)[OF a refl refl refl wty_frz_atom_and[OF w\<beta>]]) (simp add: frz_name_fresh)
    have w2: "?S, E \<turnstile> project (rewrite \<gamma> Same)"
      by (rule wty_fresh_rewrite[OF "6.IH"(3)[OF a refl refl refl w\<gamma>]]) (simp add: frz_name_fresh)
    from w1 w2 have body: "?S, E \<turnstile> project (Since (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I (rewrite \<gamma> Same))"
      by (auto intro!: wty_formula.intros)
    have eq: "rewrite (And \<alpha> (Since \<beta> I \<gamma>)) t = Frz ?q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) (Since (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I (rewrite \<gamma> Same)))"
      using a by (simp add: Let_def)
    show ?thesis
      unfolding eq by (rule wty_frz_conj_rw[OF "6.IH"(1)[OF a w\<alpha>] _ body]) (simp add: frz_name_fresh)
  next
    case b
    have w1: "?S, E \<turnstile> project (rewrite \<beta> Same)"
      by (rule wty_fresh_rewrite[OF "6.IH"(5)[OF b refl refl refl w\<beta>]]) (simp add: frz_name_fresh)
    have w2: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)"
      by (rule "6.IH"(6)[OF b refl refl refl wty_frz_atom_and[OF w\<gamma>]]) (simp add: frz_name_fresh)
    from w1 w2 have body: "?S, E \<turnstile> project (Since (rewrite \<beta> Same) I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same))"
      by (auto intro!: wty_formula.intros)
    have eq: "rewrite (And \<alpha> (Since \<beta> I \<gamma>)) t = Frz ?q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) (Since (rewrite \<beta> Same) I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)))"
      using b by (simp add: Let_def)
    show ?thesis
      unfolding eq by (rule wty_frz_conj_rw[OF "6.IH"(4)[OF b w\<alpha>] _ body]) (simp add: frz_name_fresh)
  next
    case c
    with 6 w\<alpha> w\<beta> w\<gamma> show ?thesis
      by (auto intro!: wty_formula.intros)
  qed
next
  case (7 \<alpha> \<beta> I \<gamma> t)
  from "7.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
    and w\<gamma>: "S, E \<turnstile> project \<gamma>"
    by auto
  let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
  let ?S = "S((?q, nfv \<alpha>) \<mapsto> tabulate E 0 (nfv \<alpha>))"
  consider (a) "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>"
    | (b) "\<not> (prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)" "prop_cond \<alpha> \<gamma> \<and> frz_ok \<alpha>"
    | (c) "\<not> (prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)" "\<not> (prop_cond \<alpha> \<gamma> \<and> frz_ok \<alpha>)"
    by blast
  then show ?case
  proof cases
    case a
    have w1: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)"
      by (rule "7.IH"(2)[OF a refl refl refl wty_frz_atom_and[OF w\<beta>]]) (simp add: frz_name_fresh)
    have w2: "?S, E \<turnstile> project (rewrite \<gamma> Same)"
      by (rule wty_fresh_rewrite[OF "7.IH"(3)[OF a refl refl refl w\<gamma>]]) (simp add: frz_name_fresh)
    from w1 w2 have body: "?S, E \<turnstile> project (Until (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I (rewrite \<gamma> Same))"
      by (auto intro!: wty_formula.intros)
    have eq: "rewrite (And \<alpha> (Until \<beta> I \<gamma>)) t = Frz ?q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) (Until (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same) I (rewrite \<gamma> Same)))"
      using a by (simp add: Let_def)
    show ?thesis
      unfolding eq by (rule wty_frz_conj_rw[OF "7.IH"(1)[OF a w\<alpha>] _ body]) (simp add: frz_name_fresh)
  next
    case b
    have w1: "?S, E \<turnstile> project (rewrite \<beta> Same)"
      by (rule wty_fresh_rewrite[OF "7.IH"(5)[OF b refl refl refl w\<beta>]]) (simp add: frz_name_fresh)
    have w2: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)"
      by (rule "7.IH"(6)[OF b refl refl refl wty_frz_atom_and[OF w\<gamma>]]) (simp add: frz_name_fresh)
    from w1 w2 have body: "?S, E \<turnstile> project (Until (rewrite \<beta> Same) I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same))"
      by (auto intro!: wty_formula.intros)
    have eq: "rewrite (And \<alpha> (Until \<beta> I \<gamma>)) t = Frz ?q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) (Until (rewrite \<beta> Same) I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<gamma>) Same)))"
      using b by (simp add: Let_def)
    show ?thesis
      unfolding eq by (rule wty_frz_conj_rw[OF "7.IH"(4)[OF b w\<alpha>] _ body]) (simp add: frz_name_fresh)
  next
    case c
    with 7 w\<alpha> w\<beta> w\<gamma> show ?thesis
      by (auto intro!: wty_formula.intros)
  qed
next
  case (8 \<alpha> I \<beta> t)
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>]"
    let ?S = "S((?q, nfv \<alpha>) \<mapsto> tabulate E 0 (nfv \<alpha>))"
    from "8.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
      by (auto simp: once_def)
    have w1: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)"
      by (rule "8.IH"(2)[OF True refl refl refl wty_frz_atom_and[OF w\<beta>]]) (simp add: frz_name_fresh)
    have body: "?S, E \<turnstile> project (Once I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same))"
      using w1 by (auto simp: once_def intro!: wty_formula.intros)
    have eq: "rewrite (And \<alpha> (Once I \<beta>)) t = Frz ?q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) (Once I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)))"
      using True by (simp add: Let_def)
    show ?thesis
      unfolding eq by (rule wty_frz_conj_rw[OF "8.IH"(1)[OF True w\<alpha>] _ body]) (simp add: frz_name_fresh)
  next
    case False
    with 8 show ?thesis
      by (auto simp: once_def intro!: wty_formula.intros)
  qed
next
  case (9 \<alpha> I \<beta> t)
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>]"
    let ?S = "S((?q, nfv \<alpha>) \<mapsto> tabulate E 0 (nfv \<alpha>))"
    from "9.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
      by (auto simp: eventually_def)
    have w1: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)"
      by (rule "9.IH"(2)[OF True refl refl refl wty_frz_atom_and[OF w\<beta>]]) (simp add: frz_name_fresh)
    have body: "?S, E \<turnstile> project (Eventually I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same))"
      using w1 by (auto simp: eventually_def intro!: wty_formula.intros)
    have eq: "rewrite (And \<alpha> (Eventually I \<beta>)) t = Frz ?q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) (Eventually I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)))"
      using True by (simp add: Let_def)
    show ?thesis
      unfolding eq by (rule wty_frz_conj_rw[OF "9.IH"(1)[OF True w\<alpha>] _ body]) (simp add: frz_name_fresh)
  next
    case False
    with 9 show ?thesis
      by (auto simp: eventually_def intro!: wty_formula.intros)
  qed
next
  case (10 \<alpha> I \<beta> t)
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>]"
    let ?S = "S((?q, nfv \<alpha>) \<mapsto> tabulate E 0 (nfv \<alpha>))"
    from "10.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
      by (auto simp: historically_def once_def)
    have w1: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)"
      by (rule "10.IH"(2)[OF True refl refl refl wty_frz_atom_and[OF w\<beta>]]) (simp add: frz_name_fresh)
    have body: "?S, E \<turnstile> project (Historically I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same))"
      using w1 by (auto simp: historically_def once_def intro!: wty_formula.intros)
    have eq: "rewrite (And \<alpha> (Historically I \<beta>)) t = Frz ?q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) (Historically I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)))"
      using True by (simp add: Let_def)
    show ?thesis
      unfolding eq by (rule wty_frz_conj_rw[OF "10.IH"(1)[OF True w\<alpha>] _ body]) (simp add: frz_name_fresh)
  next
    case False
    with 10 show ?thesis
      by (auto simp: historically_def once_def intro!: wty_formula.intros)
  qed
next
  case (11 \<alpha> I \<beta> t)
  show ?case
  proof (cases "prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>")
    case True
    let ?q = "frz_name [\<alpha>, \<beta>]"
    let ?S = "S((?q, nfv \<alpha>) \<mapsto> tabulate E 0 (nfv \<alpha>))"
    from "11.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
      by (auto simp: always_def eventually_def)
    have w1: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)"
      by (rule "11.IH"(2)[OF True refl refl refl wty_frz_atom_and[OF w\<beta>]]) (simp add: frz_name_fresh)
    have body: "?S, E \<turnstile> project (Always I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same))"
      using w1 by (auto simp: always_def eventually_def intro!: wty_formula.intros)
    have eq: "rewrite (And \<alpha> (Always I \<beta>)) t = Frz ?q (rewrite \<alpha> Same) (And (rewrite \<alpha> Same) (Always I (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)))"
      using True by (simp add: Let_def)
    show ?thesis
      unfolding eq by (rule wty_frz_conj_rw[OF "11.IH"(1)[OF True w\<alpha>] _ body]) (simp add: frz_name_fresh)
  next
    case False
    with 11 show ?thesis
      by (auto simp: always_def eventually_def intro!: wty_formula.intros)
  qed
next
  case (14 \<alpha> \<gamma> I \<beta> t)
  from "14.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
    and w\<gamma>: "S, E \<turnstile> project \<gamma>"
    by auto
  have wl: "S, E \<turnstile> project (rewrite (And \<alpha> \<gamma>) Same)"
    using "14.IH"(1) w\<alpha> w\<gamma> by (auto intro!: wty_formula.intros)
  let ?q = "frz_name [\<alpha>, \<gamma>, \<beta>]"
  consider (a) "t = Same \<and> \<not> mem I 0 \<and> prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>"
    | (b) "\<not> (t = Same \<and> \<not> mem I 0 \<and> prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)"
      "t = Same \<and> \<not> mem I 0 \<and> prop_cond \<gamma> \<beta> \<and> frz_ok \<gamma>"
    | (c) "\<not> (t = Same \<and> \<not> mem I 0 \<and> prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha>)"
      "\<not> (t = Same \<and> \<not> mem I 0 \<and> prop_cond \<gamma> \<beta> \<and> frz_ok \<gamma>)"
    by blast
  then show ?case
  proof cases
    case a
    let ?S = "S((?q, nfv \<alpha>) \<mapsto> tabulate E 0 (nfv \<alpha>))"
    have w1: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<alpha>)) \<beta>) Same)"
      by (rule "14.IH"(3)[OF refl a refl refl wty_frz_atom_and[OF w\<beta>]]) (simp add: frz_name_fresh)
    have w2: "?S, E \<turnstile> project (rewrite (And \<alpha> \<gamma>) Same)"
      by (rule wty_fresh_rewrite[OF wl]) (simp add: frz_name_fresh)
    from a w1 w2 show ?thesis
      using "14.IH"(2)[OF refl a refl refl w\<alpha>]
      by (auto simp: Let_def nfv_project intro!: wty_formula.Frz[where E'=E] wty_formula.Since)
  next
    case b
    let ?S = "S((?q, nfv \<gamma>) \<mapsto> tabulate E 0 (nfv \<gamma>))"
    have w1: "?S, E \<turnstile> project (rewrite (And (frz_atom ?q (nfv \<gamma>)) \<beta>) Same)"
      by (rule "14.IH"(5)[OF refl b refl refl wty_frz_atom_and[OF w\<beta>]]) (simp add: frz_name_fresh)
    have w2: "?S, E \<turnstile> project (rewrite (And \<alpha> \<gamma>) Same)"
      by (rule wty_fresh_rewrite[OF wl]) (simp add: frz_name_fresh)
    from b w1 w2 show ?thesis
      using "14.IH"(4)[OF refl b refl refl w\<gamma>]
      by (auto simp: Let_def nfv_project intro!: wty_formula.Frz[where E'=E] wty_formula.Since)
  next
    case c
    with 14 wl w\<alpha> w\<beta> w\<gamma> show ?thesis
      by (cases t) (auto simp: Let_def once_def intro!: wty_formula.intros "14.IH"(6-8))
  qed
next
  case (5 \<alpha> \<beta> t)
  from "5.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
    by auto
  show ?case
  proof (cases "prop_cond \<alpha> \<beta>")
    case True
    then show ?thesis
      using "5.IH"(1)[OF True w\<alpha>] "5.IH"(2)[OF True, unfolded project.simps, OF wty_formula.And[OF w\<alpha> w\<beta>]]
      by (auto intro!: wty_formula.intros)
  next
    case False
    then show ?thesis
      using "5.IH"(3)[OF False w\<alpha>] "5.IH"(4)[OF False refl w\<beta>]
      by (auto intro!: wty_formula.intros)
  qed
next
  case (12 \<alpha> I \<beta> t)
  from "12.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
    by auto
  show ?case
  proof (cases "prop_cond \<alpha> \<beta>")
    case True
    then show ?thesis
      using "12.IH"(1)[OF True w\<alpha>] "12.IH"(3)[OF True w\<beta>]
      by (auto intro!: wty_formula.intros)
  next
    case False
    then show ?thesis
      using "12.IH"(4)[OF False w\<alpha>] "12.IH"(5)[OF False refl w\<beta>]
      by (auto intro!: wty_formula.intros)
  qed
next
  case (13 \<alpha> I \<beta> t)
  from "13.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
    by auto
  show ?case
  proof (cases "prop_cond \<alpha> \<beta>")
    case True
    then show ?thesis
      using "13.IH"(1)[OF True w\<alpha>] "13.IH"(3)[OF True w\<beta>]
      by (auto intro!: wty_formula.intros)
  next
    case False
    then show ?thesis
      using "13.IH"(4)[OF False w\<alpha>] "13.IH"(5)[OF False refl w\<beta>]
      by (auto intro!: wty_formula.intros)
  qed
next
  case (15 \<alpha> \<gamma> I \<beta> t)
  from "15.prems" have w\<alpha>: "S, E \<turnstile> project \<alpha>" and w\<beta>: "S, E \<turnstile> project \<beta>"
    and w\<gamma>: "S, E \<turnstile> project \<gamma>"
    by (cases t; auto)+
  have wl: "S, E \<turnstile> project (rewrite (And \<alpha> \<gamma>) Same)"
    using "15.IH"(1) w\<alpha> w\<gamma> by (auto intro!: wty_formula.intros)
  show ?case
    using wl w\<alpha> w\<beta> w\<gamma>
    by (cases t) (auto simp: Let_def once_def intro!: wty_formula.intros "15.IH"(2-4))
next
  case (18 l \<beta> \<gamma>1 \<gamma>2)
  from "18.prems" have "S, E \<turnstile> project l" "S, E \<turnstile> project \<beta>"
    "S, E \<turnstile> project \<gamma>1" "S, E \<turnstile> project \<gamma>2"
    by auto
  then show ?case
    by (auto intro!: "18.IH" wty_formula.intros)
next
  case (35 I r t)
  then show ?case
    by (force simp: regex.pred_map intro!: wty_formula.MatchF elim: regex.pred_mono_strong)
next
  case (36 I r t)
  then show ?case
    by (force simp: regex.pred_map intro!: wty_formula.MatchP elim: regex.pred_mono_strong)
next
  case (37 \<phi>s t)
  then show ?case
    by (auto intro!: wty_formula.Ands)
next
  case ("20_10" \<phi>s I r)
  from "20_10.prems" have wr: "S, E \<turnstile> project r" and w\<phi>s: "\<forall>\<phi>\<in>set \<phi>s. S, E \<turnstile> project \<phi>"
    by auto
  have "S, E \<turnstile> project (rewrite (Ands \<phi>s) Same)"
    by (rule "20_10.IH"(2)) (use w\<phi>s in \<open>auto intro!: wty_formula.Ands\<close>)
  then show ?case
    using "20_10.IH"(1)[OF wr] by (auto intro!: wty_formula.intros)
next
  case ("21_10" \<phi>s I r)
  from "21_10.prems" have wr: "S, E \<turnstile> project r" and w\<phi>s: "\<forall>\<phi>\<in>set \<phi>s. S, E \<turnstile> project \<phi>"
    by auto
  have "S, E \<turnstile> project (rewrite (Ands \<phi>s) Same)"
    by (rule "21_10.IH"(2)) (use w\<phi>s in \<open>auto intro!: wty_formula.Ands\<close>)
  then show ?case
    using "21_10.IH"(1)[OF wr] by (auto intro!: wty_formula.intros)
qed (auto simp: once_def eventually_def always_def historically_def intro!: wty_formula.intros)

lemma wty_project_embed: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> project (embed \<phi>)"
  by (simp add: project_embed)

lemma wty_rrewrite: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> rrewrite \<phi>"
  unfolding rrewrite_def using wty_rewrite wty_project_embed by auto


subsection \<open>Future boundedness of the original formula\<close>

lemma safe_letpast_simplify_terms[simp]: "safe_letpast (p, n) (simplify_terms \<phi>) = safe_letpast (p, n) \<phi>"
  by (induction \<phi> arbitrary: p n rule: simplify_terms.induct)
    (auto simp: simplify_terms_nfv image_image regex.set_map)

lemma future_bounded_simplify_terms: "Safety.future_bounded (simplify_terms \<phi>) \<Longrightarrow> Safety.future_bounded \<phi>"
  by (induction \<phi> rule: simplify_terms.induct)
    (auto simp: simplify_terms_nfv list.pred_map regex.pred_map elim: list.pred_mono_strong regex.pred_mono_strong)

lemma safe_letpast_push_negation[simp]: "safe_letpast (p, n) (push_negation \<phi>) = safe_letpast (p, n) \<phi>"
  by (induction \<phi> arbitrary: p n rule: push_negation.induct)
    (auto simp: push_negation_nfv image_image regex.set_map)

lemma future_bounded_push_negation: "Safety.future_bounded (push_negation \<phi>) \<Longrightarrow> Safety.future_bounded \<phi>"
  by (induction \<phi> rule: push_negation.induct)
    (auto simp: push_negation_nfv list.pred_map regex.pred_map elim: list.pred_mono_strong regex.pred_mono_strong)

lemma safe_letpast_elim_double_negation[simp]: "safe_letpast (p, n) (elim_double_negation \<phi>) = safe_letpast (p, n) \<phi>"
  by (induction \<phi> arbitrary: p n rule: elim_double_negation.induct)
    (auto simp: elim_double_negation_nfv image_image regex.set_map)

lemma future_bounded_elim_double_negation: "Safety.future_bounded (elim_double_negation \<phi>) \<Longrightarrow> Safety.future_bounded \<phi>"
  by (induction \<phi> rule: elim_double_negation.induct)
    (auto simp: elim_double_negation_nfv list.pred_map regex.pred_map elim: list.pred_mono_strong regex.pred_mono_strong)

lemma safe_letpast_and_app[simp]:
  "safe_letpast p (and_app \<phi> \<psi>) = safe_letpast p \<phi> \<squnion> safe_letpast p \<psi>"
  using and_app_cong[where P = "safe_letpast p" and f = "(\<squnion>)"] by (simp add: sup_assoc)

lemma safe_letpast_assoc_and[simp]: "safe_letpast (p, n) (assoc_and \<phi>) = safe_letpast (p, n) \<phi>"
  by (induction \<phi> arbitrary: p n rule: assoc_and.induct)
    (auto simp: assoc_and_nfv image_image regex.set_map)

lemma future_bounded_and_app[simp]:
  "Safety.future_bounded (and_app \<phi> \<psi>) = (Safety.future_bounded \<phi> \<and> Safety.future_bounded \<psi>)"
  using and_app_cong[where P = "Safety.future_bounded" and f = "(\<and>)"] by simp

lemma future_bounded_assoc_and: "Safety.future_bounded (assoc_and \<phi>) \<Longrightarrow> Safety.future_bounded \<phi>"
  by (induction \<phi> rule: assoc_and.induct)
    (auto simp: assoc_and_nfv list.pred_map regex.pred_map elim: list.pred_mono_strong regex.pred_mono_strong)

lemma future_bounded_normalize: "Safety.future_bounded (normalize \<phi>) \<Longrightarrow> Safety.future_bounded \<phi>"
  unfolding normalize_def using future_bounded_simplify_terms future_bounded_push_negation future_bounded_elim_double_negation
    future_bounded_assoc_and by auto


lemma future_bounded_shiftI_r[simp]: "Safety.future_bounded (project (shiftI_r i \<phi>)) = Safety.future_bounded (project \<phi>)"
  by (induction \<phi> arbitrary: i rule: Rewriting.formula.induct)
   (auto simp: historically_def always_def list.pred_map regex.pred_map
     elim: list.pred_mono_strong regex.pred_mono_strong)

lemma future_bounded_fix_r[simp]: "Safety.future_bounded (project (fix_r \<phi> t)) = Safety.future_bounded (project \<phi>)"
  by (induction \<phi> t rule: fix_r.induct) auto

lemma future_bounded_frz_atom[simp]: "Safety.future_bounded (project (frz_atom q n))"
  by (simp add: frz_atom_def)

lemma future_bounded_rewrite: "Safety.future_bounded (project (rewrite \<phi> t)) \<Longrightarrow> Safety.future_bounded (project \<phi>)"
proof (induction \<phi> t rule: rewrite.induct)
  case (14 \<alpha> \<gamma> I \<beta> t)
  then show ?case
    by (cases t) (auto simp: Let_def split: if_splits)
next
  case (15 \<alpha> \<gamma> I \<beta> t)
  then show ?case
    by (cases t) (auto simp: Let_def split: if_splits)
qed (auto simp: Let_def always_def historically_def list.pred_map regex.pred_map
      elim: list.pred_mono_strong regex.pred_mono_strong split: if_splits)

lemma future_bounded_project_embed: "Safety.future_bounded (project (embed \<phi>)) \<Longrightarrow> Safety.future_bounded \<phi>"
  by (auto simp: project_embed)

lemma future_bounded_rrewrite: "Safety.future_bounded (rrewrite \<phi>) \<Longrightarrow> Safety.future_bounded \<phi>"
  unfolding rrewrite_def using future_bounded_rewrite future_bounded_project_embed by auto


subsection \<open>Conversion to multiway conjunctions\<close>

lemma wty_get_and_list: "S, E \<turnstile> \<phi> \<Longrightarrow> \<psi> \<in> set (get_and_list \<phi>) \<Longrightarrow> S, E \<turnstile> \<psi>"
  by (induction \<phi> rule: get_and_list.induct) (auto split: if_splits)

lemma wty_Ands_get_and_list:
  "S, E \<turnstile> \<alpha> \<Longrightarrow> S, E \<turnstile> \<beta> \<Longrightarrow> S, E \<turnstile> Formula.Ands (get_and_list \<alpha> @ get_and_list \<beta>)"
  by (auto intro!: wty_formula.Ands dest: wty_get_and_list)

lemma wty_Ands_Cons_get_and_list:
  "S, E \<turnstile> \<alpha> \<Longrightarrow> S, E \<turnstile> \<beta> \<Longrightarrow> S, E \<turnstile> Formula.Ands (\<alpha> # get_and_list \<beta>)"
  by (auto intro!: wty_formula.Ands dest: wty_get_and_list)

lemma wty_release_safe_bounded: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> \<psi> \<Longrightarrow> S, E \<turnstile> release_safe_bounded \<phi> I \<psi>"
  by (auto simp: release_safe_bounded_def always_safe_bounded_def Formula.eventually_def once_def
      intro!: wty_formula.intros)

lemma wty_and_release_safe_bounded:
  "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> \<phi>' \<Longrightarrow> S, E \<turnstile> \<psi>' \<Longrightarrow> S, E \<turnstile> and_release_safe_bounded \<phi> \<phi>' I \<psi>'"
  by (auto simp: and_release_safe_bounded_def Formula.eventually_def
      intro!: wty_formula.intros wty_release_safe_bounded)

lemma wty_convert_multiway: "S, E \<turnstile> \<phi> \<Longrightarrow> S, E \<turnstile> convert_multiway \<phi>"
proof (induction \<phi> arbitrary: S E rule: measure_induct_rule[of size'])
  case (less \<phi>)
  note IH = less.IH
  show ?case
    using less.prems
  proof (cases \<phi>)
    case (And \<alpha> \<beta>)
    from less.prems have w\<alpha>: "S, E \<turnstile> \<alpha>" and w\<beta>: "S, E \<turnstile> \<beta>"
      by (auto simp: And)
    have c\<alpha>: "S, E \<turnstile> convert_multiway \<alpha>"
      by (rule IH[OF _ w\<alpha>]) (unfold And, rule size'_Or(1))
    have c\<beta>: "S, E \<turnstile> convert_multiway \<beta>"
      by (rule IH[OF _ w\<beta>]) (unfold And, rule size'_Or(2))
    have cr: "S, E \<turnstile> convert_multiway (and_release_safe_bounded \<alpha> \<phi>' I \<psi>')"
      if \<beta>: "\<beta> = Formula.Release \<phi>' I \<psi>'" for \<phi>' I \<psi>'
    proof (rule IH)
      show "size' (and_release_safe_bounded \<alpha> \<phi>' I \<psi>') < size' \<phi>"
        using size'_and_release[of \<alpha> \<phi>' I \<psi>'] by (simp add: And \<beta>)
      show "S, E \<turnstile> and_release_safe_bounded \<alpha> \<phi>' I \<psi>'"
        using w\<alpha> w\<beta> by (auto simp: \<beta> intro!: wty_and_release_safe_bounded)
    qed
    show ?thesis
    proof (cases "\<exists>\<phi>' I \<psi>'. \<beta> = Formula.Release \<phi>' I \<psi>'")
      case True
      then obtain \<phi>' I \<psi>' where \<beta>: "\<beta> = Formula.Release \<phi>' I \<psi>'"
        by blast
      show ?thesis
        using c\<alpha> c\<beta> cr[OF \<beta>] w\<beta> unfolding And \<beta>
        by (auto simp del: convert_multiway.simps(19) safe_formula.simps(19)
            intro!: wty_formula.And wty_formula.Release wty_Ands_get_and_list
            wty_Ands_Cons_get_and_list)
    next
      case False
      then have nr: "(case \<beta> of Formula.Release \<phi>' I \<psi>' \<Rightarrow> True | _ \<Rightarrow> False) = False"
        by (cases \<beta>) auto
      show ?thesis
        using c\<alpha> c\<beta> w\<beta> unfolding And
        by (auto simp: nr intro!: wty_formula.And wty_Ands_get_and_list wty_Ands_Cons_get_and_list)
    qed
  next
    case (Release \<alpha> I \<beta>)
    from less.prems have w\<alpha>: "S, E \<turnstile> \<alpha>" and w\<beta>: "S, E \<turnstile> \<beta>"
      by (auto simp: Release)
    have "S, E \<turnstile> convert_multiway (Formula.And \<beta> \<alpha>)"
      by (rule IH[OF _ wty_formula.And[OF w\<beta> w\<alpha>]]) (cases \<alpha>; simp add: Release)
    moreover have "S, E \<turnstile> convert_multiway \<beta>"
      by (rule IH[OF _ w\<beta>]) (simp add: Release)
    moreover have "S, E \<turnstile> convert_multiway (release_safe_bounded \<alpha> I \<beta>)"
      by (rule IH[OF _ wty_release_safe_bounded[OF w\<alpha> w\<beta>]])
        (use size'_Release[of \<alpha> I \<beta>] in \<open>simp add: Release\<close>)
    ultimately show ?thesis
      by (auto simp: Release simp del: convert_multiway.simps(10) intro: wty_formula.Release)
  next
    case (Ands \<phi>s)
    have "S, E \<turnstile> convert_multiway \<chi>" if "\<chi> \<in> set \<phi>s" for \<chi>
    proof (rule IH)
      show "size' \<chi> < size' \<phi>"
        using sum_list_mem_leq[OF that, of size'] by (simp add: Ands)
      show "S, E \<turnstile> \<chi>"
        using less.prems that by (auto simp: Ands)
    qed
    then show ?thesis
      by (auto simp: Ands intro!: wty_formula.Ands)
  next
    case (MatchP I r)
    have sz: "size' \<chi> < size' \<phi>" if "\<chi> \<in> regex.atms r" for \<chi>
      using regex_atms_size'[OF that] by (simp add: MatchP)
    have "Regex.pred_regex (\<lambda>\<chi>. S, E \<turnstile> convert_multiway \<chi>) r"
      using less.prems by (auto simp: MatchP elim!: regex.pred_mono_strong intro: IH[OF sz])
    then show ?thesis
      by (auto simp: MatchP regex.pred_map comp_def intro!: wty_formula.MatchP)
  next
    case (MatchF I r)
    have sz: "size' \<chi> < size' \<phi>" if "\<chi> \<in> regex.atms r" for \<chi>
      using regex_atms_size'[OF that] by (simp add: MatchF)
    have "Regex.pred_regex (\<lambda>\<chi>. S, E \<turnstile> convert_multiway \<chi>) r"
      using less.prems by (auto simp: MatchF elim!: regex.pred_mono_strong intro: IH[OF sz])
    then show ?thesis
      by (auto simp: MatchF regex.pred_map comp_def intro!: wty_formula.MatchF)
  next
    case (Let p \<alpha> \<beta>)
    from less.prems obtain E' where w\<alpha>: "S, E' \<turnstile> \<alpha>"
      and w\<beta>: "S((p, Formula.nfv \<alpha>) \<mapsto> tabulate E' 0 (Formula.nfv \<alpha>)), E \<turnstile> \<beta>"
      by (auto simp: Let)
    have c\<alpha>: "S, E' \<turnstile> convert_multiway \<alpha>"
      by (rule IH[OF _ w\<alpha>]) (simp add: Let)
    have c\<beta>: "S((p, Formula.nfv \<alpha>) \<mapsto> tabulate E' 0 (Formula.nfv \<alpha>)), E \<turnstile> convert_multiway \<beta>"
      by (rule IH[OF _ w\<beta>]) (simp add: Let)
    show ?thesis
      unfolding Let convert_multiway.simps
      by (rule wty_formula.Let[where E'=E', OF c\<alpha>]) (simp add: nfv_convert_multiway c\<beta>)
  next
    case (Frz p \<alpha> \<beta>)
    from less.prems obtain E' where w\<alpha>: "S, E' \<turnstile> \<alpha>"
      and w\<beta>: "S((p, Formula.nfv \<alpha>) \<mapsto> tabulate E' 0 (Formula.nfv \<alpha>)), E \<turnstile> \<beta>"
      by (auto simp: Frz)
    have c\<alpha>: "S, E' \<turnstile> convert_multiway \<alpha>"
      by (rule IH[OF _ w\<alpha>]) (simp add: Frz)
    have c\<beta>: "S((p, Formula.nfv \<alpha>) \<mapsto> tabulate E' 0 (Formula.nfv \<alpha>)), E \<turnstile> convert_multiway \<beta>"
      by (rule IH[OF _ w\<beta>]) (simp add: Frz)
    show ?thesis
      unfolding Frz convert_multiway.simps
      by (rule wty_formula.Frz[where E'=E', OF c\<alpha>]) (simp add: nfv_convert_multiway c\<beta>)
  next
    case (LetPast p \<alpha> \<beta>)
    from less.prems obtain E' where
      w\<alpha>: "S((p, Formula.nfv \<alpha>) \<mapsto> tabulate E' 0 (Formula.nfv \<alpha>)), E' \<turnstile> \<alpha>"
      and w\<beta>: "S((p, Formula.nfv \<alpha>) \<mapsto> tabulate E' 0 (Formula.nfv \<alpha>)), E \<turnstile> \<beta>"
      by (auto simp: LetPast)
    have c\<alpha>: "S((p, Formula.nfv \<alpha>) \<mapsto> tabulate E' 0 (Formula.nfv \<alpha>)), E' \<turnstile> convert_multiway \<alpha>"
      by (rule IH[OF _ w\<alpha>]) (simp add: LetPast)
    have c\<beta>: "S((p, Formula.nfv \<alpha>) \<mapsto> tabulate E' 0 (Formula.nfv \<alpha>)), E \<turnstile> convert_multiway \<beta>"
      by (rule IH[OF _ w\<beta>]) (simp add: LetPast)
    show ?thesis
      unfolding LetPast convert_multiway.simps
      by (rule wty_formula.LetPast[where E'=E']) (simp_all add: nfv_convert_multiway c\<alpha> c\<beta>)
  next
    case (LetRec p \<gamma> \<alpha> \<beta>)
    from less.prems obtain E' where
      w\<gamma>: "S((p, Formula.nfv \<gamma>) \<mapsto> tabulate E' 0 (Formula.nfv \<gamma>)), E' \<turnstile> \<gamma>"
      and w\<alpha>: "S((p, Formula.nfv \<gamma>) \<mapsto> tabulate E' 0 (Formula.nfv \<gamma>)), E' \<turnstile> \<alpha>"
      and w\<beta>: "S((p, Formula.nfv \<gamma>) \<mapsto> tabulate E' 0 (Formula.nfv \<gamma>)), E \<turnstile> \<beta>"
      by (auto simp: LetRec)
    have c\<gamma>: "S((p, Formula.nfv \<gamma>) \<mapsto> tabulate E' 0 (Formula.nfv \<gamma>)), E' \<turnstile> convert_multiway \<gamma>"
      by (rule IH[OF _ w\<gamma>]) (simp add: LetRec)
    have c\<alpha>: "S((p, Formula.nfv \<gamma>) \<mapsto> tabulate E' 0 (Formula.nfv \<gamma>)), E' \<turnstile> convert_multiway \<alpha>"
      by (rule IH[OF _ w\<alpha>]) (simp add: LetRec)
    have c\<beta>: "S((p, Formula.nfv \<gamma>) \<mapsto> tabulate E' 0 (Formula.nfv \<gamma>)), E \<turnstile> convert_multiway \<beta>"
      by (rule IH[OF _ w\<beta>]) (simp add: LetRec)
    show ?thesis
      unfolding LetRec convert_multiway.simps
      by (rule wty_formula.LetRec[where E'=E']) (simp_all add: nfv_convert_multiway c\<gamma> c\<alpha> c\<beta>)
  qed (auto simp: nfv_convert_multiway intro!: wty_formula.intros intro: IH)
qed

lemma mmonitorable_convert_multiway: "mmonitorable \<phi> \<Longrightarrow> mmonitorable (convert_multiway \<phi>)"
  by (simp add: mmonitorable_def safe_convert_multiway future_bounded_convert_multiway)

lemma verimon_spec_convert_multiway:
  assumes "verimon_spec \<phi> S E"
  shows "verimon_spec (convert_multiway \<phi>) S E"
proof -
  interpret verimon_spec \<phi> S E by (fact assms)
  show ?thesis
    by unfold_locales (auto intro: wty_convert_multiway[OF well_typed] mmonitorable_convert_multiway[OF monitorable])
qed


subsection \<open>Correctness of the preparation\<close>

text \<open>The prepared formula @{text \<psi>} is monitorable and well-typed, with the free variables and
semantics of the input formula, independently of any monitor's data structures.\<close>

locale verimon_prepare =
  fixes rw sig \<phi>
  assumes wf: "wf_formula \<phi>" 
  and prepare_Inr: "\<not> sum.isl (prepare_verimon rw sig \<phi>)"
begin

definition "\<psi> = (THE \<psi>. prepare_verimon rw sig \<phi> = Inr \<psi>)"
definition "check_subst = (THE f. check sig TAny \<phi> = Inr f)"

lemma check_Inr: "\<exists>f. check sig TAny \<phi> = Inr f"
  using prepare_Inr unfolding prepare_verimon_def type_check_def
  by (simp add: bind_def split: sum.splits if_splits)

lemma check_check_subst: "check sig TAny \<phi> = Inr check_subst"
  unfolding check_subst_def using check_Inr
  by auto

lemma prepare_\<psi>: "prepare_verimon rw sig \<phi> = Inr \<psi>"
  unfolding \<psi>_def using prepare_Inr
  by (cases "prepare_verimon rw sig \<phi>") auto

lemma safe_\<psi>: "safe_formula \<psi>"
  using prepare_\<psi> unfolding prepare_verimon_def
  by (auto split: sum.splits if_splits simp: Let_def mmonitorable_def
    simp flip: monitorable_formula_code)

lemma wf_f_check_subst[simp]: "wf_f (TCst \<circ> (convert_tysym o check_subst))"
  using wf_f_comp[OF wf_f_TCst_convert_tysym check_sound_proven[OF check_check_subst wf, unfolded wty_result_fX_def, THEN conjunct1]]
  by (auto simp: comp_assoc)

lemma verimon_spec_\<psi>:
  "verimon_spec \<psi> (map_sig (convert_tysym o check_subst) sig) (convert_tysym o check_subst o TAny)"
proof -
  let ?f = "convert_tysym o check_subst"
  let ?\<phi> = "Formula.formula.map_formula ?f \<phi>"
  have type_check: "type_check sig \<phi> = Inr ?\<phi>"
    using prepare_Inr check_check_subst
    by (auto simp: prepare_verimon_def type_check_def bind_def split: if_splits)
  have wty: "map_sig ?f sig, ?f o TAny \<turnstile> ?\<phi>"
    using check_sound_proven[OF check_check_subst wf] wf_f_check_subst wf_f_TCst_convert_tysym
    unfolding wty_result_fX_def by blast
  have \<psi>_cases: "\<psi> = ?\<phi> \<or> \<psi> = normalize ?\<phi> \<or> \<psi> = dual_since (normalize ?\<phi>) \<or> \<psi> = rrewrite (normalize ?\<phi>)"
    using prepare_\<psi> by (auto simp: prepare_verimon_def type_check Let_def split: if_splits)
  have "mmonitorable \<psi>"
    using prepare_\<psi> by (auto simp: prepare_verimon_def type_check Let_def monitorable_formula_code
      split: if_splits)
  moreover have "map_sig ?f sig, ?f o TAny \<turnstile> \<psi>"
    using \<psi>_cases by (elim disjE) (simp_all add: wty wty_normalize wty_dual_since wty_rrewrite)
  ultimately show ?thesis
    by (intro verimon_spec.intro wty_mfodl.intro verimon_spec_axioms.intro)
qed

lemma future_bounded_\<phi>:
  "future_bounded_mfodl (Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>)
    (map_sig (convert_tysym o check_subst) sig) (convert_tysym o check_subst o TAny)"
proof -
  let ?f = "convert_tysym o check_subst"
  let ?\<phi> = "Formula.formula.map_formula ?f \<phi>"
  have type_check: "type_check sig \<phi> = Inr ?\<phi>"
    using prepare_Inr check_check_subst
    by (auto simp: prepare_verimon_def type_check_def bind_def split: if_splits)
  have "map_sig ?f sig, ?f o TAny \<turnstile> ?\<phi>"
    using check_sound_proven[OF check_check_subst wf] wf_f_check_subst wf_f_TCst_convert_tysym
    unfolding wty_result_fX_def by blast
  moreover have "Safety.future_bounded ?\<phi>"
  proof -
    have \<psi>_cases: "\<psi> = ?\<phi> \<or> \<psi> = normalize ?\<phi> \<or> \<psi> = dual_since (normalize ?\<phi>) \<or> \<psi> = rrewrite (normalize ?\<phi>)"
      using prepare_\<psi> by (auto simp: prepare_verimon_def type_check Let_def split: if_splits)
    have "mmonitorable \<psi>"
      using verimon_spec_\<psi> by (rule verimon_spec.monitorable)
    then have "Safety.future_bounded \<psi>"
      by (simp add: mmonitorable_def)
    with \<psi>_cases show ?thesis
      using future_bounded_normalize[OF future_bounded_rrewrite] future_bounded_normalize[OF future_bounded_dual_since]
        future_bounded_normalize
      by auto
  qed
  ultimately show ?thesis
    by (intro future_bounded_mfodl.intro wty_mfodl.intro future_bounded_mfodl_axioms.intro)
qed

interpretation verimon_\<psi>: verimon_spec \<psi> "map_sig (convert_tysym o check_subst) sig" "convert_tysym o check_subst o TAny"
  using verimon_spec_\<psi> by (auto simp: verimon_spec_def verimon_spec_axioms_def wty_mfodl_def)

interpretation monitor_\<phi>: future_bounded_mfodl "Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>"
  "map_sig (convert_tysym o check_subst) sig" "convert_tysym o check_subst o TAny"
  using future_bounded_\<phi> by (auto simp: future_bounded_mfodl_def future_bounded_mfodl_axioms_def wty_mfodl_def)

lemma fvi_\<psi>: "Formula.fvi b \<psi> = Formula.fvi b \<phi>"
  using prepare_\<psi>[symmetric] unfolding prepare_verimon_def
  by (auto split: sum.splits if_splits simp: Let_def normalize_fvi dual_since_fvi rrewrite_fvi type_check_def check_check_subst)

lemma nfv_\<psi>: "Formula.nfv \<psi> = Formula.nfv \<phi>"
  using prepare_\<psi>[symmetric] unfolding prepare_verimon_def
  by (auto split: sum.splits if_splits simp: Let_def normalize_nfv dual_since_nfv rrewrite_nfv type_check_def check_check_subst)

lemma sat_\<psi>:
  "Formula.sat \<sigma> V v i \<psi> = Formula.sat \<sigma> V v i (Formula.formula.map_formula (convert_tysym \<circ> check_subst) \<phi>)"
  using prepare_\<psi>[symmetric] safe_\<psi> unfolding prepare_verimon_def
  by (auto split: sum.splits if_splits simp: Let_def final_sat dual_since_sat normalize_sat type_check_def check_check_subst)

end

(*<*)
end
(*>*)
