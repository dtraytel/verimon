(*<*)
theory Surface_Conversion
  imports "MFODL_Logic.Typing" "MFODL_Syntax.String_Escape" "MFODL_Syntax.Byte_String" "MFODL_Syntax.Surface_Postprocessing"
begin
(*>*)

section \<open>Conversion of parsed formulas\<close>

text \<open>MonPoly's syntax tree becomes the monitor's formula over de Bruijn indices, as MonPoly's front
  end converts it for @{text "-verified"}, except that without rewriting MonPoly turns
  @{text "\<phi> EQUIV \<psi>"} into @{text "(\<phi> IMPLIES \<psi>) AND (\<psi> IMPLIES \<psi>)"}.\<close>

subsection \<open>Strings\<close>

text \<open>The monitor's strings @{typ string8}, which the code implements by OCaml's strings of bytes.\<close>

definition str8_of_string :: "string \<Rightarrow> string8" where
  "str8_of_string = Abs_string8"

lemma Rep_str8_of_string[simp]: "Rep_string8 (str8_of_string s) = s"
  by (simp add: str8_of_string_def Abs_string8_inverse)

lemma str8_of_string_inject[simp]: "str8_of_string s = str8_of_string t \<longleftrightarrow> s = t"
  by (metis Rep_str8_of_string)

subsection \<open>Free variables in MonPoly's order\<close>

definition mp_union :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "mp_union xs ys = xs @ filter (\<lambda>y. y \<notin> set xs) ys"

lemma set_mp_union[simp]: "set (mp_union xs ys) = set xs \<union> set ys"
  by (auto simp: mp_union_def)

definition dedup :: "'a list \<Rightarrow> 'a list" where
  "dedup xs = rev (remdups (rev xs))"

lemma set_dedup[simp]: "set (dedup xs) = set xs"
  by (simp add: dedup_def)

lemma distinct_dedup[simp]: "distinct (dedup xs)"
  by (simp add: dedup_def)

definition mp_pvars :: "predicate \<Rightarrow> string list" where
  "mp_pvars p = dedup (concat (map tvars (snd p)))"

fun mp_fv :: "formula \<Rightarrow> string list"
and mp_fv_r :: "regex \<Rightarrow> string list" where
  "mp_fv (FEqual t u) = mp_union (tvars t) (tvars u)"
| "mp_fv (FLess t u) = mp_union (tvars t) (tvars u)"
| "mp_fv (FLessEq t u) = mp_union (tvars t) (tvars u)"
| "mp_fv (FSubstring t u) = mp_union (tvars t) (tvars u)"
| "mp_fv (FMatches t u ts) = fold (\<lambda>t s. case t of None \<Rightarrow> s | Some t \<Rightarrow> mp_union s (tvars t)) ts
     (mp_union (tvars t) (tvars u))"
| "mp_fv (FPred p) = mp_pvars p"
| "mp_fv (FLet _ _ g) = mp_fv g"
| "mp_fv (FLetPast _ _ g) = mp_fv g"
| "mp_fv (FLetRec _ _ g) = mp_fv g"
| "mp_fv (FFrz _ _ g) = mp_fv g"
| "mp_fv (FNeg f) = mp_fv f"
| "mp_fv (FAnd f g) = mp_union (mp_fv f) (mp_fv g)"
| "mp_fv (FOr f g) = mp_union (mp_fv f) (mp_fv g)"
| "mp_fv (FImplies f g) = mp_union (mp_fv f) (mp_fv g)"
| "mp_fv (FEquiv f g) = mp_union (mp_fv f) (mp_fv g)"
| "mp_fv (FExists vs f) = filter (\<lambda>v. v \<notin> set vs) (mp_fv f)"
| "mp_fv (FForAll vs f) = filter (\<lambda>v. v \<notin> set vs) (mp_fv f)"
| "mp_fv (FAggreg y _ _ g _) = y # g"
| "mp_fv (FPrev _ f) = mp_fv f"
| "mp_fv (FNext _ f) = mp_fv f"
| "mp_fv (FEventually _ f) = mp_fv f"
| "mp_fv (FOnce _ f) = mp_fv f"
| "mp_fv (FAlways _ f) = mp_fv f"
| "mp_fv (FPastAlways _ f) = mp_fv f"
| "mp_fv (FSince _ f g) = mp_union (mp_fv g) (mp_fv f)"
| "mp_fv (FTrigger _ f g) = mp_union (mp_fv g) (mp_fv f)"
| "mp_fv (FUntil _ f g) = mp_union (mp_fv g) (mp_fv f)"
| "mp_fv (FRelease _ f g) = mp_union (mp_fv g) (mp_fv f)"
| "mp_fv (FFrex _ r) = mp_fv_r r"
| "mp_fv (FPrex _ r) = mp_fv_r r"
| "mp_fv_r (RSkip _) = []"
| "mp_fv_r (RTest f) = mp_fv f"
| "mp_fv_r (RConcat r s) = mp_union (mp_fv_r r) (mp_fv_r s)"
| "mp_fv_r (RPlus r s) = mp_union (mp_fv_r r) (mp_fv_r s)"
| "mp_fv_r (RStar r) = mp_fv_r r"

text \<open>The free variables in the order of the output, each once; MonPoly's list may repeat a
  variable.\<close>

definition out_vars :: "formula \<Rightarrow> string list" where
  "out_vars f = dedup (mp_fv f)"

subsection \<open>Eliminating the syntactic sugar\<close>

text \<open>MonPoly's @{text Rewriting.elim_syntactic_sugar}, applied with rewriting, the default; it also
  drops unused quantified variables.\<close>

definition ffalse :: formula where
  "ffalse = FNeg (FEqual (TCst (CStr ''x'')) (TCst (CStr ''x'')))"

definition ex_used :: "string list \<Rightarrow> formula \<Rightarrow> formula" where
  "ex_used vs f = (let vs' = filter (\<lambda>v. v \<in> set (mp_fv f)) vs in if vs' = [] then f else FExists vs' f)"

fun elim_sugar :: "formula \<Rightarrow> formula"
and elim_sugar_r :: "regex \<Rightarrow> regex" where
  "elim_sugar (FLet p f g) = FLet p (elim_sugar f) (elim_sugar g)"
| "elim_sugar (FLetPast p f g) = FLetPast p (elim_sugar f) (elim_sugar g)"
| "elim_sugar (FLetRec p f g) = FLetRec p (elim_sugar f) (elim_sugar g)"
| "elim_sugar (FFrz p f g) = FFrz p (elim_sugar f) (elim_sugar g)"
| "elim_sugar (FNeg f) = FNeg (elim_sugar f)"
| "elim_sugar (FAnd f g) = FAnd (elim_sugar f) (elim_sugar g)"
| "elim_sugar (FOr f g) = FOr (elim_sugar f) (elim_sugar g)"
| "elim_sugar (FExists vs f) = ex_used vs (elim_sugar f)"
| "elim_sugar (FImplies f g) = FOr (FNeg (elim_sugar f)) (elim_sugar g)"
| "elim_sugar (FEquiv f g) = FAnd (FOr (FNeg (elim_sugar f)) (elim_sugar g)) (FOr (elim_sugar f) (FNeg (elim_sugar g)))"
| "elim_sugar (FForAll vs f) = FNeg (ex_used vs (FNeg (elim_sugar f)))"
| "elim_sugar (FAggreg y op x g f) = FAggreg y op x g (elim_sugar f)"
| "elim_sugar (FPrev i f) = FPrev i (elim_sugar f)"
| "elim_sugar (FNext i f) = FNext i (elim_sugar f)"
| "elim_sugar (FEventually i f) = FEventually i (elim_sugar f)"
| "elim_sugar (FOnce i f) = FOnce i (elim_sugar f)"
| "elim_sugar (FAlways i f) = FRelease i ffalse (elim_sugar f)"
| "elim_sugar (FPastAlways i f) = FTrigger i ffalse (elim_sugar f)"
| "elim_sugar (FSince i f g) = FSince i (elim_sugar f) (elim_sugar g)"
| "elim_sugar (FUntil i f g) = FUntil i (elim_sugar f) (elim_sugar g)"
| "elim_sugar (FTrigger i f g) = FTrigger i (elim_sugar f) (elim_sugar g)"
| "elim_sugar (FRelease i f g) = FRelease i (elim_sugar f) (elim_sugar g)"
| "elim_sugar (FFrex i r) = FFrex i (elim_sugar_r r)"
| "elim_sugar (FPrex i r) = FPrex i (elim_sugar_r r)"
| "elim_sugar f = f"
| "elim_sugar_r (RTest f) = RTest (elim_sugar f)"
| "elim_sugar_r (RConcat r s) = RConcat (elim_sugar_r r) (elim_sugar_r s)"
| "elim_sugar_r (RPlus r s) = RPlus (elim_sugar_r r) (elim_sugar_r s)"
| "elim_sugar_r (RStar r) = RStar (elim_sugar_r r)"
| "elim_sugar_r r = r"

subsection \<open>Messages of the conversion\<close>

text \<open>Unsupported parts are reported as by MonPoly's exception @{text UnsupportedFragment}, which
  ends the program.\<close>

definition unsupported :: "string \<Rightarrow> string" where
  "unsupported msg = ''Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment('' @
     CHR 0x22 # escaped msg @ CHR 0x22 # '')''"

definition string_of_int :: "int \<Rightarrow> string" where
  "string_of_int i = (if i < 0 then CHR ''-'' # digits_of_nat (nat (- i)) else digits_of_nat (nat i))"

fun string_of_cst :: "cst \<Rightarrow> string" where
  "string_of_cst (CInt i) = string_of_int i"
| "string_of_cst (CStr s) = CHR 0x22 # s @ [CHR 0x22]"
| "string_of_cst (CFloat s) = s"
| "string_of_cst (CRegexp s) = CHR ''r'' # CHR 0x22 # s @ [CHR 0x22]"

definition paren :: "bool \<Rightarrow> string \<Rightarrow> string" where
  "paren b s = (if b then s else ''('' @ s @ '')'')"

primrec t2s :: "trm \<Rightarrow> bool \<Rightarrow> string" where
  "t2s (TVar v) b = v"
| "t2s (TCst c) b = string_of_cst c"
| "t2s (TF2i u) b = paren b (''f2i('' @ t2s u True @ '')'')"
| "t2s (TI2f u) b = paren b (''i2f('' @ t2s u True @ '')'')"
| "t2s (TI2s u) b = paren b (''i2s('' @ t2s u True @ '')'')"
| "t2s (TS2i u) b = paren b (''s2i('' @ t2s u True @ '')'')"
| "t2s (TF2s u) b = paren b (''f2s('' @ t2s u True @ '')'')"
| "t2s (TS2f u) b = paren b (''s2f('' @ t2s u True @ '')'')"
| "t2s (TDayOfMonth u) b = paren b (''DAY_OF_MONTH('' @ t2s u True @ '')'')"
| "t2s (TMonth u) b = paren b (''MONTH('' @ t2s u True @ '')'')"
| "t2s (TYear u) b = paren b (''YEAR('' @ t2s u True @ '')'')"
| "t2s (TFormatDate u) b = paren b (''FORMAT_DATE('' @ t2s u True @ '')'')"
| "t2s (TR2s u) b = paren b (''r2s('' @ t2s u True @ '')'')"
| "t2s (TS2r u) b = paren b (''s2r('' @ t2s u True @ '')'')"
| "t2s (TPlus u v) b = paren b (t2s u False @ '' + '' @ t2s v False)"
| "t2s (TMinus u v) b = paren b (t2s u False @ '' - '' @ t2s v False)"
| "t2s (TUMinus u) b = paren b (''-'' @ t2s u False)"
| "t2s (TMult u v) b = paren b (t2s u False @ '' * '' @ t2s v False)"
| "t2s (TDiv u v) b = paren b (t2s u False @ '' / '' @ t2s v False)"
| "t2s (TMod u v) b = paren b (t2s u False @ '' mod '' @ t2s v False)"
definition string_of_term :: "trm \<Rightarrow> string" where
  "string_of_term t = t2s t True"

definition string_of_opt_term :: "trm option \<Rightarrow> string" where
  "string_of_opt_term t = (case t of None \<Rightarrow> ''_'' | Some u \<Rightarrow> string_of_term u)"

fun between_list :: "string \<Rightarrow> string list \<Rightarrow> string list" where
  "between_list s [] = []"
| "between_list s [x] = [x]"
| "between_list s (x # y # zs) = x # s # between_list s (y # zs)"

fun string_of_bound_l :: "bound \<Rightarrow> string" where
  "string_of_bound_l (OBnd a) = ''('' @ string_of_int a @ '',''"
| "string_of_bound_l (CBnd a) = ''['' @ string_of_int a @ '',''"
| "string_of_bound_l BInf = ''(*,''"

fun string_of_bound_r :: "bound \<Rightarrow> string" where
  "string_of_bound_r (OBnd a) = string_of_int a @ '')''"
| "string_of_bound_r (CBnd a) = string_of_int a @ '']''"
| "string_of_bound_r BInf = ''*)''"

definition string_of_interval :: "interval \<Rightarrow> string" where
  "string_of_interval i = string_of_bound_l (fst i) @ string_of_bound_r (snd i)"

subsection \<open>Terms and intervals\<close>

text \<open>The de Bruijn index of a variable: the bound variables innermost first, then the free ones.\<close>

definition pos_of :: "'a list \<Rightarrow> 'a \<Rightarrow> nat" where
  "pos_of xs a = length (takeWhile (\<lambda>x. x \<noteq> a) xs)"

definition var_idx :: "string list \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> nat" where
  "var_idx fvl bvl a = (if a \<in> set bvl then pos_of bvl a else length bvl + pos_of fvl a)"

text \<open>The reader of floating point numbers is a parameter; the front end passes OCaml's
  @{text float_of_string_opt}, which MonPoly's lexer also uses.\<close>

definition bytes_of_string :: "string \<Rightarrow> bytes" where
  "bytes_of_string = Abs_bytes"

fun conv_cst :: "(bytes \<Rightarrow> double option) \<Rightarrow> cst \<Rightarrow> string + event_data" where
  "conv_cst pf (CInt i) = Inr (EInt (integer_of_int i))"
| "conv_cst pf (CStr s) = Inr (EString (str8_of_string s))"
| "conv_cst pf (CFloat s) = (case pf (bytes_of_string s) of
     Some d \<Rightarrow> Inr (EFloat d)
   | None \<Rightarrow> Inl (unsupported (''Unsupported float constant '' @ s)))"
| "conv_cst pf (CRegexp s) = Inl (unsupported ''Regular expression constant are not supported'')"

fun conv_trm :: "(bytes \<Rightarrow> double option) \<Rightarrow> string list \<Rightarrow> string list \<Rightarrow> trm \<Rightarrow> string + Formula.trm" where
  "conv_trm pf fvl bvl (TVar a) = Inr (Formula.Var (var_idx fvl bvl a))"
| "conv_trm pf fvl bvl (TCst c) = map_sum id Formula.Const (conv_cst pf c)"
| "conv_trm pf fvl bvl (TF2i t) = map_sum id Formula.F2i (conv_trm pf fvl bvl t)"
| "conv_trm pf fvl bvl (TI2f t) = map_sum id Formula.I2f (conv_trm pf fvl bvl t)"
| "conv_trm pf fvl bvl (TUMinus t) = map_sum id Formula.UMinus (conv_trm pf fvl bvl t)"
| "conv_trm pf fvl bvl (TPlus t u) = (case conv_trm pf fvl bvl t of Inl e \<Rightarrow> Inl e
     | Inr a \<Rightarrow> map_sum id (Formula.Plus a) (conv_trm pf fvl bvl u))"
| "conv_trm pf fvl bvl (TMinus t u) = (case conv_trm pf fvl bvl t of Inl e \<Rightarrow> Inl e
     | Inr a \<Rightarrow> map_sum id (Formula.Minus a) (conv_trm pf fvl bvl u))"
| "conv_trm pf fvl bvl (TMult t u) = (case conv_trm pf fvl bvl t of Inl e \<Rightarrow> Inl e
     | Inr a \<Rightarrow> map_sum id (Formula.Mult a) (conv_trm pf fvl bvl u))"
| "conv_trm pf fvl bvl (TDiv t u) = (case conv_trm pf fvl bvl t of Inl e \<Rightarrow> Inl e
     | Inr a \<Rightarrow> map_sum id (Formula.Div a) (conv_trm pf fvl bvl u))"
| "conv_trm pf fvl bvl (TMod t u) = (case conv_trm pf fvl bvl t of Inl e \<Rightarrow> Inl e
     | Inr a \<Rightarrow> map_sum id (Formula.Mod a) (conv_trm pf fvl bvl u))"
| "conv_trm pf fvl bvl t = Inl (unsupported (''Unsupported term '' @ string_of_term t))"

fun conv_trms :: "(bytes \<Rightarrow> double option) \<Rightarrow> string list \<Rightarrow> string list \<Rightarrow> trm list \<Rightarrow> string + Formula.trm list" where
  "conv_trms pf fvl bvl [] = Inr []"
| "conv_trms pf fvl bvl (t # ts) = (case conv_trm pf fvl bvl t of Inl e \<Rightarrow> Inl e
     | Inr a \<Rightarrow> map_sum id (Cons a) (conv_trms pf fvl bvl ts))"

text \<open>A negative bound of an interval counts as zero.\<close>

definition conv_intv :: "interval \<Rightarrow> string + \<I>" where
  "conv_intv i = (let err = Inl (unsupported (''Unsupported interval '' @ string_of_interval i)) in
     case fst i of BInf \<Rightarrow> err | _ \<Rightarrow>
     let l = (case fst i of OBnd a \<Rightarrow> a + 1 | CBnd a \<Rightarrow> a | BInf \<Rightarrow> 0) in
     (case snd i of
       BInf \<Rightarrow> Inr (interval (nat l) \<infinity>)
     | b \<Rightarrow> let r = (case b of OBnd a \<Rightarrow> a - 1 | CBnd a \<Rightarrow> a | BInf \<Rightarrow> 0) in
         if l \<le> r then Inr (interval (nat l) (enat (nat r))) else err))"

fun conv_agg_op :: "agg_op \<Rightarrow> Formula.agg_type" where
  "conv_agg_op ACnt = Formula.Agg_Cnt"
| "conv_agg_op AMin = Formula.Agg_Min"
| "conv_agg_op AMax = Formula.Agg_Max"
| "conv_agg_op ASum = Formula.Agg_Sum"
| "conv_agg_op AAvg = Formula.Agg_Avg"
| "conv_agg_op AMed = Formula.Agg_Med"

subsection \<open>Conversion of formulas\<close>

text \<open>A counter is threaded for the type variables of quantified variables and aggregations; the
  first ones are those of the free variables.\<close>

type_synonym 'a conv = "nat \<Rightarrow> string + 'a \<times> nat"

definition cbind :: "'a conv \<Rightarrow> ('a \<Rightarrow> 'b conv) \<Rightarrow> 'b conv" where
  "cbind m f k = (case m k of Inl e \<Rightarrow> Inl e | Inr (a, k') \<Rightarrow> f a k')"

definition cret :: "'a \<Rightarrow> 'a conv" where
  "cret a k = Inr (a, k)"

definition clift :: "string + 'a \<Rightarrow> 'a conv" where
  "clift x k = map_sum id (\<lambda>a. (a, k)) x"

lemma cbind_cong[fundef_cong]:
  "m k = m' k \<Longrightarrow> (\<And>a k'. m k = Inr (a, k') \<Longrightarrow> f a k' = f' a k') \<Longrightarrow> cbind m f k = cbind m' f' k"
  by (auto simp: cbind_def split: sum.splits)

adhoc_overloading Monad_Syntax.bind \<rightleftharpoons> cbind

definition fresh_ty :: "tysym conv" where
  "fresh_ty k = Inr (TAny k, Suc k)"

fun ex_wrap :: "nat \<Rightarrow> tysym Formula.formula \<Rightarrow> tysym Formula.formula conv" where
  "ex_wrap 0 f = cret f"
| "ex_wrap (Suc n) f = do { t \<leftarrow> fresh_ty; ex_wrap n (Formula.Exists t f) }"

fun fresh_tys :: "nat \<Rightarrow> tysym list conv" where
  "fresh_tys 0 = cret []"
| "fresh_tys (Suc n) = do { t \<leftarrow> fresh_ty; ts \<leftarrow> fresh_tys n; cret (t # ts) }"

definition truth :: "tysym Formula.formula" where
  "truth = Formula.Eq (Formula.Const (EInt 0)) (Formula.Const (EInt 0))"

definition special_preds :: "string list" where
  "special_preds = [''tp'', ''ts'', ''tpts'']"

text \<open>@{text lets}: the predicates bound where the subformula occurs by @{text LET}, @{text LETPAST},
  @{text LETREC} or @{text FRZ}, with their arities.\<close>

fun conv_pred :: "(bytes \<Rightarrow> double option) \<Rightarrow> string list \<Rightarrow> string list \<Rightarrow> (string \<times> nat) list \<Rightarrow>
    predicate \<Rightarrow> string + tysym Formula.formula" where
  "conv_pred pf fvl bvl lets (n, ts) = (case conv_trms pf fvl bvl ts of
     Inl e \<Rightarrow> Inl e
   | Inr us \<Rightarrow> Inr (if n \<in> set special_preds \<and> (n, length ts) \<notin> set lets then
       (case (n, us) of
         (''tp'', [u]) \<Rightarrow> Formula.TP u
       | (''ts'', [u]) \<Rightarrow> Formula.TS u
       | (''tpts'', [u, v]) \<Rightarrow> Formula.And (Formula.TP u) (Formula.TS v)
       | _ \<Rightarrow> Formula.Pred (str8_of_string n) us)
     else Formula.Pred (str8_of_string n) us))"

text \<open>The parameters of a definition by @{text LET}, @{text LETPAST}, @{text LETREC} or @{text FRZ}
  have to be distinct variables, and exactly the free variables of its body: the monitor's formula
  refers to them by their positions and gives the predicate as many arguments as its body has free
  variables.\<close>

definition def_params :: "predicate \<Rightarrow> formula \<Rightarrow> string + string list" where
  "def_params p f = (let vs = pvars p; ws = out_vars f;
     err = (\<lambda>s. Inl (unsupported (''Unsupported definition of '' @ fst p @ ''/'' @
       digits_of_nat (length (snd p)) @ '': '' @ s))) in
     if length vs \<noteq> length (snd p) \<or> \<not> distinct vs then err ''its parameters are not distinct variables''
     else (case filter (\<lambda>v. v \<notin> set vs) ws of
       v # _ \<Rightarrow> err (''the variable '' @ v @ '' is free in its body but not a parameter'')
     | [] \<Rightarrow> (case filter (\<lambda>v. v \<notin> set ws) vs of
         v # _ \<Rightarrow> err (''the parameter '' @ v @ '' is not free in its body'')
       | [] \<Rightarrow> Inr vs)))"

fun conv_f :: "(bytes \<Rightarrow> double option) \<Rightarrow> string list \<Rightarrow> string list \<Rightarrow> (string \<times> nat) list \<Rightarrow>
    formula \<Rightarrow> tysym Formula.formula conv"
and conv_r :: "(bytes \<Rightarrow> double option) \<Rightarrow> string list \<Rightarrow> string list \<Rightarrow> (string \<times> nat) list \<Rightarrow>
    regex \<Rightarrow> tysym Formula.formula Regex.regex conv" where
  "conv_f pf fvl bvl lets (FEqual t u) = clift (case conv_trm pf fvl bvl t of Inl e \<Rightarrow> Inl e
     | Inr a \<Rightarrow> map_sum id (Formula.Eq a) (conv_trm pf fvl bvl u))"
| "conv_f pf fvl bvl lets (FLess t u) = clift (case conv_trm pf fvl bvl t of Inl e \<Rightarrow> Inl e
     | Inr a \<Rightarrow> map_sum id (Formula.Less a) (conv_trm pf fvl bvl u))"
| "conv_f pf fvl bvl lets (FLessEq t u) = clift (case conv_trm pf fvl bvl t of Inl e \<Rightarrow> Inl e
     | Inr a \<Rightarrow> map_sum id (Formula.LessEq a) (conv_trm pf fvl bvl u))"
| "conv_f pf fvl bvl lets (FSubstring t u) = clift (Inl (unsupported
     (''Unsupported formula '' @ string_of_term t @ '' SUBSTRING '' @ string_of_term u)))"
| "conv_f pf fvl bvl lets (FMatches t u ts) = clift (Inl (unsupported
     (''Unsupported formula '' @ string_of_term t @ '' MATCHES '' @ string_of_term u @
      (if ts = [] then [] else '' ('' @ concat (between_list '', '' (map string_of_opt_term ts)) @ '')''))))"
| "conv_f pf fvl bvl lets (FPred p) = clift (conv_pred pf fvl bvl lets p)"
| "conv_f pf fvl bvl lets (FLet p f g) = do {
     vs \<leftarrow> clift (def_params p f); a \<leftarrow> conv_f pf vs [] lets f;
     b \<leftarrow> conv_f pf fvl bvl ((fst p, length (snd p)) # lets) g;
     cret (Formula.Let (str8_of_string (fst p)) a b) }"
| "conv_f pf fvl bvl lets (FLetPast p f g) = do {
     vs \<leftarrow> clift (def_params p f); a \<leftarrow> conv_f pf vs [] ((fst p, length (snd p)) # lets) f;
     b \<leftarrow> conv_f pf fvl bvl ((fst p, length (snd p)) # lets) g;
     cret (Formula.LetPast (str8_of_string (fst p)) a b) }"
| "conv_f pf fvl bvl lets (FLetRec p f g) = do {
     vs \<leftarrow> clift (def_params p f); a \<leftarrow> conv_f pf vs [] ((fst p, length (snd p)) # lets) f;
     b \<leftarrow> conv_f pf fvl bvl ((fst p, length (snd p)) # lets) g;
     cret (Formula.LetRec (str8_of_string (fst p)) a b) }"
| "conv_f pf fvl bvl lets (FFrz p f g) = do {
     vs \<leftarrow> clift (def_params p f); a \<leftarrow> conv_f pf vs [] lets f;
     b \<leftarrow> conv_f pf fvl bvl ((fst p, length (snd p)) # lets) g;
     cret (Formula.Frz (str8_of_string (fst p)) a b) }"
| "conv_f pf fvl bvl lets (FNeg f) = do { a \<leftarrow> conv_f pf fvl bvl lets f; cret (Formula.Neg a) }"
| "conv_f pf fvl bvl lets (FAnd f g) = do {
     a \<leftarrow> conv_f pf fvl bvl lets f; b \<leftarrow> conv_f pf fvl bvl lets g; cret (Formula.And a b) }"
| "conv_f pf fvl bvl lets (FOr f g) = do {
     a \<leftarrow> conv_f pf fvl bvl lets f; b \<leftarrow> conv_f pf fvl bvl lets g; cret (Formula.Or a b) }"
| "conv_f pf fvl bvl lets (FImplies f g) = do {
     a \<leftarrow> conv_f pf fvl bvl lets f; b \<leftarrow> conv_f pf fvl bvl lets g; cret (Formula.Or (Formula.Neg a) b) }"
| "conv_f pf fvl bvl lets (FEquiv f g) = do {
     a \<leftarrow> conv_f pf fvl bvl lets f; b \<leftarrow> conv_f pf fvl bvl lets g;
     cret (Formula.And (Formula.Or (Formula.Neg a) b) (Formula.Or (Formula.Neg b) a)) }"
| "conv_f pf fvl bvl lets (FExists vs f) = do {
     a \<leftarrow> conv_f pf fvl (vs @ bvl) lets f; ex_wrap (length vs) a }"
| "conv_f pf fvl bvl lets (FForAll vs f) = do {
     a \<leftarrow> conv_f pf fvl (vs @ bvl) lets f; b \<leftarrow> ex_wrap (length vs) (Formula.Neg a); cret (Formula.Neg b) }"
| "conv_f pf fvl bvl lets (FAggreg y op x g f) = (let bound = filter (\<lambda>v. v \<notin> set g) (dedup (mp_fv f)) in do {
     t \<leftarrow> fresh_ty;
     ts \<leftarrow> fresh_tys (length bound);
     u \<leftarrow> clift (conv_trm pf fvl (bound @ bvl) (TVar x));
     a \<leftarrow> conv_f pf fvl (bound @ bvl) lets f;
     cret (Formula.Agg (var_idx fvl bvl y) (conv_agg_op op, t) ts u a) })"
| "conv_f pf fvl bvl lets (FPrev i f) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_f pf fvl bvl lets f; cret (Formula.Prev I a) }"
| "conv_f pf fvl bvl lets (FNext i f) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_f pf fvl bvl lets f; cret (Formula.Next I a) }"
| "conv_f pf fvl bvl lets (FEventually i f) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_f pf fvl bvl lets f; cret (Formula.Until truth I a) }"
| "conv_f pf fvl bvl lets (FOnce i f) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_f pf fvl bvl lets f; cret (Formula.Since truth I a) }"
| "conv_f pf fvl bvl lets (FAlways i f) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_f pf fvl bvl lets f;
     cret (Formula.Neg (Formula.Until truth I (Formula.Neg a))) }"
| "conv_f pf fvl bvl lets (FPastAlways i f) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_f pf fvl bvl lets f;
     cret (Formula.Neg (Formula.Since truth I (Formula.Neg a))) }"
| "conv_f pf fvl bvl lets (FSince i f g) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_f pf fvl bvl lets f; b \<leftarrow> conv_f pf fvl bvl lets g;
     cret (Formula.Since a I b) }"
| "conv_f pf fvl bvl lets (FTrigger i f g) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_f pf fvl bvl lets f; b \<leftarrow> conv_f pf fvl bvl lets g;
     cret (Formula.Trigger a I b) }"
| "conv_f pf fvl bvl lets (FUntil i f g) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_f pf fvl bvl lets f; b \<leftarrow> conv_f pf fvl bvl lets g;
     cret (Formula.Until a I b) }"
| "conv_f pf fvl bvl lets (FRelease i f g) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_f pf fvl bvl lets f; b \<leftarrow> conv_f pf fvl bvl lets g;
     cret (Formula.Release a I b) }"
| "conv_f pf fvl bvl lets (FFrex i r) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_r pf fvl bvl lets r; cret (Formula.MatchF I a) }"
| "conv_f pf fvl bvl lets (FPrex i r) = do {
     I \<leftarrow> clift (conv_intv i); a \<leftarrow> conv_r pf fvl bvl lets r; cret (Formula.MatchP I a) }"
| "conv_r pf fvl bvl lets (RSkip n) = cret (Regex.Skip n)"
| "conv_r pf fvl bvl lets (RTest f) = do { a \<leftarrow> conv_f pf fvl bvl lets f; cret (Regex.Test a) }"
| "conv_r pf fvl bvl lets (RConcat r s) = do {
     a \<leftarrow> conv_r pf fvl bvl lets r; b \<leftarrow> conv_r pf fvl bvl lets s; cret (Regex.Times a b) }"
| "conv_r pf fvl bvl lets (RPlus r s) = do {
     a \<leftarrow> conv_r pf fvl bvl lets r; b \<leftarrow> conv_r pf fvl bvl lets s; cret (Regex.Plus a b) }"
| "conv_r pf fvl bvl lets (RStar r) = do { a \<leftarrow> conv_r pf fvl bvl lets r; cret (Regex.Star a) }"

subsection \<open>Folding ground terms\<close>

text \<open>Ground terms are replaced by their values in the atoms where MonPoly's front end folds them,
  as by @{text Rewriting.simplify_terms}. A term without a type has no value; it stays, and the type
  checker reports it.\<close>

definition fold_trm :: "Formula.trm \<Rightarrow> Formula.trm" where
  "fold_trm t = (if Formula.fv_trm_list t = [] \<and> \<not> isl (check_trm TAny (TAny 0) t)
     then Formula.Const (Formula.eval_trm [] t) else t)"

fun fold_ground :: "'t Formula.formula \<Rightarrow> 't Formula.formula" where
  "fold_ground (Formula.Pred p ts) = Formula.Pred p (map fold_trm ts)"
| "fold_ground (Formula.Let p f g) = Formula.Let p (fold_ground f) (fold_ground g)"
| "fold_ground (Formula.Frz p f g) = Formula.Frz p (fold_ground f) (fold_ground g)"
| "fold_ground (Formula.LetPast p f g) = Formula.LetPast p (fold_ground f) (fold_ground g)"
| "fold_ground (Formula.LetRec p f g) = Formula.LetRec p (fold_ground f) (fold_ground g)"
| "fold_ground (Formula.Eq t u) = Formula.Eq (fold_trm t) (fold_trm u)"
| "fold_ground (Formula.Less t u) = Formula.Less (fold_trm t) (fold_trm u)"
| "fold_ground (Formula.LessEq t u) = Formula.LessEq (fold_trm t) (fold_trm u)"
| "fold_ground (Formula.Neg f) = Formula.Neg (fold_ground f)"
| "fold_ground (Formula.Or f g) = Formula.Or (fold_ground f) (fold_ground g)"
| "fold_ground (Formula.And f g) = Formula.And (fold_ground f) (fold_ground g)"
| "fold_ground (Formula.Ands fs) = Formula.Ands (map fold_ground fs)"
| "fold_ground (Formula.Exists t f) = Formula.Exists t (fold_ground f)"
| "fold_ground (Formula.Agg y \<omega> b u f) = Formula.Agg y \<omega> b u (fold_ground f)"
| "fold_ground (Formula.Prev I f) = Formula.Prev I (fold_ground f)"
| "fold_ground (Formula.Next I f) = Formula.Next I (fold_ground f)"
| "fold_ground (Formula.Since f I g) = Formula.Since (fold_ground f) I (fold_ground g)"
| "fold_ground (Formula.Until f I g) = Formula.Until (fold_ground f) I (fold_ground g)"
| "fold_ground (Formula.Trigger f I g) = Formula.Trigger (fold_ground f) I (fold_ground g)"
| "fold_ground (Formula.Release f I g) = Formula.Release (fold_ground f) I (fold_ground g)"
| "fold_ground (Formula.MatchF I r) = Formula.MatchF I (Regex.regex.map_regex fold_ground r)"
| "fold_ground (Formula.MatchP I r) = Formula.MatchP I (Regex.regex.map_regex fold_ground r)"
| "fold_ground (Formula.TP t) = Formula.TP (fold_trm t)"
| "fold_ground (Formula.TS t) = Formula.TS (fold_trm t)"

lemma check_trm_wty:
  assumes "\<not> isl (check_trm E typ t)"
  obtains E' ty where "E' \<turnstile> t :: ty"
proof -
  obtain f where "check_trm E typ t = Inr f"
    using assms by (cases "check_trm E typ t") auto
  then have "wty_result_fX_trm E typ t f"
    by (rule check_trm_sound)
  moreover from this have "wf_f (tysym.TCst \<circ> (trivial_inst \<circ> f))"
    using wf_f_comp[OF wf_trivial] by (simp add: wty_result_fX_trm_def comp_assoc)
  ultimately show thesis
    using that wf_trivial unfolding wty_result_fX_trm_def by blast
qed

lemma eval_fold_trm[simp]: "Formula.eval_trm v (fold_trm t) = Formula.eval_trm v t"
  by (auto simp: fold_trm_def simp flip: set_fvi_trm_list intro: eval_trm_fv_cong)

lemma fvi_fold_trm[simp]: "Formula.fvi_trm b (fold_trm t) = Formula.fvi_trm b t"
  by (auto simp: fold_trm_def fvi_trm_iff_fv_trm[of _ b] simp flip: set_empty)

lemma wty_fold_trm: "wty_trm E (fold_trm t) = wty_trm E t"
proof (cases "Formula.fv_trm_list t = [] \<and> \<not> isl (check_trm TAny (TAny 0) t)")
  case True
  then have fv: "Formula.fv_trm t = {}"
    by (simp flip: set_fvi_trm_list)
  obtain E' ty' where "E' \<turnstile> t :: ty'"
    using True check_trm_wty by blast
  then have ty': "E \<turnstile> t :: ty'"
    using wty_trm_fv_cong[of t E' E] fv by simp
  then have "ty_of (Formula.eval_trm [] t) = ty'"
    using ty_of_eval_trm fv by simp
  then show ?thesis
    using True ty' by (auto simp: fun_eq_iff fold_trm_def elim: wty_trm.cases intro: wty_trm.Const dest: wty_trm_cong_aux)
qed (simp only: fold_trm_def if_False)

lemma fvi_fold_ground[simp]: "Formula.fvi b (fold_ground \<phi>) = Formula.fvi b \<phi>"
  by (induction \<phi> arbitrary: b) (auto simp: fv_regex_alt regex.set_map)

lemma nfv_fold_ground[simp]: "Formula.nfv (fold_ground \<phi>) = Formula.nfv \<phi>"
  by (simp add: Formula.nfv_def)

text \<open>Folding keeps the meaning of the formula and its types.\<close>

lemma sat_fold_ground: "Formula.sat \<sigma> V v i (fold_ground \<phi>) \<longleftrightarrow> Formula.sat \<sigma> V v i \<phi>"
  by (induction \<phi> arbitrary: V v i) (auto simp: match_map_regex_cong comp_def split: nat.splits option.splits)

inductive_simps wty_formula_simps: "S, E \<turnstile> Formula.Pred p ts"
  "S, E \<turnstile> Formula.Let p \<phi> \<psi>" "S, E \<turnstile> Formula.Frz p \<phi> \<psi>"
  "S, E \<turnstile> Formula.LetPast p \<phi> \<psi>" "S, E \<turnstile> Formula.LetRec p \<phi> \<psi>"
  "S, E \<turnstile> Formula.Eq t u" "S, E \<turnstile> Formula.Less t u"
  "S, E \<turnstile> Formula.LessEq t u" "S, E \<turnstile> Formula.Neg \<phi>"
  "S, E \<turnstile> Formula.Or \<phi> \<psi>" "S, E \<turnstile> Formula.And \<phi> \<psi>"
  "S, E \<turnstile> Formula.Ands \<phi>s" "S, E \<turnstile> Formula.Exists t \<phi>"
  "S, E \<turnstile> Formula.Agg y \<omega> tys u \<phi>" "S, E \<turnstile> Formula.Prev I \<phi>"
  "S, E \<turnstile> Formula.Next I \<phi>" "S, E \<turnstile> Formula.Since \<phi> I \<psi>"
  "S, E \<turnstile> Formula.Until \<phi> I \<psi>" "S, E \<turnstile> Formula.Trigger \<phi> I \<psi>"
  "S, E \<turnstile> Formula.Release \<phi> I \<psi>" "S, E \<turnstile> Formula.MatchP I r"
  "S, E \<turnstile> Formula.MatchF I r" "S, E \<turnstile> Formula.TP t"
  "S, E \<turnstile> Formula.TS t"

lemma wty_fold_ground: "S, E \<turnstile> fold_ground \<phi> \<longleftrightarrow> S, E \<turnstile> \<phi>"
  by (induction \<phi> arbitrary: S E)
    (simp_all add: wty_formula_simps wty_fold_trm list.rel_map regex.pred_set regex.set_map)

subsection \<open>Free variables of the converted formula\<close>

lemma length_pvars: "length (pvars p) = length (snd p) \<longleftrightarrow> snd p = map TVar (pvars p)"
proof -
  have le: "length (pvars (n, ts)) \<le> length ts" for n ts
    by (induction ts) (auto simp: pvars_def split: trm.splits)
  have "length (pvars (n, ts)) = length ts \<longleftrightarrow> ts = map TVar (pvars (n, ts))" for n ts
  proof (induction ts)
    case (Cons t ts)
    then show ?case
      using le[of n ts] by (cases t) (auto simp: pvars_def)
  qed (simp add: pvars_def)
  from this[of "fst p" "snd p"] show ?thesis
    by simp
qed

lemma def_params_Inr:
  "def_params p f = Inr vs \<longleftrightarrow> snd p = map TVar vs \<and> distinct vs \<and> set vs = set (mp_fv f)"
proof -
  have "def_params p f = Inr vs \<longleftrightarrow>
      vs = pvars p \<and> length vs = length (snd p) \<and> distinct vs \<and> set vs = set (mp_fv f)"
    by (auto simp: def_params_def Let_def out_vars_def filter_empty_conv split: list.splits)
  moreover have "vs = pvars p" if "snd p = map TVar vs"
    using that by (simp add: pvars_def comp_def)
  ultimately show ?thesis
    using length_pvars[of p] by metis
qed

lemma pos_of_less: "a \<in> set xs \<Longrightarrow> pos_of xs a < length xs"
  unfolding pos_of_def by (induction xs) auto

lemma pos_of_append: "pos_of (xs @ ys) a = (if a \<in> set xs then pos_of xs a else length xs + pos_of ys a)"
  unfolding pos_of_def by (induction xs) auto

lemma pos_of_image: "distinct xs \<Longrightarrow> pos_of xs ` set xs = {0..<length xs}"
proof -
  assume xs: "distinct xs"
  have "xs ! pos_of xs a = a" if "a \<in> set xs" for a
    using that unfolding pos_of_def by (induction xs) auto
  then have "inj_on (pos_of xs) (set xs)"
    by (metis inj_onI)
  then show "pos_of xs ` set xs = {0..<length xs}"
    using xs by (intro card_subset_eq) (auto simp: pos_of_less card_image distinct_card)
qed

lemma var_idx_append: "var_idx fvl (vs @ bvl) a =
    (if a \<in> set vs then pos_of vs a else length vs + var_idx fvl bvl a)"
  by (simp add: var_idx_def pos_of_append)

text \<open>Under quantifiers for @{term vs}, the other variables are shifted.\<close>

lemma var_idx_image_append:
  "{n. n + length vs \<in> var_idx fvl (vs @ bvl) ` A} = var_idx fvl bvl ` (A - set vs)"
proof -
  have "n + length vs = var_idx fvl (vs @ bvl) a \<longleftrightarrow> a \<notin> set vs \<and> n = var_idx fvl bvl a" for n a
    using pos_of_less[of a vs] by (auto simp: var_idx_append)
  then show ?thesis
    by blast
qed

lemma map_sum_Inr: "map_sum id g x = Inr y \<longleftrightarrow> (\<exists>a. x = Inr a \<and> y = g a)"
  by (cases x) auto

lemma fv_conv_trm: "conv_trm pf fvl bvl t = Inr u \<Longrightarrow> Formula.fv_trm u = var_idx fvl bvl ` set (tvars t)"
  by (induction pf fvl bvl t arbitrary: u rule: conv_trm.induct)
    (auto simp: image_Un map_sum_Inr split: sum.splits)

lemma fv_conv_trms: "conv_trms pf fvl bvl ts = Inr us \<Longrightarrow>
    \<Union> (Formula.fv_trm ` set us) = var_idx fvl bvl ` set (concat (map tvars ts))"
  by (induction ts arbitrary: us)
    (clarsimp simp: fv_conv_trm image_Un map_sum_Inr split: sum.splits)+

lemma fv_conv_pred: "conv_pred pf fvl bvl lets p = Inr \<phi> \<Longrightarrow>
    Formula.fv \<phi> = var_idx fvl bvl ` set (mp_pvars p)"
proof (cases p)
  case (Pair n ts)
  assume \<phi>: "conv_pred pf fvl bvl lets p = Inr \<phi>"
  then obtain us where us: "conv_trms pf fvl bvl ts = Inr us"
    by (auto simp: Pair split: sum.splits)
  have "Formula.fv \<phi> = \<Union> (Formula.fv_trm ` set us)"
    using \<phi> by (auto simp: Pair us special_preds_def split: if_splits list.splits)
  then show ?thesis
    unfolding fv_conv_trms[OF us] by (simp add: Pair mp_pvars_def)
qed

lemma cbind_Inr: "cbind m f k = Inr y \<longleftrightarrow> (\<exists>a k'. m k = Inr (a, k') \<and> f a k' = Inr y)"
  by (auto simp: cbind_def split: sum.splits)

lemma clift_Inr: "clift x k = Inr y \<longleftrightarrow> (\<exists>a. x = Inr a \<and> y = (a, k))"
  by (cases x) (auto simp: clift_def)

lemma cret_Inr: "cret a k = Inr y \<longleftrightarrow> y = (a, k)"
  by (auto simp: cret_def)

lemmas conv_Inr = cbind_Inr clift_Inr cret_Inr

lemma fv_ex_wrap: "ex_wrap n \<phi> k = Inr (\<psi>, k') \<Longrightarrow> Formula.fv \<psi> = {x. x + n \<in> Formula.fv \<phi>}"
  by (induction n \<phi> arbitrary: k k' \<psi> rule: ex_wrap.induct)
    (auto simp: conv_Inr fresh_ty_def fvi_Suc)

lemma length_fresh_tys: "fresh_tys n k = Inr (ts, k') \<Longrightarrow> length ts = n"
  by (induction n arbitrary: k k' ts) (auto simp: conv_Inr)

lemma set_mp_fv_matches:
  "set (fold (\<lambda>t s. case t of None \<Rightarrow> s | Some t \<Rightarrow> mp_union s (tvars t)) ts xs) =
    set xs \<union> set (concat (map tvars (List.map_filter id ts)))"
  by (induction ts arbitrary: xs) (auto split: option.splits)

lemma set_fv_f_subset: "set (fv_f f) \<subseteq> set (mp_fv f)"
  and set_fv_r_subset: "set (fv_r r) \<subseteq> set (mp_fv_r r)"
  by (induction f and r rule: fv_f_fv_r.induct)
    (auto simp: set_mp_fv_matches mp_pvars_def pvars_def split: trm.splits)

text \<open>The parser accepts only aggregations over a free variable and with free variables as groups
  (@{const ok_f}). For its formulas, the free variables of the monitor's formula are the positions
  of those of the input.\<close>

lemma fv_conv:
  "conv_f pf fvl bvl lets f k = Inr (\<phi>, k') \<Longrightarrow> ok_f f \<Longrightarrow>
    Formula.fv \<phi> = var_idx fvl bvl ` set (mp_fv f)"
  "conv_r pf fvl bvl lets r k = Inr (\<rho>, k') \<Longrightarrow> ok_r r \<Longrightarrow>
    Regex.fv_regex Formula.fv \<rho> = var_idx fvl bvl ` set (mp_fv_r r)"
proof (induction pf fvl bvl lets f and pf fvl bvl lets r arbitrary: k k' \<phi> and k k' \<rho>
    rule: conv_f_conv_r.induct)
  case (18 pf fvl bvl lets y op x g f)
  define bound where "bound = filter (\<lambda>v. v \<notin> set g) (dedup (mp_fv f))"
  have sub: "x \<in> set (mp_fv f)" "set g \<subseteq> set (mp_fv f)"
    using "18.prems"(2) set_fv_f_subset[of f] by auto
  obtain t ts a k1 where a: "conv_f pf fvl (bound @ bvl) lets f k1 = Inr (a, k')"
    and ts: "length ts = length bound"
    and \<phi>: "\<phi> = Formula.Agg (var_idx fvl bvl y) (conv_agg_op op, t) ts (Formula.Var (var_idx fvl (bound @ bvl) x)) a"
    using "18.prems"(1) by (auto simp: conv_Inr length_fresh_tys Let_def simp flip: bound_def)
  have "Formula.fv a = var_idx fvl (bound @ bvl) ` set (mp_fv f)"
    using "18.IH"[OF bound_def a] "18.prems"(2) by simp
  then have "Formula.fv \<phi> = insert (var_idx fvl bvl y)
      {n. n + length bound \<in> var_idx fvl (bound @ bvl) ` set (mp_fv f)}"
    using sub(1) by (auto simp: \<phi> ts fvi_iff_fv)
  also have "\<dots> = var_idx fvl bvl ` set (mp_fv (FAggreg y op x g f))"
    unfolding var_idx_image_append using sub(2) by (auto simp: bound_def)
  finally show ?case .
qed (auto simp: conv_Inr map_sum_Inr fv_conv_pred fv_ex_wrap truth_def var_idx_image_append image_Un
  dest!: fv_conv_trm split: sum.splits)

text \<open>Accepted definitions satisfy what the monitor's formula needs: the free variables of the body
  are the positions of the parameters, and the defined predicate has the arity it was written
  with.\<close>

theorem conv_definition:
  assumes "def_params p f = Inr vs" "conv_f pf vs [] lets f k = Inr (\<phi>, k')" "ok_f f"
  shows "Formula.fv \<phi> = {0..<length (snd p)}" "Formula.nfv \<phi> = length (snd p)"
proof -
  have vs: "snd p = map TVar vs" "distinct vs" "set vs = set (mp_fv f)"
    using assms(1) by (simp_all add: def_params_Inr)
  have "var_idx vs [] = pos_of vs"
    by (simp add: var_idx_def fun_eq_iff)
  then show fv: "Formula.fv \<phi> = {0..<length (snd p)}"
    using fv_conv(1)[OF assms(2,3)] pos_of_image[OF vs(2)] vs by simp
  show "Formula.nfv \<phi> = length (snd p)"
    unfolding Formula.nfv_def fv by (cases "length (snd p)") (auto intro!: Max_eqI)
qed

lemma fv_ffalse[simp]: "mp_fv ffalse = []" "fv_f ffalse = []"
  by (simp_all add: ffalse_def mp_union_def)

lemma fv_ex_used[simp]:
  "set (mp_fv (ex_used vs f)) = set (mp_fv f) - set vs" "set (fv_f (ex_used vs f)) = set (fv_f f) - set vs"
  using set_fv_f_subset[of f] by (auto simp: ex_used_def Let_def filter_empty_conv)

lemma fv_elim_sugar[simp]:
  "set (mp_fv (elim_sugar f)) = set (mp_fv f) \<and> set (fv_f (elim_sugar f)) = set (fv_f f)"
  "set (mp_fv_r (elim_sugar_r r)) = set (mp_fv_r r) \<and> set (fv_r (elim_sugar_r r)) = set (fv_r r)"
  by (induction f and r rule: elim_sugar_elim_sugar_r.induct) (auto simp: set_diff_eq)

lemma ok_f_elim_sugar: "ok_f f \<Longrightarrow> ok_f (elim_sugar f)" "ok_r r \<Longrightarrow> ok_r (elim_sugar_r r)"
  by (induction f and r rule: elim_sugar_elim_sugar_r.induct)
    (auto simp: ex_used_def ffalse_def Let_def)

subsection \<open>Formula of the input\<close>

text \<open>With rewriting (@{text rw}), the syntactic sugar is eliminated first; the free variables are
  numbered in the order of @{const out_vars}.\<close>

definition conv_formula :: "(bytes \<Rightarrow> double option) \<Rightarrow> bool \<Rightarrow> formula \<Rightarrow> string + tysym Formula.formula" where
  "conv_formula pf rw f = (let fvl = out_vars f in
     map_sum id (\<lambda>(\<phi>, _). if rw then fold_ground \<phi> else \<phi>)
       (conv_f pf fvl [] [] (if rw then elim_sugar f else f) (length fvl)))"

text \<open>The free variables of the monitor's formula are the positions of the output's columns.\<close>

theorem fv_conv_formula:
  assumes "conv_formula pf rw f = Inr \<phi>" "ok_f f"
  shows "Formula.fv \<phi> = {0..<length (out_vars f)}"
proof -
  obtain \<psi> k where \<psi>: "conv_f pf (out_vars f) [] [] (if rw then elim_sugar f else f) (length (out_vars f)) = Inr (\<psi>, k)"
    and \<phi>: "\<phi> = (if rw then fold_ground \<psi> else \<psi>)"
    using assms(1) by (auto simp: conv_formula_def Let_def map_sum_def split: sum.splits)
  have "Formula.fv \<phi> = var_idx (out_vars f) [] ` set (mp_fv f)"
    using fv_conv(1)[OF \<psi>] assms(2) by (auto simp: \<phi> ok_f_elim_sugar split: if_splits)
  also have "\<dots> = pos_of (out_vars f) ` set (out_vars f)"
    by (simp add: var_idx_def out_vars_def)
  finally show ?thesis
    using pos_of_image[of "out_vars f"] by (simp add: out_vars_def)
qed

(*<*)
end
(*>*)
