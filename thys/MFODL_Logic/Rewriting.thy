(*  Copyright 2021 Dawit Legesse Tirore, Dmitriy Traytel, Martin Raszyk
    This program is free software; you can redistribute it and/or modify
    it under the terms of the GNU Lesser General Public License as published by
    the Free Software Foundation; either version 2.1 of the License, or
    (at your option) any later version.

    This program is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU Lesser General Public License for more details.

    You should have received a copy of the GNU Lesser General Public License
    along with this program; if not, write to the Free Software
    Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA  02110-1301  USA
    *)
theory Rewriting
  imports Safety
begin

section \<open>Rewriting and normalization of formulas\<close>

subsection \<open>Extended formulas\<close>

text \<open>The rewriting works on formulas with the derived temporal operators as constructors.
@{text embed} and @{text project} translate to and from them, preserving the semantics.\<close>

datatype (discs_sels) 'a formula =
    Pred Formula.name "Formula.trm list"
  | Let Formula.name "'a formula" "'a formula"
  | Frz Formula.name "'a formula" "'a formula"
  | LetPast Formula.name "'a formula" "'a formula"
  | Eq Formula.trm Formula.trm
  | Less Formula.trm Formula.trm
  | LessEq Formula.trm Formula.trm
  | Neg "'a formula"
  | Or "'a formula" "'a formula"
  | And "'a formula" "'a formula"
  | Ands "'a formula list"
  | Exists 'a "'a formula"
  | Agg nat "'a Formula.agg_op" "'a list" Formula.trm "'a formula"
  | Prev \<I> "'a formula" 
  | Next \<I> "'a formula"
  | Once \<I> "'a formula" 
  | Eventually \<I> "'a formula"
  | Historically \<I> "'a formula"
  | Always \<I> "'a formula"
  | Since "'a formula" \<I> "'a formula"
  | Until "'a formula" \<I> "'a formula"
  | Trigger "'a formula" \<I> "'a formula"
  | Release "'a formula" \<I> "'a formula"
  | MatchF \<I> "'a formula Regex.regex"
  | MatchP \<I> "'a formula Regex.regex"
  | LetRec Formula.name "'a formula" "'a formula"
  | TP Formula.trm
  | TS Formula.trm

bundle rewrite_no_notation
begin

no_notation Pred ("_ \<dagger>\<^sub>R _" [85, 85] 85)
     and Eq (infixl "=\<^sub>R" 75)
     and LessEq ("(_/ \<le>\<^sub>R _)" [76,76] 75)
     and Less ("(_/ <\<^sub>R _)" [76,76] 75)
     and Neg ("\<not>\<^sub>R _" [82] 82)
     and And (infixr "\<and>\<^sub>R" 80)
     and Or (infixr "\<or>\<^sub>R" 80)
     and Exists ("\<exists>\<^sub>R:_. _" [70,70] 70)
     and Ands ("\<And>\<^sub>R _" [70] 70)
     and Prev ("\<^bold>Y\<^sub>R _ _" [55, 65] 65)
     and Next ("\<^bold>X\<^sub>R _ _" [55, 65] 65)
     and Since ("_ \<^bold>S\<^sub>R _ _" [60,55,60] 60)
     and Until ("_ \<^bold>U\<^sub>R _ _" [60,55,60] 60)
     and Trigger ("_ \<^bold>T\<^sub>R _ _" [60,55,60] 60)
     and Release ("_ \<^bold>R\<^sub>R _ _" [60,55,60] 60)
     and Once ("\<^bold>P\<^sub>R _ _" [55, 65] 65)
     and Historically ("\<^bold>H\<^sub>R _ _" [55, 65] 65)
     and Eventually ("\<^bold>F\<^sub>R _ _" [55, 65] 65)
     and Always ("\<^bold>G\<^sub>R _ _" [55, 65] 65)

end

bundle rewrite_notation
begin

notation Pred ("_ \<dagger>\<^sub>R _" [85, 85] 85)
     and Eq (infixl "=\<^sub>R" 75)
     and LessEq ("(_/ \<le>\<^sub>R _)" [76,76] 75)
     and Less ("(_/ <\<^sub>R _)" [76,76] 75)
     and Neg ("\<not>\<^sub>R _" [82] 82)
     and And (infixr "\<and>\<^sub>R" 80)
     and Or (infixr "\<or>\<^sub>R" 80)
     and Exists ("\<exists>\<^sub>R:_. _" [70,70] 70)
     and Ands ("\<And>\<^sub>R _" [70] 70)
     and Prev ("\<^bold>Y\<^sub>R _ _" [55, 65] 65)
     and Next ("\<^bold>X\<^sub>R _ _" [55, 65] 65)
     and Since ("_ \<^bold>S\<^sub>R _ _" [60,55,60] 60)
     and Until ("_ \<^bold>U\<^sub>R _ _" [60,55,60] 60)
     and Trigger ("_ \<^bold>T\<^sub>R _ _" [60,55,60] 60)
     and Release ("_ \<^bold>R\<^sub>R _ _" [60,55,60] 60)
     and Once ("\<^bold>P\<^sub>R _ _" [55, 65] 65)
     and Historically ("\<^bold>H\<^sub>R _ _" [55, 65] 65)
     and Eventually ("\<^bold>F\<^sub>R _ _" [55, 65] 65)
     and Always ("\<^bold>G\<^sub>R _ _" [55, 65] 65)

end

unbundle MFODL_notation
unbundle rewrite_notation

primrec project :: "'a formula \<Rightarrow> 'a Formula.formula"
  where "project (p \<dagger>\<^sub>R ts) = p \<dagger> ts"
  | "project (Let p \<phi> \<psi>) = Formula.Let p (project \<phi>) (project \<psi>)"
  | "project (Frz p \<phi> \<psi>) = Formula.Frz p (project \<phi>) (project \<psi>)"
  | "project (LetPast p \<phi> \<psi>) = Formula.LetPast p (project \<phi>) (project \<psi>)"
  | "project (LetRec p \<phi> \<psi>) = Formula.LetRec p (project \<phi>) (project \<psi>)"
  | "project (t1 =\<^sub>R t2) = (t1 =\<^sub>F t2)"
  | "project (t1 \<le>\<^sub>R t2) = (t1 \<le>\<^sub>F t2)"
  | "project (t1 <\<^sub>R t2) = (t1 <\<^sub>F t2)"
  | "project (\<not>\<^sub>R \<phi>) = \<not>\<^sub>F (project \<phi>)"
  | "project (\<phi> \<or>\<^sub>R \<psi>) = (project \<phi>) \<or>\<^sub>F (project \<psi>)"
  | "project (\<phi> \<and>\<^sub>R \<psi>) = (project \<phi>) \<and>\<^sub>F (project \<psi>)"
  | "project (\<And>\<^sub>R \<phi>s) = \<And>\<^sub>F (map project \<phi>s)"
  | "project (\<exists>\<^sub>R:t. \<phi>) = \<exists>\<^sub>F:t. (project \<phi>)"
  | "project (Agg y \<omega> b' f \<phi>) = Formula.Agg y \<omega> b' f (project \<phi>)"
  | "project (\<^bold>Y\<^sub>R I \<phi>) = \<^bold>Y I (project \<phi>)"
  | "project (\<^bold>X\<^sub>R I \<phi>) = \<^bold>X I (project \<phi>)"
  | "project (\<^bold>P\<^sub>R I \<phi>) = once I (project \<phi>)"
  | "project (\<^bold>F\<^sub>R I \<phi>) = eventually I (project \<phi>)"
  | "project (\<^bold>H\<^sub>R I \<phi>) = historically I (project \<phi>)"
  | "project (\<^bold>G\<^sub>R I \<phi>) = always I (project \<phi>)"
  | "project (\<phi> \<^bold>S\<^sub>R I \<psi>) = (project \<phi>) \<^bold>S I (project \<psi>)"
  | "project (\<phi> \<^bold>U\<^sub>R I \<psi>) = (project \<phi>) \<^bold>U I (project \<psi>)"
  | "project (\<phi> \<^bold>T\<^sub>R I \<psi>) = (project \<phi>) \<^bold>T I (project \<psi>)"
  | "project (\<phi> \<^bold>R\<^sub>R I \<psi>) = (project \<phi>) \<^bold>R I (project \<psi>)"
  | "project (MatchF I r) = Formula.MatchF I (regex.map_regex project r)"
  | "project (MatchP I r) = Formula.MatchP I (regex.map_regex project r)"
  | "project (TP t) = Formula.TP t"
  | "project (TS t) = Formula.TS t"

text \<open>The embedding recognises @{const once}, @{const Formula.eventually}, @{const historically}
and @{const always}. It avoids formula equality, which would constrain the aggregation type.\<close>

definition is_TT :: "'a Formula.formula \<Rightarrow> bool" where
  "is_TT \<phi> = (case \<phi> of Formula.Eq t1 t2 \<Rightarrow> t1 = Formula.Const (EInt 0) \<and> t2 = Formula.Const (EInt 0) | _ \<Rightarrow> False)"

lemma is_TT_iff[simp]: "is_TT \<phi> \<longleftrightarrow> \<phi> = Formula.TT"
  by (auto simp: is_TT_def Formula.TT_def split: Formula.formula.splits)

definition neg_r :: "'a formula \<Rightarrow> 'a formula" where
  "neg_r \<phi> = (case \<phi> of Once I (Neg \<psi>) \<Rightarrow> Historically I \<psi> | Eventually I (Neg \<psi>) \<Rightarrow> Always I \<psi> | _ \<Rightarrow> Neg \<phi>)"

primrec embed :: "'a Formula.formula \<Rightarrow> 'a formula"
  where "embed (p \<dagger> ts) = p \<dagger>\<^sub>R ts"
  | "embed (Formula.Let p \<phi> \<psi>) = Let p (embed \<phi>) (embed \<psi>)"
  | "embed (Formula.Frz p \<phi> \<psi>) = Frz p (embed \<phi>) (embed \<psi>)"
  | "embed (Formula.LetPast p \<phi> \<psi>) = LetPast p (embed \<phi>) (embed \<psi>)"
  | "embed (Formula.LetRec p \<phi> \<psi>) = LetRec p (embed \<phi>) (embed \<psi>)"
  | "embed (t1 =\<^sub>F t2) = (t1 =\<^sub>R t2)"
  | "embed (t1 \<le>\<^sub>F t2) = (t1 \<le>\<^sub>R t2)"
  | "embed (t1 <\<^sub>F t2) = (t1 <\<^sub>R t2)"
  | "embed (\<not>\<^sub>F \<phi>) = neg_r (embed \<phi>)"
  | "embed (\<phi> \<or>\<^sub>F \<psi>) = (embed \<phi>) \<or>\<^sub>R (embed \<psi>)"
  | "embed (\<phi> \<and>\<^sub>F \<psi>) = (embed \<phi>) \<and>\<^sub>R (embed \<psi>)"
  | "embed (\<And>\<^sub>F \<phi>s) = \<And>\<^sub>R (map embed \<phi>s)"
  | "embed (\<exists>\<^sub>F:t. \<phi>) = \<exists>\<^sub>R:t. (embed \<phi>)"
  | "embed (Formula.Agg y \<omega> b' f \<phi>) = Agg y \<omega> b' f (embed \<phi>)"
  | "embed (\<^bold>Y I \<phi>) = \<^bold>Y\<^sub>R I (embed \<phi>)"
  | "embed (\<^bold>X I \<phi>) = \<^bold>X\<^sub>R I (embed \<phi>)"
  | "embed (\<phi> \<^bold>S I \<psi>) = (if is_TT \<phi> then \<^bold>P\<^sub>R I (embed \<psi>) else (embed \<phi>) \<^bold>S\<^sub>R I (embed \<psi>))"
  | "embed (\<phi> \<^bold>U I \<psi>) = (if is_TT \<phi> then \<^bold>F\<^sub>R I (embed \<psi>) else (embed \<phi>) \<^bold>U\<^sub>R I (embed \<psi>))"
  | "embed (\<phi> \<^bold>T I \<psi>) = (embed \<phi>) \<^bold>T\<^sub>R I (embed \<psi>)"
  | "embed (\<phi> \<^bold>R I \<psi>) = (embed \<phi>) \<^bold>R\<^sub>R I (embed \<psi>)"
  | "embed (Formula.MatchF I r) = MatchF I (regex.map_regex embed r)"
  | "embed (Formula.MatchP I r) = MatchP I (regex.map_regex embed r)"
  | "embed (Formula.TP t) = TP t"
  | "embed (Formula.TS t) = TS t"

lemma project_neg_r[simp]: "project (neg_r \<phi>) = \<not>\<^sub>F (project \<phi>)"
  by (auto simp: neg_r_def historically_def always_def once_def Formula.eventually_def
      split: formula.splits)

lemma project_embed: "project (embed \<phi>) = \<phi>"
  by (induct \<phi>)
    (auto simp: list.map_ident_strong once_def Formula.eventually_def
      regex.map_comp regex.map_ident_strong)

fun fvi :: "nat \<Rightarrow> 't formula \<Rightarrow> nat set" 
  where "fvi b (Pred r ts) = (\<Union>t\<in>set ts. Formula.fvi_trm b t)"
  | "fvi b (Let p \<phi> \<psi>) = fvi b \<psi>"
  | "fvi b (Frz p \<phi> \<psi>) = fvi b \<psi>"
  | "fvi b (LetPast p \<phi> \<psi>) = fvi b \<psi>"
  | "fvi b (LetRec p \<phi> \<psi>) = fvi b \<psi>"
  | "fvi b (Eq t1 t2) = Formula.fvi_trm b t1 \<union> Formula.fvi_trm b t2"
  | "fvi b (Less t1 t2) = Formula.fvi_trm b t1 \<union> Formula.fvi_trm b t2"
  | "fvi b (LessEq t1 t2) = Formula.fvi_trm b t1 \<union> Formula.fvi_trm b t2"
  | "fvi b (Neg \<phi>) = fvi b \<phi>"
  | "fvi b (Or \<phi> \<psi>) = fvi b \<phi> \<union> fvi b \<psi>"
  | "fvi b (And \<phi> \<psi>) = fvi b \<phi> \<union> fvi b \<psi>"
  | "fvi b (Ands \<phi>s) = (let xs = map (fvi b) \<phi>s in \<Union>x\<in>set xs. x)"
  | "fvi b (Exists t \<phi>) = fvi (Suc b) \<phi>"
  | "fvi b (Agg y \<omega> tys f \<phi>) = fvi (b + length tys) \<phi> 
      \<union> Formula.fvi_trm (b + length tys) f \<union> (if b \<le> y then {y - b} else {})"
  | "fvi b (Prev I \<phi>) = fvi b \<phi>"
  | "fvi b (Next I \<phi>) = fvi b \<phi>"
  | "fvi b (\<^bold>P\<^sub>R I \<phi>) = fvi b \<phi>"
  | "fvi b (\<^bold>F\<^sub>R I \<phi>) = fvi b \<phi>"
  | "fvi b (\<^bold>H\<^sub>R I \<phi>) = fvi b \<phi>"
  | "fvi b (\<^bold>G\<^sub>R I \<phi>) = fvi b \<phi>"
  | "fvi b (Since \<phi> I \<psi>) = fvi b \<phi> \<union> fvi b \<psi>"
  | "fvi b (Until \<phi> I \<psi>) = fvi b \<phi> \<union> fvi b \<psi>"
  | "fvi b (Trigger \<phi> I \<psi>) = fvi b \<phi> \<union> fvi b \<psi>"
  | "fvi b (Release \<phi> I \<psi>) = fvi b \<phi> \<union> fvi b \<psi>"
  | "fvi b (MatchF I r) = Regex.fv_regex (fvi b) r"
  | "fvi b (MatchP I r) = Regex.fv_regex (fvi b) r"
  | "fvi b (TP t) = Formula.fvi_trm b t"
  | "fvi b (TS t) = Formula.fvi_trm b t"

lemma finite_fvi[simp]: "finite (fvi b \<phi>)"
  by (induction \<phi> arbitrary: b) simp_all

lemma fvi_plus: "x \<in> fvi (b + c) \<phi> \<longleftrightarrow> x + c \<in> fvi b \<phi>"
proof (induction \<phi> arbitrary: b rule: formula.induct)
  case (Exists \<phi>)
  then show ?case by force
next
  case (Agg y \<omega> tys f \<phi>)
  let ?b' = "length tys"
  have *: "b + c + ?b' = b + ?b' + c" by simp
  from Agg show ?case by (force simp: * fvi_trm_plus)
qed (auto simp add: fvi_trm_plus fv_regex_commute[where g = "\<lambda>x. x + c"])

lemma fvi_Suc: "x \<in> fvi (Suc b) \<phi> \<longleftrightarrow> Suc x \<in> fvi b \<phi>"
  using fvi_plus[where c=1] by simp

lemma fvi_iff_fv: "x \<in> fvi b \<phi> \<longleftrightarrow> x + b \<in> fvi 0 \<phi>"
  using fvi_plus[where b=0 and c=b] by simp_all

definition nfv :: "'t formula \<Rightarrow> nat" where
  "nfv \<phi> = Max (insert 0 (Suc ` fvi 0 \<phi>))"

lemma nfv_simps[simp]:
  "nfv (Let p \<phi> \<psi>) = nfv \<psi>"
  "nfv (Frz p \<phi> \<psi>) = nfv \<psi>"
  "nfv (LetPast p \<phi> \<psi>) = nfv \<psi>"
  "nfv (LetRec p \<phi> \<psi>) = nfv \<psi>"
  "nfv (Neg \<phi>) = nfv \<phi>"
  "nfv (Or \<phi> \<psi>) = max (nfv \<phi>) (nfv \<psi>)"
  "nfv (And \<phi> \<psi>) = max (nfv \<phi>) (nfv \<psi>)"
  "nfv (Prev I \<phi>) = nfv \<phi>"
  "nfv (Next I \<phi>) = nfv \<phi>"
  "nfv (Since \<phi> I \<psi>) = max (nfv \<phi>) (nfv \<psi>)"
  "nfv (Until \<phi> I \<psi>) = max (nfv \<phi>) (nfv \<psi>)"
  "nfv (MatchP I r) = Regex.nfv_regex (fvi 0) r"
  "nfv (MatchF I r) = Regex.nfv_regex (fvi 0) r"
  unfolding nfv_def Regex.nfv_regex_def 
  by (simp_all add: image_Un Max_Un[symmetric])

lemma fv_project: "FV (project \<phi>) = fvi 0 \<phi>"
proof (induct \<phi>)
next
  case (Exists t \<phi>)
  thus ?case
    by (auto simp: fvi_Suc Formula.fvi_Suc)
next
  case (Agg y \<omega> b' f \<phi>)
  have "x \<in> Formula.fvi (length b') (project \<phi>) \<longleftrightarrow> x \<in> fvi (length b') \<phi>" for x
    using Agg by (simp add: Formula.fvi_iff_fv[of x] fvi_iff_fv[of x])
  hence "Formula.fvi (length b') (project \<phi>) = fvi (length b') \<phi>"
    by blast
  then show ?case
    by auto
next
  case (MatchP I r)
  thus ?case
    by (induct r; clarsimp)
next
  case (MatchF I r)
  thus ?case
    by (induct r; clarsimp)
qed auto

lemma nfv_project: "Formula.nfv (project \<phi>) = nfv \<phi>"
  by (simp add: nfv_def Formula.nfv_def fv_project)

lemma fvi_embed[simp]: "fvi 0 (embed \<phi>) = FV \<phi>"
  by (simp flip: fv_project add: project_embed)

lemma nfv_embed[simp]: "nfv (embed \<phi>) = Formula.nfv \<phi>"
  by (simp add: nfv_def Formula.nfv_def)

fun sat :: "Formula.trace \<Rightarrow> (Formula.name \<times> nat \<rightharpoonup> Formula.env \<Rightarrow> nat \<Rightarrow> bool) 
  \<Rightarrow> Formula.env \<Rightarrow> nat \<Rightarrow> ty formula \<Rightarrow> bool" 
  where "sat \<sigma> V v i (Pred r ts) = (case V (r, length ts) of
       None \<Rightarrow> (r, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> i
     | Some X \<Rightarrow> X (map (Formula.eval_trm v) ts) i)"
  | "sat \<sigma> V v i (Let p \<phi> \<psi>) = sat \<sigma> (V((p, nfv \<phi>) \<mapsto> \<lambda>w j. sat \<sigma> V w j \<phi>)) v i \<psi>"
  | "sat \<sigma> V v i (Frz p \<phi> \<psi>) = sat \<sigma> (V((p, nfv \<phi>) \<mapsto> \<lambda>w j. sat \<sigma> V w i \<phi>)) v i \<psi>"
  | "sat \<sigma> V v i (LetPast p \<phi> \<psi>) =
      (let pn = (p, nfv \<phi>) in
      sat \<sigma> (V(pn \<mapsto> letpast_sat (\<lambda>X u k. sat \<sigma> (V(pn \<mapsto> X)) u k \<phi>))) v i \<psi>)"
  | "sat \<sigma> V v i (LetRec p \<phi> \<psi>) =
      (let pn = (p, nfv \<phi>) in
      sat \<sigma> (V(pn \<mapsto> letrec_sat (nfv \<phi>) (\<lambda>X u k. sat \<sigma> (V(pn \<mapsto> X)) u k \<phi>))) v i \<psi>)"
  | "sat \<sigma> V v i (Eq t1 t2) = (Formula.eval_trm v t1 = Formula.eval_trm v t2)"
  | "sat \<sigma> V v i (Less t1 t2) = (Formula.eval_trm v t1 < Formula.eval_trm v t2)"
  | "sat \<sigma> V v i (LessEq t1 t2) = (Formula.eval_trm v t1 \<le> Formula.eval_trm v t2)"
  | "sat \<sigma> V v i (Neg \<phi>) = (\<not> sat \<sigma> V v i \<phi>)"
  | "sat \<sigma> V v i (Or \<phi> \<psi>) = (sat \<sigma> V v i \<phi> \<or> sat \<sigma> V v i \<psi>)"
  | "sat \<sigma> V v i (And \<phi> \<psi>) = (sat \<sigma> V v i \<phi> \<and> sat \<sigma> V v i \<psi>)"
  | "sat \<sigma> V v i (Ands l) = (\<forall>\<phi> \<in> set l. sat \<sigma> V v i \<phi>)"
  | "sat \<sigma> V v i (Exists t \<phi>) = (\<exists>z. sat \<sigma> V (z # v) i \<phi>)"
  | "sat \<sigma> V v i (Agg y \<omega> tys f \<phi>) =
      (let M = {(x, ecard Zs) | x Zs. Zs = {zs. length zs = length tys \<and> sat \<sigma> V (zs @ v) i \<phi> \<and> Formula.eval_trm (zs @ v) f = x} \<and> Zs \<noteq> {}}
      in (M = {} \<longrightarrow> fvi 0 \<phi> \<subseteq> {0..<length tys}) \<and> v ! y = eval_agg_op \<omega> M)"
  | "sat \<sigma> V v i (Prev I \<phi>) = (case i of 0 \<Rightarrow> False | Suc j \<Rightarrow> mem I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<and> sat \<sigma> V v j \<phi>)"
  | "sat \<sigma> V v i (Next I \<phi>) = (mem I ((\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i)) \<and> sat \<sigma> V v (Suc i) \<phi>)"
  | "sat \<sigma> V v i (Once I \<phi>) = (\<exists>j\<le>i. mem I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<and> sat \<sigma> V v j \<phi>)"
  | "sat \<sigma> V v i (Eventually I \<phi>) = (\<exists>j\<ge>i. mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) \<and> sat \<sigma> V v j \<phi>)"
  | "sat \<sigma> V v i (Historically I \<phi>) = (\<forall>j\<le>i. mem I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<longrightarrow> sat \<sigma> V v j \<phi>)"
  | "sat \<sigma> V v i (Always I \<phi>) = (\<forall>j\<ge>i. mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) \<longrightarrow> sat \<sigma> V v j \<phi>)"
  | "sat \<sigma> V v i (Since \<phi> I \<psi>) = (\<exists>j\<le>i. mem I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<and> sat \<sigma> V v j \<psi> \<and> (\<forall>k \<in> {j <.. i}. sat \<sigma> V v k \<phi>))"
  | "sat \<sigma> V v i (Until \<phi> I \<psi>) = (\<exists>j\<ge>i. mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) \<and> sat \<sigma> V v j \<psi> \<and> (\<forall>k \<in> {i ..< j}. sat \<sigma> V v k \<phi>))"
  | "sat \<sigma> V v i (Trigger \<phi> I \<psi>) = (\<forall>j\<le>i. (mem I (\<tau> \<sigma> i - \<tau> \<sigma> j)) \<longrightarrow> (sat \<sigma> V v j \<psi> \<or> (\<exists>k \<in> {j <.. i}. sat \<sigma> V v k \<phi>)))"
  | "sat \<sigma> V v i (Release \<phi> I \<psi>) = (\<forall>j\<ge>i. (mem I (\<tau> \<sigma> j - \<tau> \<sigma> i)) \<longrightarrow> (sat \<sigma> V v j \<psi> \<or> (\<exists>k \<in> {i ..< j}. sat \<sigma> V v k \<phi>)))"
  | "sat \<sigma> V v i (MatchP I r) = (\<exists>j\<le>i. mem I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<and> Regex.match (sat \<sigma> V v) r j i)"
  | "sat \<sigma> V v i (MatchF I r) = (\<exists>j\<ge>i. mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) \<and> Regex.match (sat \<sigma> V v) r i j)"
  | "sat \<sigma> V v i (TP t) = (Formula.eval_trm v t = EInt (integer_of_nat i))"
  | "sat \<sigma> V v i (TS t) = (Formula.eval_trm v t = EInt (integer_of_nat (\<tau> \<sigma> i)))"

lemma sat_project: "\<langle>\<sigma>, V, v, i\<rangle> \<Turnstile> project \<phi> \<longleftrightarrow> sat \<sigma> V v i \<phi>"
proof (induct \<phi> arbitrary: \<sigma> V v i)
next
  case (MatchP I r)
  have "Regex.match (Formula.sat \<sigma> V v) (regex.map_regex project r) = Regex.match (sat \<sigma> V v) r"
    unfolding match_map_regex by (rule match_cong[OF refl]) (simp add: MatchP)
  then show ?case
    by simp
next
  case (MatchF I r)
  have "Regex.match (Formula.sat \<sigma> V v) (regex.map_regex project r) = Regex.match (sat \<sigma> V v) r"
    unfolding match_map_regex by (rule match_cong[OF refl]) (simp add: MatchF)
  then show ?case
    by simp
qed (auto simp: fv_project nfv_project 
    simp del: fun_upd_apply 
    split: nat.splits)

lemma sat_embed: "sat \<sigma> V v i (embed \<phi>) \<longleftrightarrow> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile> \<phi>"
  by (simp flip: sat_project add: project_embed)


subsection \<open>Rewriting function\<close>

abbreviation "fvi_r b r \<equiv> Formula.fvi b (project r)"

subsubsection \<open>Shifting of variables\<close>

fun shiftTI :: "nat \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm" 
  where "shiftTI k (Formula.Var i) = (if i < k then Formula.Var i
                                               else Formula.Var (i + 1))"
  | "shiftTI k (Formula.Plus t u) = Formula.Plus (shiftTI k t) (shiftTI k u)"
  | "shiftTI k (Formula.Minus t u) = Formula.Minus (shiftTI k t) (shiftTI k u)"
  | "shiftTI k (Formula.UMinus t) = Formula.UMinus (shiftTI k t)"
  | "shiftTI k (Formula.Mult t u) = Formula.Mult (shiftTI k t) (shiftTI k u)"
  | "shiftTI k (Formula.Div t u) = Formula.Div (shiftTI k t) (shiftTI k u)"
  | "shiftTI k (Formula.Mod t u) = Formula.Mod (shiftTI k t) (shiftTI k u)"
  | "shiftTI k (Formula.F2i t) = Formula.F2i (shiftTI k t)"
  | "shiftTI k (Formula.I2f t) = Formula.I2f (shiftTI k t)"
  | "shiftTI k (Formula.Const n) = (Formula.Const n)"

lemma eval_trm_shiftTI: "length xs = b \<Longrightarrow>
  Formula.eval_trm (xs @ z # v) (shiftTI b t) = Formula.eval_trm (xs @ v) t"
  by (induct b t rule: shiftTI.induct) (auto simp: nth_append split: trm.splits)

lemma shift_fv_in_t: "x+1 \<in> Formula.fvi_trm b (shiftTI b t) \<longleftrightarrow> x  \<in> Formula.fvi_trm b t"
   by (induction t;auto)

primrec shiftI :: "nat \<Rightarrow> 'a Formula.formula \<Rightarrow> 'a Formula.formula" 
  where "shiftI k (Formula.Pred r ts) = Formula.Pred r (map (shiftTI k) ts)"
  | "shiftI k (Formula.Exists t a) = Formula.Exists t (shiftI (Suc k) a)"
  | "shiftI k (Formula.Let nm a b) = Formula.Let nm a (shiftI k b)"
  | "shiftI k (Formula.Frz nm a b) = Formula.Frz nm a (shiftI k b)"
  | "shiftI k (Formula.LetPast nm a b) = Formula.LetPast nm a (shiftI k b)"
  | "shiftI k (Formula.LetRec nm a b) = Formula.LetRec nm a (shiftI k b)"
  | "shiftI k (Formula.Eq t1 t2) = Formula.Eq (shiftTI k t1) (shiftTI k t2)"
  | "shiftI k (Formula.Less t1 t2) =  Formula.Less (shiftTI k t1) (shiftTI k t2)"
  | "shiftI k (Formula.LessEq t1 t2) = Formula.LessEq (shiftTI k t1) (shiftTI k t2)"
  | "shiftI k (Formula.Neg a) = Formula.Neg (shiftI k a)"
  | "shiftI k (Formula.Or a b) = Formula.Or (shiftI k a) (shiftI k b)"
  | "shiftI k (Formula.And a b) = Formula.And (shiftI k a) (shiftI k b)"
  | "shiftI k (Formula.Ands as) = Formula.Ands (map (shiftI k) as)"
  | "shiftI k (Formula.Agg y op b t a) = Formula.Agg (if y < k then y else y + 1)
                                              op b (shiftTI (k + length b) t) (shiftI (k + length b) a)"
  | "shiftI k (Formula.Prev \<I> a) = Formula.Prev \<I> (shiftI k a)"
  | "shiftI k (Formula.Next \<I> a) = Formula.Next \<I> (shiftI k a)"
  | "shiftI k (Formula.Since a1 \<I> a2) = Formula.Since (shiftI k a1) \<I> (shiftI k a2)"
  | "shiftI k (Formula.Until a1 \<I> a2) = Formula.Until (shiftI k a1) \<I> (shiftI k a2)"
  | "shiftI k (Formula.Trigger a1 \<I> a2) = Formula.Trigger (shiftI k a1) \<I> (shiftI k a2)"
  | "shiftI k (Formula.Release a1 \<I> a2) = Formula.Release (shiftI k a1) \<I> (shiftI k a2)"
  | "shiftI k (Formula.MatchF \<I> r) = Formula.MatchF \<I> (Regex.map_regex (shiftI k) r)"
  | "shiftI k (Formula.MatchP \<I> r) = Formula.MatchP \<I> (Regex.map_regex (shiftI k) r)"
  | "shiftI k (Formula.TP t) = Formula.TP (shiftTI k t)"
  | "shiftI k (Formula.TS t) = Formula.TS (shiftTI k t)"

abbreviation shift :: "'a Formula.formula \<Rightarrow> 'a Formula.formula" 
  where "shift \<equiv> shiftI 0"

lemma fvi_trm_shift: "b'\<le>b \<Longrightarrow> Formula.fvi_trm b t = Formula.fvi_trm (Suc b) (Rewriting.shiftTI b' t)"  
  by (induction t;auto)

lemma fvi_shift: "b' \<le> b \<Longrightarrow> Formula.fvi b \<phi> = Formula.fvi (Suc b) (Rewriting.shiftI b' \<phi>)"
proof(induction \<phi> arbitrary: b b')
  case (Agg x1 x2 x3 x4 \<phi>)
  then have le:"b' + length x3 \<le> b + length x3" by simp
  from Agg show ?case by(simp add:Agg(1)[OF le] fvi_trm_shift[OF le])
next
  case (MatchF I r)
  then show ?case by (induction r;auto)
next
  case (MatchP I r)
  then show ?case by (induction r;auto)
qed  (auto simp add: fvi_trm_shift)

primrec shiftI_r :: "nat \<Rightarrow> 'a formula \<Rightarrow> 'a formula" 
  where "shiftI_r k (Pred r ts) = Pred r (map (shiftTI k) ts)"
  | "shiftI_r k (Exists t a) = Exists t (shiftI_r (Suc k) a)"
  | "shiftI_r k (Let nm a b) = Let nm a (shiftI_r k b)"
  | "shiftI_r k (Frz nm a b) = Frz nm a (shiftI_r k b)"
  | "shiftI_r k (LetPast nm a b) = LetPast nm a (shiftI_r k b)"
  | "shiftI_r k (LetRec nm a b) = LetRec nm a (shiftI_r k b)"
  | "shiftI_r k (Eq t1 t2) = Eq (shiftTI k t1) (shiftTI k t2)"
  | "shiftI_r k (Less t1 t2) =  Less (shiftTI k t1) (shiftTI k t2)"
  | "shiftI_r k (LessEq t1 t2) = LessEq (shiftTI k t1) (shiftTI k t2)"
  | "shiftI_r k (Neg a) = Neg (shiftI_r k a)"
  | "shiftI_r k (Or a b) = Or (shiftI_r k a) (shiftI_r k b)"
  | "shiftI_r k (And a b) = And (shiftI_r k a) (shiftI_r k b)"
  | "shiftI_r k (Ands as) = Ands (map (shiftI_r k) as)"
  | "shiftI_r k (Agg y op b t a) = Agg (if y < k then y else y + 1)
                                              op b (shiftTI (k + length b) t) (shiftI_r (k + length b) a)"
  | "shiftI_r k (Prev \<I> a) = Prev \<I> (shiftI_r k a)"
  | "shiftI_r k (Next \<I> a) = Next \<I> (shiftI_r k a)"
  | "shiftI_r k (Since a1 \<I> a2) = Since (shiftI_r k a1) \<I> (shiftI_r k a2)"
  | "shiftI_r k (Until a1 \<I> a2) = Until (shiftI_r k a1) \<I> (shiftI_r k a2)"
  | "shiftI_r k (Release a1 \<I> a2) = Release (shiftI_r k a1) \<I> (shiftI_r k a2)"
  | "shiftI_r k (Trigger a1 \<I> a2) = Trigger (shiftI_r k a1) \<I> (shiftI_r k a2)"
  | "shiftI_r k (Eventually \<I> a2) = Eventually \<I> (shiftI_r k a2)"
  | "shiftI_r k (Once \<I> a2) = Once \<I> (shiftI_r k a2)"
  | "shiftI_r k (Historically \<I> a2) = Historically \<I> (shiftI_r k a2)"
  | "shiftI_r k (Always \<I> a2) = Always \<I> (shiftI_r k a2)"
  | "shiftI_r k (MatchF \<I> r) = MatchF \<I> (Regex.map_regex (shiftI_r k) r)"
  | "shiftI_r k (MatchP \<I> r) = MatchP \<I> (Regex.map_regex (shiftI_r k) r)"
  | "shiftI_r k (TP t) = TP (shiftTI k t)"
  | "shiftI_r k (TS t) = TS (shiftTI k t)"

lemma project_shift: "project (shiftI_r b \<alpha>) = shiftI b (project \<alpha>)"
proof(induct \<alpha> arbitrary: b)
next
  case (MatchF I r)
  then show ?case 
    by (induction r) auto
next
  case (MatchP I r)
  then show ?case 
    by (induction r) auto
qed (auto simp: Formula.TT_def once_def always_def
    eventually_def historically_def)

lemma no_shift_t:  "b' \<le> x3 \<Longrightarrow> Formula.fvi_trm b' (shiftTI (b + x3) t) 
  \<subseteq> {0..<x3-b'} \<longleftrightarrow> Formula.fvi_trm b' t \<subseteq> {0..<x3-b'}"
  by (induction t; auto)

lemma no_shift:  "b' \<le> x3 \<Longrightarrow> Formula.fvi b' (shiftI (b + x3) \<phi>) \<subseteq> {0..<x3-b'} \<longleftrightarrow> Formula.fvi b' \<phi> \<subseteq> {0..<x3-b'}"
proof(induction \<phi> arbitrary: b' x3)
  case (Ands x)
  then show ?case
    by fastforce
next
  case (Pred r ts)
  thm no_shift_t[OF Pred(1)]
  then have helper: "((\<Union>a\<in>set ts. Formula.fvi_trm b' (shiftTI (b + x3) a)) \<subseteq> {0..<x3 - b'}) =
                     (\<Union> (Formula.fvi_trm b' ` set ts) \<subseteq> {0..<x3 - b'})" using no_shift_t[OF Pred(1)] by (auto;simp)
  from Pred helper show ?case by auto
next
  case (Exists \<phi>)
  from Exists(2) have suc_lemma: "Suc b' \<le> Suc x3" by simp
  from Exists(1)[OF suc_lemma] show ?case by simp
next
  case (Agg xy op bb' t \<phi>)
  define bb where [simp]: "bb = length bb'"
  from Agg(2) have plusbb: "b' + bb \<le> x3+bb" by simp
  from Agg(1)[OF plusbb] have helper1: "(Formula.fvi (b' + bb) (shiftI (b + (x3 + bb)) \<phi>)) \<subseteq> {0..<x3 - b'} =
                 ((Formula.fvi (b' + bb) \<phi>)  \<subseteq> {0..<x3 - b'})" by simp


  from no_shift_t[OF plusbb] have helper2: "(Formula.fvi_trm (b' + bb) (shiftTI (b + (x3 + bb)) t) \<subseteq> {0..<x3 - b'}) =
                                            (Formula.fvi_trm (b' + bb) t \<subseteq> {0..<x3 - b'}) " by simp

  from plusbb have helper3: "((if b' \<le> (if xy < b + x3 then xy else xy + 1) then {(if xy < b + x3 then xy else xy + 1) - b'} else {}) \<subseteq> {0..<x3 - b'}) =
                 ((if b' \<le> xy then {xy - b'} else {}) \<subseteq> {0..<x3 - b'})" by auto

  have helper: "(Formula.fvi (b' + bb) (shiftI (b + (x3 + bb)) \<phi>) \<union>
                Formula.fvi_trm (b' + bb) (shiftTI (b + (x3 + bb)) t) \<union>
                (if b' \<le> (if xy < b + x3 then xy else xy + 1) then {(if xy < b + x3 then xy else xy + 1) - b'} else {}) \<subseteq> {0..<x3 - b'}) =
                (Formula.fvi (b' + bb) \<phi> \<union>
                Formula.fvi_trm (b' + bb) t \<union>
                (if b' \<le> xy then {xy - b'} else {}) \<subseteq> {0..<x3 - b'})" 
    by (simp add: helper1 helper2 helper3 del:bb_def)
  have assoc: "b + x3 + bb = b + (x3 + bb)" by simp
  show ?case 
    by (simp only: shiftI.simps Formula.fvi.simps 
        helper assoc flip:bb_def)
next
  case (MatchF I r)
  then show ?case 
    by (induction r) auto
next
  case (MatchP I r)
  then show ?case 
    by (induction r) auto
qed (auto simp: no_shift_t)

lemma sat_shift: "length xs = b 
  \<Longrightarrow> Formula.sat \<sigma> V (xs @ z # v) i (shiftI b \<phi>) 
  \<longleftrightarrow> Formula.sat \<sigma> V (xs@v) i \<phi>"
proof(induction \<phi> arbitrary: V i xs b)
  case pred: (Pred r ts)
  then have map_lemma: "map (Formula.eval_trm (xs @ z # v) \<circ> shiftTI (length xs)) ts
             = map (Formula.eval_trm (xs @ v)) ts" by (auto simp:eval_trm_shiftTI)
  from pred show ?case by (auto split:option.splits simp:map_lemma)
  case (Exists \<phi>)
  then show ?case using Exists.IH[where xs= "_ # xs" and b="Suc b"] by (auto)
next
  case (Agg x1 x2 x3' x4 \<phi>)
  define x3 where [simp]:"x3 = length x3'"
  have rw11: "Formula.sat \<sigma> V (zs @ xs @ z # v) i (shiftI (b + x3) \<phi>) \<longleftrightarrow>
    Formula.sat \<sigma> V (zs @ xs @ v) i \<phi>" if "length zs = x3" for zs
    using Agg(1)[of "zs @ xs"] Agg(2) that
    by simp
  have rw12:
    "Formula.eval_trm (zs @ xs @ z # v) (shiftTI (b + x3) x4) =
    Formula.eval_trm (zs @ xs @ v) x4" if "length zs = x3" for zs
    using eval_trm_shiftTI[of "zs @ xs"] Agg(2) that
    by simp
  have rw1: "\<And>x. {zs. length zs = x3 \<and>
      Formula.sat \<sigma> V (zs @ xs @ z # v) i (shiftI (b + x3) \<phi>) \<and>
      Formula.eval_trm (zs @ xs @ z # v) (shiftTI (b + x3) x4) = x} =
    {zs. length zs = x3 \<and>
      Formula.sat \<sigma> V (zs @ xs @ v) i \<phi> \<and> Formula.eval_trm (zs @ xs @ v) x4 = x}"
    using rw11 rw12 by auto
  have rw2: "fv (shiftI (b + x3) \<phi>) \<subseteq> {0..<x3} \<longleftrightarrow> fv \<phi> \<subseteq> {0..<x3}" 
    using no_shift[of 0 x3 b \<phi>] by (simp del: x3_def)
  show ?case
    using Agg(2)
    by (auto simp add: rw1 rw2 nth_append simp flip:x3_def)
next
  case (Prev x1 \<phi>)
  then show ?case by (auto split:nat.splits)
next
  case (MatchF I r)
  have rw: "Regex.match (Formula.sat \<sigma> V (xs @ z # v)) (regex.map_regex (shiftI b) r) =
    Regex.match (Formula.sat \<sigma> V (xs @ v)) r"
    by (rule match_map_regex_cong) (simp add: MatchF)
  show ?case
    using MatchF
    by (simp add: rw)
next
  case (MatchP I r)
  have rw: "\<And>j. Regex.match (Formula.sat \<sigma> V (xs @ z # v)) (regex.map_regex (shiftI b) r) =
    Regex.match (Formula.sat \<sigma> V (xs @ v)) r"
    by (rule match_map_regex_cong) (simp add: MatchP)
  show ?case
    by (simp add: rw)
qed (auto simp: eval_trm_shiftTI)

subsubsection \<open>Initial interval\<close>

text \<open>For @{text "I = [a, b]"}, @{text "init_ivl I = [0, b]"}.\<close>

lift_definition init_ivl :: "\<I> \<Rightarrow> \<I>" is "\<lambda>(_,r,n). ((\<lambda>k. True),r,n)" 
  using zero_enat_def upclosed_def by auto

lemma left_init_ivl[simp]: "memL (init_ivl I) n"
  by (transfer fixing: n) (auto split: prod.splits)

lemma right_init_ivl[simp]: "memR (init_ivl I) = memR I" 
  by (transfer; auto)+

text \<open>The distances of @{term I} other than 0. There is no empty interval: if @{term I} contains
only 0, which is the case iff @{term "\<not> memR I 1"}, the result is @{term I}.\<close>

lift_definition positive :: "\<I> \<Rightarrow> \<I>" is
  "\<lambda>(l, r, b). (\<lambda>n. l n \<and> (r 1 \<longrightarrow> 0 < n), r, b)"
proof (clarsimp, intro conjI)
  fix l r :: "nat \<Rightarrow> bool" and m
  assume l: "upclosed l" "l m" and "r m"
  then show "\<exists>m. l m \<and> (r (Suc 0) \<longrightarrow> 0 < m) \<and> r m"
    by (cases m) (auto simp: upclosed_def)
  show "upclosed (\<lambda>n. l n \<and> (r (Suc 0) \<longrightarrow> 0 < n))"
    using l by (auto simp: upclosed_def)
qed

lemma positive_simps[simp]:
  "memL (positive I) n \<longleftrightarrow> memL I n \<and> (memR I 1 \<longrightarrow> 0 < n)"
  "memR (positive I) = memR I"
  "bounded (positive I) = bounded I"
  by (transfer; auto)+

text \<open>@{text "longer J I"}: the interval @{term J} reaches clearly further than @{term I}, namely to the
first of the distances 0, 1, 3, 7, \<open>\<dots>\<close> that is beyond @{term I}. An interval only offers a test for its
upper bound, and these few steps find a distance beyond it.\<close>

function beyond :: "\<I> \<Rightarrow> nat \<Rightarrow> nat" where
  "beyond I n = (if bounded I \<and> memR I n then beyond I (Suc (2 * n)) else n)"
  by pat_completeness auto

termination
proof (relation "measure (\<lambda>(I, n). (LEAST m. \<not> memR I m) - n)")
  fix I n
  assume I: "bounded I \<and> memR I n"
  then have "\<exists>m. \<not> memR I m"
    by (simp add: bounded_memR)
  then have "\<not> memR I (LEAST m. \<not> memR I m)"
    by (rule LeastI_ex)
  with I have "n < (LEAST m. \<not> memR I m)"
    by (meson memR_antimono not_le)
  then show "((I, Suc (2 * n)), (I, n)) \<in> measure (\<lambda>(I, n). (LEAST m. \<not> memR I m) - n)"
    by simp
qed simp

declare beyond.simps[simp del]

definition longer :: "\<I> \<Rightarrow> \<I> \<Rightarrow> bool" where
  "longer J I = (bounded I \<and> memR J (beyond I 0))"

lemma mem_of_init: "mem I j \<Longrightarrow>  \<forall>k\<le>j. mem (init_ivl I) k"
proof(induction j)
  case 0
  then show ?case by simp
next
  case (Suc j)
  then show ?case 
    by (metis left_init_ivl memR_antimono right_init_ivl)
qed

lemma nat_less_mem_of_init: "\<And>i j. k \<in> {i..j} \<and> k' \<in>{i..j} 
  \<Longrightarrow> mem I (\<tau> \<sigma> j - \<tau> \<sigma> i) 
  \<Longrightarrow>  mem (init_ivl I) (\<tau> \<sigma> k - \<tau> \<sigma> k')"
proof -
  have diff_le_range: "x - y \<le> b - a" if "x \<in> {a..b} \<and> y \<in> {a..b}" for x y a b :: nat
  proof (cases "a \<le> b")
    case True
    then show ?thesis using that diff_le_mono2 by auto
  next
    case False
    then show ?thesis using that by auto
  qed
  fix i j :: nat 
  assume A:"k \<in> {i..j} \<and> k' \<in>{i..j}" "mem I (\<tau> \<sigma> j - \<tau> \<sigma> i)"
  then have "(\<tau> \<sigma> k - \<tau> \<sigma> k') \<le> (\<tau> \<sigma> j - \<tau> \<sigma> i)" 
    using diff_le_range by auto
  then show " mem (init_ivl I) (\<tau> \<sigma> k - \<tau> \<sigma> k')" 
    using A(2) mem_of_init by blast
qed

subsubsection \<open>Termination measure\<close>

datatype argpos = Same | Swapped

fun size_argpos :: "argpos \<Rightarrow> nat"
  where "size_argpos Same = 1"
  | "size_argpos Swapped = 0"

primrec my_size_regex :: "('a \<Rightarrow> nat) \<Rightarrow> 'a Regex.regex \<Rightarrow> nat" 
  where "my_size_regex fun (Regex.Skip n) = 0"
  | "my_size_regex fun (Regex.Test \<phi>) = fun \<phi>"
  | "my_size_regex fun (Regex.Plus r s) = my_size_regex fun r + my_size_regex fun s"
  | "my_size_regex fun (Regex.Times r s) = my_size_regex fun r + my_size_regex fun s"
  | "my_size_regex fun (Regex.Star r) = my_size_regex fun r"

lemma my_size_regex_cong[fundef_cong]: "r = r' 
  \<Longrightarrow> (\<And>z. z \<in> Regex.atms r \<Longrightarrow> fun z = fun' z) 
  \<Longrightarrow> my_size_regex fun r = my_size_regex fun' r'"
  by (induct r arbitrary: r') auto

fun my_size_list :: "('a \<Rightarrow> nat) \<Rightarrow> 'a list \<Rightarrow> nat" 
  where "my_size_list fun (f#fs) = fun f + my_size_list fun fs"
  | "my_size_list fun [] = 0"

lemma my_size_list_cong[fundef_cong]:
  "fs = fs' \<Longrightarrow> (\<And>z. z \<in> set fs \<Longrightarrow> fun z = fun' z) 
  \<Longrightarrow> my_size_list fun fs = my_size_list fun' fs'"
  by (induct fs arbitrary: fs') auto

text \<open>A size that counts only formula constructors, so that shifting preserves it. A since or until
counts three times, because its rewriting visits @{text "NEXT \<phi> \<and> \<psi>"} or
@{text "PREVIOUS \<phi> \<and> \<psi>"} for its operands @{text \<phi>} and @{text \<psi>}.\<close>

fun my_size :: "'a formula \<Rightarrow> nat" where
  "my_size (Pred r ts) = 1"
| "my_size (Let p \<phi> \<psi>) = 1 + my_size \<phi> + my_size \<psi>"
| "my_size (Frz p \<phi> \<psi>) = 1 + my_size \<phi> + my_size \<psi>"
| "my_size (LetPast p \<phi> \<psi>) = 1 + my_size \<phi> + my_size \<psi>"
| "my_size (LetRec p \<phi> \<psi>) = 1 + my_size \<phi> + my_size \<psi>"
| "my_size  (Eq t1 t2) = 1"
| "my_size (Less t1 t2) = 1"
| "my_size (LessEq t1 t2) = 1"
| "my_size (Or \<phi> \<psi>) =  1 + (my_size \<phi>) + (my_size \<psi>)"
| "my_size (And \<phi> \<psi>) = 1 + (my_size \<phi>) + (my_size \<psi>)"
| "my_size (Ands \<phi>s) = 1+ my_size_list my_size \<phi>s"
| "my_size (Exists t \<phi>) = 1 + my_size \<phi>"
| "my_size (Agg y \<omega> b' f \<phi>) = 1 + (my_size \<phi>)"
| "my_size (Prev I \<phi>) = 1+ my_size \<phi>"
| "my_size (Next I \<phi>) = 1+ my_size \<phi>"
| "my_size (Since \<phi> I \<psi>) = 3 + my_size \<phi> + my_size \<psi>"
| "my_size (Until \<phi> I \<psi>) = 3 + my_size \<phi> + my_size \<psi>"
| "my_size (Release \<phi> I \<psi>) = 1+ (my_size \<phi>) + (my_size \<psi>)"
| "my_size (Trigger \<phi> I \<psi>) =  1+ (my_size \<phi>) + (my_size \<psi>)"
| "my_size (MatchF I r) = 1 + (my_size_regex my_size r)"
| "my_size (MatchP I r) = 1 + (my_size_regex my_size r)"
| "my_size (Neg \<alpha>) = 1 + my_size \<alpha>"
| "my_size (Eventually I \<alpha>) = 1 + my_size \<alpha>"
| "my_size (Once I \<alpha>) =1 + my_size \<alpha>"
| "my_size (Always I \<alpha>) =1 + my_size \<alpha>"
| "my_size (Historically I \<alpha>) = 1 + my_size \<alpha>"
| "my_size (TP t) = 1"
| "my_size (TS t) = 1"

lemma ands_size: "my_size (Ands rs) > my_size_list my_size rs" 
  by simp

lemma shift_size: "my_size (shiftI_r b \<alpha>) = my_size \<alpha>"
proof(induction \<alpha> arbitrary: b)
next
  case (Ands x)
  then show ?case 
    by (induction x) auto
next
  case (MatchF I r)
  then show ?case
    by (induction r) auto
next
  case (MatchP I r)
  then show ?case 
    by (induction r) auto
qed auto

lemma not_zero: "my_size \<alpha> > 0" 
  by (induction \<alpha>) auto

lemma not_swapped: "t \<noteq> Swapped \<Longrightarrow> t = Same" 
  by (induction t) auto

declare regex.map_cong[fundef_cong]

lemma my_size_list_estimation[termination_simp]: 
  "x \<in> set xs \<Longrightarrow> y < f x \<Longrightarrow> y < my_size_list f xs"
  by (induct xs) auto

lemma my_size_list_estimation'[termination_simp]: 
  "x \<in> set xs \<Longrightarrow> y \<le> f x \<Longrightarrow> y \<le> my_size_list f xs"
  by (induct xs) auto

lemma my_size_regex_estimation[termination_simp]: 
  "x \<in> regex.atms r \<Longrightarrow> y < f x \<Longrightarrow> y < my_size_regex f r"
  by (induct r) auto

lemma my_size_regex_estimation'[termination_simp]: 
  "x \<in> regex.atms r \<Longrightarrow> y \<le> f x \<Longrightarrow> y \<le> my_size_regex f r"
  by (induct r) auto

subsubsection \<open>Fresh predicates for frozen snapshots\<close>

text \<open>Instead of copying a conjunct under an opposite temporal operator, which may delay the
monitor, some rules freeze it at the current time point into a fresh predicate.\<close>

text \<open>Unlike @{const Formula.contains_pred}, @{text preds} is syntactic: it also counts the
definitions of unused bound predicates.\<close>

fun preds :: "'t Formula.formula \<Rightarrow> (Formula.name \<times> nat) set" where
  "preds (Formula.Pred e ts) = {(e, length ts)}"
| "preds (Formula.Let p \<phi> \<psi>) = preds \<phi> \<union> (preds \<psi> - {(p, Formula.nfv \<phi>)})"
| "preds (Formula.Frz p \<phi> \<psi>) = preds \<phi> \<union> (preds \<psi> - {(p, Formula.nfv \<phi>)})"
| "preds (Formula.LetPast p \<phi> \<psi>) = (preds \<phi> \<union> preds \<psi>) - {(p, Formula.nfv \<phi>)}"
| "preds (Formula.LetRec p \<phi> \<psi>) = (preds \<phi> \<union> preds \<psi>) - {(p, Formula.nfv \<phi>)}"
| "preds (Formula.Eq t1 t2) = {}"
| "preds (Formula.Less t1 t2) = {}"
| "preds (Formula.LessEq t1 t2) = {}"
| "preds (Formula.Neg \<phi>) = preds \<phi>"
| "preds (Formula.Or \<phi> \<psi>) = preds \<phi> \<union> preds \<psi>"
| "preds (Formula.And \<phi> \<psi>) = preds \<phi> \<union> preds \<psi>"
| "preds (Formula.Ands \<phi>s) = (\<Union>\<phi>\<in>set \<phi>s. preds \<phi>)"
| "preds (Formula.Exists t \<phi>) = preds \<phi>"
| "preds (Formula.Agg y \<omega> tys f \<phi>) = preds \<phi>"
| "preds (Formula.Prev I \<phi>) = preds \<phi>"
| "preds (Formula.Next I \<phi>) = preds \<phi>"
| "preds (Formula.Since \<phi> I \<psi>) = preds \<phi> \<union> preds \<psi>"
| "preds (Formula.Until \<phi> I \<psi>) = preds \<phi> \<union> preds \<psi>"
| "preds (Formula.Trigger \<phi> I \<psi>) = preds \<phi> \<union> preds \<psi>"
| "preds (Formula.Release \<phi> I \<psi>) = preds \<phi> \<union> preds \<psi>"
| "preds (Formula.MatchF I r) = Regex.fv_regex preds r"
| "preds (Formula.MatchP I r) = Regex.fv_regex preds r"
| "preds (Formula.TP t) = {}"
| "preds (Formula.TS t) = {}"

primrec regex_list :: "('a \<Rightarrow> 'b list) \<Rightarrow> 'a Regex.regex \<Rightarrow> 'b list" where
  "regex_list f (Regex.Skip n) = []"
| "regex_list f (Regex.Test \<phi>) = f \<phi>"
| "regex_list f (Regex.Plus r s) = regex_list f r @ regex_list f s"
| "regex_list f (Regex.Times r s) = regex_list f r @ regex_list f s"
| "regex_list f (Regex.Star r) = regex_list f r"

lemma regex_list_cong[fundef_cong]:
  "r = r' \<Longrightarrow> (\<And>z. z \<in> Regex.atms r \<Longrightarrow> f z = f' z) \<Longrightarrow> regex_list f r = regex_list f' r'"
  by (induct r arbitrary: r') auto

lemma set_regex_list[simp]: "set (regex_list f r) = (\<Union>z \<in> Regex.atms r. set (f z))"
  by (induct r) auto

fun pred_names :: "'t Formula.formula \<Rightarrow> Formula.name list" where
  "pred_names (Formula.Pred e ts) = [e]"
| "pred_names (Formula.Let p \<phi> \<psi>) = p # pred_names \<phi> @ pred_names \<psi>"
| "pred_names (Formula.Frz p \<phi> \<psi>) = p # pred_names \<phi> @ pred_names \<psi>"
| "pred_names (Formula.LetPast p \<phi> \<psi>) = p # pred_names \<phi> @ pred_names \<psi>"
| "pred_names (Formula.LetRec p \<phi> \<psi>) = p # pred_names \<phi> @ pred_names \<psi>"
| "pred_names (Formula.Eq t1 t2) = []"
| "pred_names (Formula.Less t1 t2) = []"
| "pred_names (Formula.LessEq t1 t2) = []"
| "pred_names (Formula.Neg \<phi>) = pred_names \<phi>"
| "pred_names (Formula.Or \<phi> \<psi>) = pred_names \<phi> @ pred_names \<psi>"
| "pred_names (Formula.And \<phi> \<psi>) = pred_names \<phi> @ pred_names \<psi>"
| "pred_names (Formula.Ands \<phi>s) = concat (map pred_names \<phi>s)"
| "pred_names (Formula.Exists t \<phi>) = pred_names \<phi>"
| "pred_names (Formula.Agg y \<omega> tys f \<phi>) = pred_names \<phi>"
| "pred_names (Formula.Prev I \<phi>) = pred_names \<phi>"
| "pred_names (Formula.Next I \<phi>) = pred_names \<phi>"
| "pred_names (Formula.Since \<phi> I \<psi>) = pred_names \<phi> @ pred_names \<psi>"
| "pred_names (Formula.Until \<phi> I \<psi>) = pred_names \<phi> @ pred_names \<psi>"
| "pred_names (Formula.Trigger \<phi> I \<psi>) = pred_names \<phi> @ pred_names \<psi>"
| "pred_names (Formula.Release \<phi> I \<psi>) = pred_names \<phi> @ pred_names \<psi>"
| "pred_names (Formula.MatchF I r) = regex_list pred_names r"
| "pred_names (Formula.MatchP I r) = regex_list pred_names r"
| "pred_names (Formula.TP t) = []"
| "pred_names (Formula.TS t) = []"

lemma finite_preds[simp]: "finite (preds \<phi>)"
  by (induction \<phi> rule: preds.induct) (auto simp: fv_regex_alt)

lemma preds_pred_names: "(e, n) \<in> preds \<phi> \<Longrightarrow> e \<in> set (pred_names \<phi>)"
  by (induction \<phi> arbitrary: n rule: preds.induct) (auto simp: fv_regex_alt split: if_splits)

lemma contains_pred_preds: "Formula.contains_pred p \<phi> \<Longrightarrow> p \<in> preds \<phi>"
  by (induction p \<phi> rule: Formula.contains_pred.induct) (auto simp: fv_regex_alt)

text \<open>A fresh name is longer than all the names that it must differ from.\<close>

definition name_len :: "Formula.name \<Rightarrow> nat" where
  "name_len e = length (String.explode (literal_string8 e))"

lemma name_len_implode: "name_len (string8_literal (String.implode cs)) = length cs"
proof -
  have "literal_string8 (string8_literal s) = s" for s
    by (simp add: literal_string8_def string8_literal.rep_eq String.explode_inverse)
  then show ?thesis
    by (simp add: name_len_def)
qed

definition max_name_len :: "Formula.name list \<Rightarrow> nat" where
  "max_name_len ns = foldr max (map name_len ns) 0"

lemma name_len_le_max: "e \<in> set ns \<Longrightarrow> name_len e \<le> max_name_len ns"
  by (induct ns) (auto simp: max_name_len_def)

definition fresh_name :: "Formula.name list \<Rightarrow> Formula.name" where
  "fresh_name ns = string8_literal (String.implode (replicate (Suc (max_name_len ns)) CHR ''q''))"

lemma fresh_name: "fresh_name ns \<notin> set ns"
  using name_len_le_max[of "fresh_name ns" ns] by (auto simp: fresh_name_def name_len_implode)

definition frz_name :: "'a formula list \<Rightarrow> Formula.name" where
  "frz_name \<phi>s = fresh_name (concat (map (\<lambda>\<phi>. pred_names (project \<phi>)) \<phi>s))"

lemma frz_name_fresh: "\<phi> \<in> set \<phi>s \<Longrightarrow> (frz_name \<phi>s, n) \<notin> preds (project \<phi>)"
  using fresh_name[of "concat (map (\<lambda>\<phi>. pred_names (project \<phi>)) \<phi>s)"]
  by (auto simp: frz_name_def dest!: preds_pred_names)

text \<open>The atom that stands for a frozen or shared formula with @{term n} variables is applied to the
variables @{term "[0..<n]"}, so that formula's free variables must have no gaps.\<close>

definition frz_atom :: "Formula.name \<Rightarrow> nat \<Rightarrow> 'a formula" where
  "frz_atom q n = Pred q (map Formula.Var [0..<n])"

lemma my_size_frz_atom[simp]: "my_size (frz_atom q n) = 1"
  by (simp add: frz_atom_def)

subsubsection \<open>Rewrite rules\<close>

text \<open>Under a bound predicate, the rewriting treats the definition and the body separately. It
rewrites either only if it is future-bounded but not safe, so that a safe definition or body stays
as it is. The definition is checked with a trivial body, so that the conditions on its recursion
count as well.\<close>

definition repairable :: "'a Formula.formula \<Rightarrow> bool" where
  "repairable \<phi> \<longleftrightarrow> Safety.future_bounded \<phi> \<and> \<not> safe_formula \<phi>"

text \<open>A closed comparison of two constants that is false at every time point, such as the left
operand that the front end gives @{text ALWAYS} and @{text HISTORICALLY}. In a conjunct whose
interval does not contain 0, a release or trigger with such a left operand @{text \<beta>} and right
operand @{text \<gamma>} gets the left operand @{text "\<gamma> \<and> \<beta>"}: it is false as well, and it has the
free variables of @{text \<gamma>}, which the conjunct needs to be safe.\<close>

definition is_FF :: "'a formula \<Rightarrow> bool" where
  "is_FF \<phi> = (case \<phi> of Eq (Formula.Const c) (Formula.Const d) \<Rightarrow> c \<noteq> d
    | Neg (Eq (Formula.Const c) (Formula.Const d)) \<Rightarrow> c = d | _ \<Rightarrow> False)"

text \<open>With 0 in its interval, a trigger is safe only if its left operand is safe or the negation of a
safe formula. A trigger whose left operand @{text \<beta>} is neither gets the left operand
@{text "\<gamma> \<and> \<beta>"}, where @{text \<gamma>} is its right operand (lemma @{text sat_trigger_conj_0}), as a
release with 0 in its interval has it; the conjuncts of @{text \<beta>} are nested to the left, so that
a conjunction of constraints follows @{text \<gamma>} one by one. A trigger that is safe stays as it is. In a
conjunction whose other conjunct is not safe, a trigger with 0 in its interval comes first, so that the other
conjunct may be a constraint on its free variables.\<close>

definition safe_left :: "'a formula \<Rightarrow> bool" where
  "safe_left \<beta> = (safe_formula (project \<beta>) \<or>
    (case project \<beta> of Formula.Neg \<beta>' \<Rightarrow> safe_formula \<beta>' | _ \<Rightarrow> False))"

fun conj_left :: "'a formula \<Rightarrow> 'a formula \<Rightarrow> 'a formula" where
  "conj_left \<gamma> (And \<beta>1 \<beta>2) = And (conj_left \<gamma> \<beta>1) \<beta>2"
| "conj_left \<gamma> \<beta> = And \<gamma> \<beta>"

text \<open>The left operand @{text \<phi>} of a since with the interval @{text I} is small if its
relation has at most about as many tuples as there are events in a window of length @{text I}: one atom
binds all variables of @{text \<phi>} (@{text V}), and the operators above it do not look much further than
@{text I}. A since whose interval does not contain 0 is contained in its left operand. Large are for
instance @{text "ONCE P(x)"} with a long interval, and cross products; aggregations, regular expressions
and the other operators count as large.\<close>

fun small :: "\<I> \<Rightarrow> nat set \<Rightarrow> 'a formula \<Rightarrow> bool" where
  "small I V (Pred r ts) = (V \<subseteq> (\<Union>t\<in>set ts. Formula.fv_trm t))"
| "small I V (And \<phi> \<psi>) = (small I V \<phi> \<or> small I V \<psi>)"
| "small I V (Or \<phi> \<psi>) = (small I V \<phi> \<and> small I V \<psi>)"
| "small I V (Exists t \<phi>) = small I (Suc ` V) \<phi>"
| "small I V (Prev J \<phi>) = small I V \<phi>"
| "small I V (Next J \<phi>) = small I V \<phi>"
| "small I V (Once J \<phi>) = (\<not> longer J I \<and> small I V \<phi>)"
| "small I V (Eventually J \<phi>) = (\<not> longer J I \<and> small I V \<phi>)"
| "small I V (Since \<phi> J \<psi>) = (\<not> memL J 0 \<and> small I V \<phi> \<or> \<not> longer J I \<and> small I V \<psi>)"
| "small I V (Until \<phi> J \<psi>) = (\<not> memL J 0 \<and> small I V \<phi> \<or> \<not> longer J I \<and> small I V \<psi>)"
| "small I V _ = False"

context
  fixes sh :: bool
begin

text \<open>Both rewrites copy the right operand @{text \<gamma>} into the left one. With @{text sh} set, the
copy is shared: @{text \<gamma>} is bound once with @{const Let} to a fresh predicate, and an atom of
that predicate takes its place in both operands. The atom is applied to the variables
@{term "[0..<nfv \<gamma>]"}, so the definition must have them all free, as @{const Formula.Let} needs to
be safe; an atom is not shared. Otherwise @{text \<gamma>} is copied. Without @{text sh}, the rewriting
always copies, and it freezes a conjunct also where that may be needless (below); the preparation
tries this if the result with @{text sh} is not monitorable.\<close>

definition shareable :: "'a formula \<Rightarrow> bool" where
  "shareable \<gamma> = (sh \<and> {0..<nfv \<gamma>} \<subseteq> fvi 0 \<gamma> \<and> 1 < my_size \<gamma>)"

definition trig0 :: "'a formula \<Rightarrow> \<I> \<Rightarrow> 'a formula \<Rightarrow> 'a formula" where
  "trig0 \<beta> I \<gamma> = (if mem I 0 \<and> \<not> safe_left \<beta> then
     (if shareable \<gamma> then let q = frz_name [\<beta>, \<gamma>]; g = frz_atom q (nfv \<gamma>) in
        Let q \<gamma> (Trigger (conj_left g \<beta>) I g)
      else Trigger (conj_left \<gamma> \<beta>) I \<gamma>)
   else Trigger \<beta> I \<gamma>)"

definition rel_ff :: "'a formula \<Rightarrow> 'a formula \<Rightarrow> \<I> \<Rightarrow> 'a formula \<Rightarrow> 'a formula" where
  "rel_ff \<alpha> \<beta> I \<gamma> = (if shareable \<gamma> then let q = frz_name [\<alpha>, \<beta>, \<gamma>]; g = frz_atom q (nfv \<gamma>) in
     Let q \<gamma> (And \<alpha> (Release (And g \<beta>) I g))
   else And \<alpha> (Release (And \<gamma> \<beta>) I \<gamma>))"

definition trig_ff :: "'a formula \<Rightarrow> 'a formula \<Rightarrow> \<I> \<Rightarrow> 'a formula \<Rightarrow> 'a formula" where
  "trig_ff \<alpha> \<beta> I \<gamma> = (if shareable \<gamma> then let q = frz_name [\<alpha>, \<beta>, \<gamma>]; g = frz_atom q (nfv \<gamma>) in
     Let q \<gamma> (And \<alpha> (Trigger (And g \<beta>) I g))
   else And \<alpha> (Trigger (And \<gamma> \<beta>) I \<gamma>))"

lemma trig0_cases:
  assumes "P (Let (frz_name [\<beta>, \<gamma>]) \<gamma> (Trigger (conj_left (frz_atom (frz_name [\<beta>, \<gamma>]) (nfv \<gamma>)) \<beta>) I
      (frz_atom (frz_name [\<beta>, \<gamma>]) (nfv \<gamma>))))"
    and "P (Trigger (conj_left \<gamma> \<beta>) I \<gamma>)" and "P (Trigger \<beta> I \<gamma>)"
  shows "P (trig0 \<beta> I \<gamma>)"
  using assms by (simp add: trig0_def Let_def)

lemma rel_ff_cases:
  assumes "P (Let (frz_name [\<alpha>, \<beta>, \<gamma>]) \<gamma> (And \<alpha> (Release (And (frz_atom (frz_name [\<alpha>, \<beta>, \<gamma>]) (nfv \<gamma>)) \<beta>) I
      (frz_atom (frz_name [\<alpha>, \<beta>, \<gamma>]) (nfv \<gamma>)))))"
    and "P (And \<alpha> (Release (And \<gamma> \<beta>) I \<gamma>))"
  shows "P (rel_ff \<alpha> \<beta> I \<gamma>)"
  using assms by (simp add: rel_ff_def Let_def)

lemma trig_ff_cases:
  assumes "P (Let (frz_name [\<alpha>, \<beta>, \<gamma>]) \<gamma> (And \<alpha> (Trigger (And (frz_atom (frz_name [\<alpha>, \<beta>, \<gamma>]) (nfv \<gamma>)) \<beta>) I
      (frz_atom (frz_name [\<alpha>, \<beta>, \<gamma>]) (nfv \<gamma>)))))"
    and "P (And \<alpha> (Trigger (And \<gamma> \<beta>) I \<gamma>))"
  shows "P (trig_ff \<alpha> \<beta> I \<gamma>)"
  using assms by (simp add: trig_ff_def Let_def)

subsubsection \<open>Range restrictions\<close>

text \<open>A formula without temporal operators and bindings, in which nothing is frozen.\<close>

fun static :: "'a formula \<Rightarrow> bool" where
  "static (Pred _ _) = True"
| "static (Eq _ _) = True"
| "static (Less _ _) = True"
| "static (LessEq _ _) = True"
| "static (Neg \<phi>) = static \<phi>"
| "static (And \<phi> \<psi>) = (static \<phi> \<and> static \<psi>)"
| "static (Or \<phi> \<psi>) = (static \<phi> \<and> static \<psi>)"
| "static _ = False"

text \<open>The variables that the rewritten formula binds without a conjunct from outside. A since or
until binds none if its left operand has variables that this operand does not bind, unless it is a
negation or restricted by the right operand (@{text left_push} below). With @{text sh}, a since or until
whose interval does not contain 0 also binds what its left operand binds, because the left operand
restricts the right one (@{text right_push} below); unless the right operand is @{const static}, this
requires that the left operand has all the variables below its largest one, as it may be frozen inside
the right one. With @{text sh}, a safe regular expression binds its variables. Without the flag
@{text l}, a left operand of a since that is large (not @{const small}) does not count. An equality in a
conjunction binds its variable if the other side has only bound variables; the order does not matter, as
@{text conj_ord} below puts a safe conjunct first.\<close>

definition unbind :: "nat \<Rightarrow> nat set \<Rightarrow> nat set" where
  "unbind n X = (\<lambda>x. x - n) ` (X - {0..<n})"

definition rr_eq :: "nat set \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat set" where
  "rr_eq X t1 t2 =
    (case t1 of Formula.Var x \<Rightarrow> if Formula.fv_trm t2 \<subseteq> X then {x} else {} | _ \<Rightarrow> {}) \<union>
    (case t2 of Formula.Var x \<Rightarrow> if Formula.fv_trm t1 \<subseteq> X then {x} else {} | _ \<Rightarrow> {})"

definition rr_assign :: "nat set \<Rightarrow> 'a formula \<Rightarrow> nat set" where
  "rr_assign X \<phi> = (case \<phi> of Eq t1 t2 \<Rightarrow> rr_eq X t1 t2 | _ \<Rightarrow> {})"

definition rr_right :: "bool \<Rightarrow> \<I> \<Rightarrow> 'a formula \<Rightarrow> 'a formula \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat set" where
  "rr_right l I \<phi> \<psi> X Y = Y \<union>
    (if sh \<and> \<not> mem I 0 \<and> (static \<psi> \<or> {0..<nfv \<phi>} \<subseteq> fvi 0 \<phi>) \<and> (l \<or> small I (fvi 0 \<phi>) \<phi>) then X else {})"

fun rr :: "bool \<Rightarrow> 'a formula \<Rightarrow> nat set" where
  "rr l (Pred r ts) = (\<Union>t\<in>set ts. Formula.fv_trm t)"
| "rr l (Let p \<phi> \<psi>) = rr l \<psi>"
| "rr l (Frz p \<phi> \<psi>) = rr l \<psi>"
| "rr l (LetPast p \<phi> \<psi>) = rr l \<psi>"
| "rr l (LetRec p \<phi> \<psi>) = rr l \<psi>"
| "rr l (Eq t1 t2) = rr_eq {} t1 t2"
| "rr l (Or \<phi> \<psi>) = rr l \<phi> \<inter> rr l \<psi>"
| "rr l (And \<phi> \<psi>) = (let X = rr l \<phi> \<union> rr l \<psi> in X \<union> rr_assign X \<phi> \<union> rr_assign X \<psi>)"
| "rr l (Ands \<phi>s) = (let Xs = map (rr l) \<phi>s in \<Union>X\<in>set Xs. X)"
| "rr l (Exists t \<phi>) = (let X = rr l \<phi> in if 0 \<in> X then unbind 1 X else {})"
| "rr l (Agg y \<omega> tys f \<phi>) = (let X = rr l \<phi> in
    if {0..<length tys} \<subseteq> X then insert y (unbind (length tys) X) else {})"
| "rr l (Since \<phi> I \<psi>) = (let X = rr l \<phi>; Y = rr l \<psi> in
    if fvi 0 \<phi> \<subseteq> X \<or> (case \<phi> of Neg \<phi>' \<Rightarrow> fvi 0 \<phi>' \<subseteq> rr l \<phi>' | _ \<Rightarrow> False) \<or> mem I 0 \<and> fvi 0 \<phi> \<subseteq> Y
    then rr_right l I \<phi> \<psi> X Y else {})"
| "rr l (Until \<phi> I \<psi>) = (let X = rr l \<phi>; Y = rr l \<psi> in
    if fvi 0 \<phi> \<subseteq> X \<or> (case \<phi> of Neg \<phi>' \<Rightarrow> fvi 0 \<phi>' \<subseteq> rr l \<phi>' | _ \<Rightarrow> False)
    then rr_right True I \<phi> \<psi> X Y else {})"
| "rr l (Release \<phi> I \<psi>) = (if mem I 0 then rr l \<psi> else {})"
| "rr l (Trigger \<phi> I \<psi>) = (if mem I 0 then rr l \<psi> else {})"
| "rr l (Prev I \<phi>) = rr l \<phi>"
| "rr l (Next I \<phi>) = rr l \<phi>"
| "rr l (Eventually I \<phi>) = rr l \<phi>"
| "rr l (Once I \<phi>) = rr l \<phi>"
| "rr l (Always I \<phi>) = (if mem I 0 then rr l \<phi> else {})"
| "rr l (Historically I \<phi>) = (if mem I 0 then rr l \<phi> else {})"
| "rr l (TP t) = Formula.fv_trm t"
| "rr l (TS t) = Formula.fv_trm t"
| "rr l (MatchF I r) = (if sh \<and> safe_formula (project (MatchF I r)) then fvi 0 (MatchF I r) else {})"
| "rr l (MatchP I r) = (if sh \<and> safe_formula (project (MatchP I r)) then fvi 0 (MatchP I r) else {})"
| "rr l _ = {}"

text \<open>A conjunct @{text \<alpha>} is propagated into @{text \<beta>} if it binds a variable that @{text \<beta>} does not
bind after its own rewriting (@{text needs}). It is frozen into the operand @{text \<phi>} only if @{text \<phi>} is not safe
as it is (a trigger with the left operand that @{const trig0} gives it): a freeze costs a replay of
the operand's window at every time point, mostly more than it saves by restricting the operand to the
values of @{text \<alpha>}. The exception is a since in @{text \<beta>} whose left operand is large: as a
restriction of the right one, it would be joined as a whole at every time point (an until stores its
left operand in any case, and the freeze saves little). So @{text \<alpha>} is also
propagated if it binds all variables of @{text \<beta>} and @{text \<beta>} does not without such left operands.
Into a trigger or release it goes if one of the operands needs it.\<close>

definition needs :: "'a formula \<Rightarrow> 'a formula \<Rightarrow> bool" where
  "needs \<alpha> \<beta> = (rr True \<alpha> \<inter> (fvi 0 \<beta> - rr True \<beta>) \<noteq> {})"

definition prop_cond :: "'a formula \<Rightarrow> 'a formula \<Rightarrow> bool" where
  "prop_cond \<alpha> \<beta> = (needs \<alpha> \<beta> \<or> fvi 0 \<beta> \<subseteq> rr True \<alpha> \<and> \<not> fvi 0 \<beta> \<subseteq> rr False \<beta>)"

definition frz_ok :: "'a formula \<Rightarrow> 'a formula \<Rightarrow> bool" where
  "frz_ok \<alpha> \<phi> = ({0..<nfv \<alpha>} \<subseteq> fvi 0 \<alpha> \<and> \<not> (sh \<and> safe_formula (project \<phi>)))"

text \<open>If the interval of a since or until @{text \<chi>} does not contain 0, the left operand @{text \<phi>}
holds at the time point next to the one where the right operand @{text \<psi>} is needed, so
@{text "NEXT \<phi>"} or @{text "PREVIOUS \<phi>"} restricts @{text \<psi>} (lemmas @{text sat_Since_right} and
@{text sat_Until_right}). In a since whose interval contains 0, @{text "ONCE \<psi>"} restricts
@{text \<phi>} (lemma @{text sat_Since_left}); for other intervals this would delay the monitor. Both
happen only if the operator is not safe as it is.\<close>

definition right_push :: "'a formula \<Rightarrow> \<I> \<Rightarrow> 'a formula \<Rightarrow> 'a formula \<Rightarrow> bool" where
  "right_push \<chi> I \<phi> \<psi> = (\<not> mem I 0 \<and> \<not> rr True \<phi> \<subseteq> rr True \<psi> \<and> \<not> safe_formula (project \<chi>))"

definition left_push :: "'a formula \<Rightarrow> \<I> \<Rightarrow> 'a formula \<Rightarrow> bool" where
  "left_push \<phi> I \<psi> = (mem I 0 \<and> prop_cond \<psi> \<phi> \<and> \<not> safe_formula (project (Since \<phi> I \<psi>)))"

text \<open>If the interval contains 0, @{text "\<phi> SINCE \<psi>"} splits into @{text \<psi>}, which
needs a conjunct @{text \<alpha>} from outside, and the since with an earlier witness
(@{text strict_since}), whose right operand @{text "NEXT \<phi>"} restricts as above. The earlier witness may
have the same timestamp, so the interval of that since cannot just lose 0. An until splits in the same
way, and as @{text "PREVIOUS \<phi>"} is false at the first time point, its interval remains as it is.
Only @{text "\<alpha> \<and> \<psi>"} depends on @{text \<alpha>}, so no operand is frozen. The
rewriting visits @{text \<psi>} twice; to avoid that nested operators double their size each time, it
must be @{const static}. The left operand of a since must be small, as above.

A related rule is in Raszyk's PhD thesis (Efficient, Expressive, and Verified Temporal Query
Evaluation, ETH Zurich, 2022, DOI 10.3929/ethz-b-000553221), Section 4.3: for an interval from 0
without an upper bound, Lemma 4.24 splits a since by when a variable is first bound, also with
@{text PREVIOUS}.\<close>

definition split_0 :: "bool \<Rightarrow> 'a formula \<Rightarrow> \<I> \<Rightarrow> 'a formula \<Rightarrow> bool" where
  "split_0 l \<phi> I \<psi> = (sh \<and> mem I 0 \<and> static \<psi> \<and> {0..<nfv \<phi>} \<subseteq> fvi 0 \<phi> \<and>
    (l \<or> small I (fvi 0 \<phi>) \<phi>) \<and> fvi 0 \<phi> \<subseteq> rr True \<phi> \<and> fvi 0 \<psi> \<subseteq> rr True \<phi> \<union> rr True \<psi>)"

definition strict_since :: "'a formula \<Rightarrow> \<I> \<Rightarrow> 'a formula \<Rightarrow> 'a formula" where
  "strict_since \<phi> I \<psi> = (let \<chi> = And \<phi> (Prev (point 0) (Since \<phi> (point 0) \<psi>)) in
    if memR I 1 then Or \<chi> (Since \<phi> (positive I) \<psi>) else \<chi>)"

text \<open>The restricting operand then occurs twice, so it is shared. If it is not shareable, only one
of its conjuncts that binds the missing variables @{text V} is copied.\<close>

fun guard :: "nat set \<Rightarrow> 'a formula \<Rightarrow> 'a formula" where
  "guard V (And \<alpha> \<gamma>) =
    (if V \<subseteq> rr True \<alpha> then guard V \<alpha> else if V \<subseteq> rr True \<gamma> then guard V \<gamma> else And \<alpha> \<gamma>)"
| "guard V \<phi> = \<phi>"

lemma guard_size: "my_size (guard V \<phi>) \<le> my_size \<phi>"
  by (induction V \<phi> rule: guard.induct) (auto simp: trans_le_add1 trans_le_add2 le_SucI)

text \<open>A conjunct that is not safe, such as a constraint, comes after one that is; if it is a
conjunction, its conjuncts follow one by one.\<close>

definition conj_ord :: "'a formula \<Rightarrow> 'a formula \<Rightarrow> 'a formula" where
  "conj_ord \<alpha> \<phi> = (if safe_formula (project \<alpha>) = safe_formula (project \<phi>) then And \<alpha> \<phi>
    else if safe_formula (project \<alpha>) then conj_left \<alpha> \<phi> else conj_left \<phi> \<alpha>)"

subsubsection \<open>The rules\<close>

text \<open>The rules propagate range restrictions (Mueller's thesis, Sect. 5.3.4), freezing instead of
copying a conjunct. Where the conjunct @{text \<alpha>} holds at the current time point, the body of the
freeze has the frozen atom in its place, which holds there exactly where @{text \<alpha>} does; so
@{text \<alpha>} occurs once in the result, and nested freezes do not double its size. The left operand
of a since or until gets the frozen atom only if it needs the variables of @{text \<alpha>}; otherwise it may
stay a negated safe formula, and freezes in it do not depend on the outer one. An operand of a
since or until that restricts the other one also holds at other time points, where a frozen atom
would not stand for it. With @{text sh}, it is bound once with @{const Let} to a fresh predicate, as
in @{const trig0}, whose atom takes both places; otherwise it is copied. The conjunct that is moved
into a negation or both sides of a disjunction is shared or copied in the same way. Unlike
@{method auto}, @{method safe} scales to the many sequential equations.\<close>

function (sequential) rewrite :: "'a formula \<Rightarrow> argpos \<Rightarrow> 'a formula"
  where
  "rewrite (And \<alpha> (Or \<beta> \<gamma>)) t =
       (if prop_cond \<alpha> (Or \<beta> \<gamma>) then
         if shareable \<alpha> then let q = frz_name [\<alpha>, \<beta>, \<gamma>]; q\<alpha> = frz_atom q (nfv \<alpha>) in
           Let q (rewrite \<alpha> Same) (Or (rewrite (And q\<alpha> \<beta>) Same) (rewrite (And q\<alpha> \<gamma>) Same))
         else Or (rewrite (And \<alpha> \<beta>) Same) (rewrite (And \<alpha> \<gamma>) Same)
       else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same;  \<gamma>' = rewrite \<gamma> Same in conj_ord \<alpha>' (Or \<beta>' \<gamma>'))"

| "rewrite (And \<alpha> (Release \<beta> I \<gamma>)) t =
      (if (prop_cond \<alpha> \<beta> \<or> prop_cond \<alpha> \<gamma>) \<and> frz_ok \<alpha> (Release \<beta> I \<gamma>)
       then let \<alpha>' = rewrite \<alpha> Same; q = frz_name [\<alpha>, \<beta>, \<gamma>]; q\<alpha> = frz_atom q (nfv \<alpha>) in
         Frz q \<alpha>' (And q\<alpha> (Release (rewrite (And q\<alpha> \<beta>) Same) I (rewrite (And q\<alpha> \<gamma>) Same)))
       else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same;  \<gamma>' = rewrite \<gamma> Same in
         if \<not> mem I 0 \<and> is_FF \<beta> then rel_ff \<alpha>' \<beta>' I \<gamma>' else conj_ord \<alpha>' (Release \<beta>' I \<gamma>'))"

| "rewrite (And \<alpha> (Trigger \<beta> I \<gamma>)) t =
      (if (prop_cond \<alpha> \<beta> \<or> prop_cond \<alpha> \<gamma>) \<and> frz_ok \<alpha> (trig0 \<beta> I \<gamma>)
       then let \<alpha>' = rewrite \<alpha> Same; q = frz_name [\<alpha>, \<beta>, \<gamma>]; q\<alpha> = frz_atom q (nfv \<alpha>) in
         Frz q \<alpha>' (And q\<alpha> (trig0 (rewrite (And q\<alpha> \<beta>) Same) I (rewrite (And q\<alpha> \<gamma>) Same)))
       else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same;  \<gamma>' = rewrite \<gamma> Same in
         if \<not> mem I 0 \<and> is_FF \<beta> then trig_ff \<alpha>' \<beta>' I \<gamma>'
         else conj_ord \<alpha>' (trig0 \<beta>' I \<gamma>'))"

| "rewrite (And \<alpha> (Exists k \<beta>)) t =
       (if prop_cond \<alpha> \<beta>
        then Exists k (rewrite (And (shiftI_r 0 \<alpha>) \<beta>) Same)
        else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same in conj_ord \<alpha>' (Exists k \<beta>'))"

| "rewrite (And \<alpha> (Neg \<beta>)) t =
      (if prop_cond \<alpha> \<beta> then
         if shareable \<alpha> then let q = frz_name [\<alpha>, \<beta>]; q\<alpha> = frz_atom q (nfv \<alpha>) in
           Let q (rewrite \<alpha> Same) (And q\<alpha> (Neg (rewrite (And q\<alpha> \<beta>) Same)))
         else And (rewrite \<alpha> Same) (Neg (rewrite (And \<alpha> \<beta>) Same))
       else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same in And \<alpha>' (Neg \<beta>'))"

| "rewrite (And \<alpha> (Since \<beta> I \<gamma>)) t =
      (if prop_cond \<alpha> (Since \<beta> I \<gamma>) \<and> frz_ok \<alpha> (Since \<beta> I \<gamma>)
       then let \<alpha>' = rewrite \<alpha> Same; q = frz_name [\<alpha>, \<beta>, \<gamma>]; q\<alpha> = frz_atom q (nfv \<alpha>) in
         if split_0 False \<beta> I \<gamma> then let q' = frz_name [q\<alpha>, \<beta>, \<gamma>]; q\<beta> = frz_atom q' (nfv \<beta>) in
           Let q \<alpha>' (Let q' (rewrite \<beta> Same) (Or (rewrite (And q\<alpha> \<gamma>) Same)
             (And q\<alpha> (strict_since q\<beta> I (rewrite (And (Next all q\<beta>) \<gamma>) Same)))))
         else Frz q \<alpha>' (And q\<alpha> (Since (if needs \<alpha> \<beta> then rewrite (And q\<alpha> \<beta>) Same else rewrite \<beta> Same) I
           (rewrite (And q\<alpha> \<gamma>) Same)))
       else conj_ord (rewrite \<alpha> Same) (rewrite (Since \<beta> I \<gamma>) Same))"

| "rewrite (And \<alpha> (Until \<beta> I \<gamma>)) t =
      (if prop_cond \<alpha> (Until \<beta> I \<gamma>) \<and> frz_ok \<alpha> (Until \<beta> I \<gamma>)
       then let \<alpha>' = rewrite \<alpha> Same; q = frz_name [\<alpha>, \<beta>, \<gamma>]; q\<alpha> = frz_atom q (nfv \<alpha>) in
         if split_0 True \<beta> I \<gamma> then let q' = frz_name [q\<alpha>, \<beta>, \<gamma>]; q\<beta> = frz_atom q' (nfv \<beta>) in
           Let q \<alpha>' (Let q' (rewrite \<beta> Same) (Or (rewrite (And q\<alpha> \<gamma>) Same)
             (And q\<alpha> (Until q\<beta> I (rewrite (And (Prev all q\<beta>) \<gamma>) Same)))))
         else Frz q \<alpha>' (And q\<alpha> (Until (if needs \<alpha> \<beta> then rewrite (And q\<alpha> \<beta>) Same else rewrite \<beta> Same) I
           (rewrite (And q\<alpha> \<gamma>) Same)))
       else conj_ord (rewrite \<alpha> Same) (rewrite (Until \<beta> I \<gamma>) Same))"

| "rewrite (And \<alpha> (Once I \<beta>)) t =
      (if prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha> (Once I \<beta>)
       then let \<alpha>' = rewrite \<alpha> Same; q = frz_name [\<alpha>, \<beta>]; q\<alpha> = frz_atom q (nfv \<alpha>) in
         Frz q \<alpha>' (And q\<alpha> (Once I (rewrite (And q\<alpha> \<beta>) Same)))
       else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same in conj_ord \<alpha>' (Once I \<beta>'))"

| "rewrite (And \<alpha> (Eventually I \<beta>)) t =
      (if prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha> (Eventually I \<beta>)
       then let \<alpha>' = rewrite \<alpha> Same; q = frz_name [\<alpha>, \<beta>]; q\<alpha> = frz_atom q (nfv \<alpha>) in
         Frz q \<alpha>' (And q\<alpha> (Eventually I (rewrite (And q\<alpha> \<beta>) Same)))
       else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same in conj_ord \<alpha>' (Eventually I \<beta>'))"

| "rewrite (And \<alpha> (Historically I \<beta>)) t =
      (if prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha> (Historically I \<beta>)
       then let \<alpha>' = rewrite \<alpha> Same; q = frz_name [\<alpha>, \<beta>]; q\<alpha> = frz_atom q (nfv \<alpha>) in
         Frz q \<alpha>' (And q\<alpha> (Historically I (rewrite (And q\<alpha> \<beta>) Same)))
       else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same in conj_ord \<alpha>' (Historically I \<beta>'))"

| "rewrite (And \<alpha> (Always I \<beta>)) t =
      (if prop_cond \<alpha> \<beta> \<and> frz_ok \<alpha> (Always I \<beta>)
       then let \<alpha>' = rewrite \<alpha> Same; q = frz_name [\<alpha>, \<beta>]; q\<alpha> = frz_atom q (nfv \<alpha>) in
         Frz q \<alpha>' (And q\<alpha> (Always I (rewrite (And q\<alpha> \<beta>) Same)))
       else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same in conj_ord \<alpha>' (Always I \<beta>'))"

| "rewrite (And \<alpha> (Prev I \<beta>)) t =
      (if (prop_cond \<alpha> \<beta>)
       then And (rewrite \<alpha> Same) (Prev I (And (Next I (rewrite \<alpha> Same)) (rewrite \<beta> Same)))
       else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same in conj_ord \<alpha>' (Prev I \<beta>'))"

| "rewrite (And \<alpha> (Next I \<beta>)) t =
      (if (prop_cond \<alpha> \<beta>)
       then And (rewrite \<alpha> Same) (Next I (And (Prev I (rewrite \<alpha> Same)) (rewrite \<beta> Same)))
       else let \<alpha>' = rewrite \<alpha> Same; \<beta>' = rewrite \<beta> Same in (conj_ord \<alpha>' (Next I \<beta>')))"

| "rewrite (Since \<phi> I \<psi>) t =
      (if right_push (Since \<phi> I \<psi>) I \<phi> \<psi> then
         if shareable \<phi> then let q = frz_name [\<phi>, \<psi>]; q\<phi> = frz_atom q (nfv \<phi>) in
           Let q (rewrite \<phi> Same) (Since q\<phi> I (rewrite (And (Next all q\<phi>) \<psi>) Same))
         else Since (rewrite \<phi> Same) I (rewrite (And (Next all (guard (rr True \<phi> - rr True \<psi>) \<phi>)) \<psi>) Same)
       else if left_push \<phi> I \<psi> then
         if shareable \<psi> then let q = frz_name [\<phi>, \<psi>]; q\<psi> = frz_atom q (nfv \<psi>) in
           Let q (rewrite \<psi> Same) (Since (rewrite (And (Once (init_ivl I) q\<psi>) \<phi>) Same) I q\<psi>)
         else Since (rewrite (And (Once (init_ivl I) (guard (rr True \<psi> - rr True \<phi>) \<psi>)) \<phi>) Same) I (rewrite \<psi> Same)
       else Since (rewrite \<phi> Same) I (rewrite \<psi> Same))"

| "rewrite (Until \<phi> I \<psi>) t =
      (if right_push (Until \<phi> I \<psi>) I \<phi> \<psi> then
         if shareable \<phi> then let q = frz_name [\<phi>, \<psi>]; q\<phi> = frz_atom q (nfv \<phi>) in
           Let q (rewrite \<phi> Same) (Until q\<phi> I (rewrite (And (Prev all q\<phi>) \<psi>) Same))
         else Until (rewrite \<phi> Same) I (rewrite (And (Prev all (guard (rr True \<phi> - rr True \<psi>) \<phi>)) \<psi>) Same)
       else Until (rewrite \<phi> Same) I (rewrite \<psi> Same))"

| "rewrite (And l (And \<beta> (Or \<gamma>1 \<gamma>2))) Same =
     (if prop_cond (And l \<beta>) (Or \<gamma>1 \<gamma>2)
     then rewrite (And (And l \<beta>) (Or \<gamma>1 \<gamma>2)) Swapped
     else rewrite (And (And \<beta> (Or \<gamma>1 \<gamma>2)) l) Swapped)"
| "rewrite (And l r) Same = rewrite (And r l) Swapped"

| "rewrite (And l r) Swapped = conj_ord (rewrite r Same) (rewrite l Same)"

| "rewrite (Or \<phi> \<psi>) t =  Or (rewrite \<phi> Same) (rewrite \<psi> Same)"

| "rewrite (Exists k \<phi>) t = Exists k (rewrite \<phi> Same)"
| "rewrite (Agg y \<omega> b' f \<phi>) t = Agg y \<omega> b' f (rewrite \<phi> Same)"
| "rewrite (Prev I \<phi>) t = Prev I (rewrite \<phi> Same)"
| "rewrite (Next I \<phi>) t = Next I (rewrite \<phi> Same)"

| "rewrite (Release \<phi> I \<psi>) t = Release (rewrite \<phi> Same) I (rewrite \<psi> Same)"
| "rewrite (Trigger \<phi> I \<psi>) t = trig0 (rewrite \<phi> Same) I (rewrite \<psi> Same)"

| "rewrite (Neg \<alpha>) t = Neg (rewrite \<alpha> Same)"
| "rewrite (Eventually I \<alpha>) t = Eventually I (rewrite \<alpha> Same)"
| "rewrite (Once I \<alpha>) t = Once I (rewrite \<alpha> Same)"
| "rewrite (Always I \<alpha>) t = Always I (rewrite \<alpha> Same)"
| "rewrite (Historically I \<alpha>) t = Historically I (rewrite \<alpha> Same)"

| "rewrite (MatchF I r) t = MatchF I (regex.map_regex (\<lambda>f. rewrite f Same) r)"
| "rewrite (MatchP I r) t = MatchP I (regex.map_regex (\<lambda>f. rewrite f Same) r)"
| "rewrite (Ands \<phi>s) t = Ands (map (\<lambda>r. rewrite r Same) \<phi>s)"

| "rewrite (Let p \<phi> \<psi>) t = Let p
     (if repairable (Formula.Let p (project \<phi>) Formula.TT) then rewrite \<phi> Same else \<phi>)
     (if repairable (project \<psi>) then rewrite \<psi> Same else \<psi>)"
| "rewrite (Frz p \<phi> \<psi>) t = Frz p
     (if repairable (Formula.Frz p (project \<phi>) Formula.TT) then rewrite \<phi> Same else \<phi>)
     (if repairable (project \<psi>) then rewrite \<psi> Same else \<psi>)"
| "rewrite (LetPast p \<phi> \<psi>) t = LetPast p
     (if repairable (Formula.LetPast p (project \<phi>) Formula.TT) then rewrite \<phi> Same else \<phi>)
     (if repairable (project \<psi>) then rewrite \<psi> Same else \<psi>)"
| "rewrite (LetRec p \<phi> \<psi>) t = LetRec p
     (if repairable (Formula.LetRec p (project \<phi>) Formula.TT) then rewrite \<phi> Same else \<phi>)
     (if repairable (project \<psi>) then rewrite \<psi> Same else \<psi>)"

| "rewrite f t =  f"
  by pat_completeness safe

termination
  by (relation "measures [\<lambda>(f, t). my_size f, \<lambda>(f, t). size_argpos t]")
    (auto simp add: shift_size not_zero ands_size map_cong termination_simp shareable_def le_imp_less_Suc guard_size
      elim!: not_swapped)

subsection \<open>Correctness of rewriting\<close>

subsubsection \<open>Free variables\<close>

lemma fvi_less_nfv_r: "x \<in> fvi 0 \<alpha> \<Longrightarrow> x < nfv \<alpha>"
  using Formula.fvi_less_nfv[of "project \<alpha>"] by (auto simp: fv_project nfv_project)

lemma fvi_gapless_atom:
  assumes "{0..<nfv \<alpha>} \<subseteq> fvi 0 \<alpha>"
  shows "Formula.fvi b (project (frz_atom q (nfv \<alpha>))) = Formula.fvi b (project \<alpha>)"
proof -
  have "fvi 0 \<alpha> = {0..<nfv \<alpha>}"
    using assms fvi_less_nfv_r[of _ \<alpha>] by auto
  then show ?thesis
    by (auto simp: frz_atom_def Formula.fvi_iff_fv[of _ b "project \<alpha>"] fv_project image_iff
      intro!: bexI[of _ "_ + b"])
qed

lemma fvi_frz_atom: "frz_ok \<alpha> \<phi> \<Longrightarrow> Formula.fvi b (project (frz_atom q (nfv \<alpha>))) = Formula.fvi b (project \<alpha>)"
  by (rule fvi_gapless_atom) (simp add: frz_ok_def)

lemma fvi_split_atom: "split_0 l \<phi> I \<psi> \<Longrightarrow> Formula.fvi b (project (frz_atom q (nfv \<phi>))) = Formula.fvi b (project \<phi>)"
  by (rule fvi_gapless_atom) (simp add: split_0_def)

lemma preds_frz_atom[simp]: "preds (project (frz_atom q n)) = {(q, n)}"
  by (simp add: frz_atom_def)

lemma frz_name_atom[simp]: "frz_name (frz_atom q n # \<phi>s) \<noteq> q" "q \<noteq> frz_name (frz_atom q n # \<phi>s)"
  using frz_name_fresh[of "frz_atom q n" "frz_atom q n # \<phi>s" n] by auto

lemma nfv_frz_atom[simp]: "nfv (frz_atom q n) = n"
proof -
  have "fvi 0 (frz_atom q n) = {0..<n}"
    by (auto simp: frz_atom_def fvi_iff_fv fv_project[symmetric])
  then show ?thesis
    by (cases n) (auto simp: nfv_def intro!: Max_eqI)
qed

lemma fvi_conj_left[simp]: "Formula.fvi b (project (conj_left \<gamma> \<beta>)) =
    Formula.fvi b (project \<gamma>) \<union> Formula.fvi b (project \<beta>)"
  by (induction \<gamma> \<beta> rule: conj_left.induct) auto

lemma fvi_conj_ord[simp]: "Formula.fvi b (project (conj_ord \<alpha> \<phi>)) =
    Formula.fvi b (project \<alpha>) \<union> Formula.fvi b (project \<phi>)"
  by (auto simp: conj_ord_def)

lemma fvi_share_atom: "shareable \<gamma> \<Longrightarrow>
    Formula.fvi b (project (frz_atom q (nfv \<gamma>))) = Formula.fvi b (project \<gamma>)"
  by (rule fvi_gapless_atom) (simp add: shareable_def)

lemma fvi_strict_since[simp]: "Formula.fvi b (project (strict_since \<phi> I \<psi>)) =
    Formula.fvi b (project \<phi>) \<union> Formula.fvi b (project \<psi>)"
  by (auto simp: strict_since_def Let_def)

lemma fvi_guard: "Formula.fvi b (project (guard V \<phi>)) \<subseteq> Formula.fvi b (project \<phi>)"
  by (induction V \<phi> rule: guard.induct) auto

lemma fvi_trig0[simp]:
  "Formula.fvi b (project (trig0 \<beta> I \<gamma>)) = Formula.fvi b (project \<beta>) \<union> Formula.fvi b (project \<gamma>)"
  by (auto simp: trig0_def Let_def fvi_share_atom split: if_splits)

lemma fvi_rel_ff[simp]: "Formula.fvi b (project (rel_ff \<alpha> \<beta> I \<gamma>)) =
    Formula.fvi b (project \<alpha>) \<union> Formula.fvi b (project \<beta>) \<union> Formula.fvi b (project \<gamma>)"
  by (auto simp: rel_ff_def Let_def fvi_share_atom split: if_splits)

lemma fvi_trig_ff[simp]: "Formula.fvi b (project (trig_ff \<alpha> \<beta> I \<gamma>)) =
    Formula.fvi b (project \<alpha>) \<union> Formula.fvi b (project \<beta>) \<union> Formula.fvi b (project \<gamma>)"
  by (auto simp: trig_ff_def Let_def fvi_share_atom split: if_splits)

lemma rewrite_fv': "Formula.fvi b (project (rewrite \<alpha> t)) = Formula.fvi b (project \<alpha>)"
proof(induction \<alpha> t arbitrary:b rule:rewrite.induct)
  case (4 \<alpha> t \<beta>)
  then show ?case
  proof(cases "prop_cond \<alpha> \<beta>")
    case True
    have "fvi_r b \<alpha> = Formula.fvi (Suc b) (Rewriting.shift (project \<alpha>))"
      using fvi_shift by auto
    with True show ?thesis
      using 4(1)[OF True, of "Suc b"] by (simp add: project_shift)
  next
    case False
    then show ?thesis using 4 by auto
  qed
next
  case (14 \<phi> I \<psi> t)
  then show ?case
    using fvi_guard[of b "rr True \<phi> - rr True \<psi>" \<phi>] fvi_guard[of b "rr True \<psi> - rr True \<phi>" \<psi>]
    by (auto simp: Let_def fvi_share_atom once_def)
next
  case (15 \<phi> I \<psi> t)
  then show ?case
    using fvi_guard[of b "rr True \<phi> - rr True \<psi>" \<phi>] by (auto simp: Let_def fvi_share_atom)
next
  case (31 I r t)
  then show ?case by (induction r;auto)
next
  case (32 I r t)
  then show ?case by (induction r;auto)
qed (auto simp: Let_def fvi_frz_atom fvi_split_atom fvi_share_atom once_def eventually_def always_def historically_def)

lemma rewrite_fv: "Formula.fvi b (project \<alpha>) = Formula.fvi b (project (rewrite \<alpha> t))"
  by (rule rewrite_fv'[symmetric])

subsubsection \<open>Equivalences behind the rules\<close>

lemma sat_main_4: "Formula.sat \<sigma> V v i (Formula.And \<alpha> (Formula.Exists t \<beta>)) =
                    Formula.sat \<sigma> V v i (Formula.Exists t (Formula.And (shift \<alpha>) \<beta> ))"
  using sat_shift[of "[]"] by auto

text \<open>An operand of a since or until may restrict the other one, and so may every formula
@{text \<alpha>} that it implies, such as one of its conjuncts.\<close>

lemma sat_Since_right:
  assumes "\<not> mem I 0" "\<And>k. sat \<sigma> V v k \<phi> \<Longrightarrow> sat \<sigma> V v k \<alpha>"
  shows "sat \<sigma> V v i (Since \<phi> I (And (Next all \<alpha>) \<psi>)) = sat \<sigma> V v i (Since \<phi> I \<psi>)"
proof -
  have "sat \<sigma> V v (Suc j) \<alpha>"
    if "j \<le> i" "mem I (\<tau> \<sigma> i - \<tau> \<sigma> j)" "\<forall>k \<in> {j <.. i}. sat \<sigma> V v k \<phi>" for j
    using that assms by (cases "j = i") auto
  then show ?thesis
    by (auto simp: interval_all)
qed

lemma sat_Until_right:
  assumes "\<not> mem I 0" "\<And>k. sat \<sigma> V v k \<phi> \<Longrightarrow> sat \<sigma> V v k \<alpha>"
  shows "sat \<sigma> V v i (Until \<phi> I (And (Prev all \<alpha>) \<psi>)) = sat \<sigma> V v i (Until \<phi> I \<psi>)"
proof -
  have "\<exists>k. j = Suc k \<and> sat \<sigma> V v k \<alpha>"
    if "i \<le> j" "mem I (\<tau> \<sigma> j - \<tau> \<sigma> i)" "\<forall>k \<in> {i ..< j}. sat \<sigma> V v k \<phi>" for j
    using that assms by (cases j; cases "i = j") auto
  then show ?thesis
    by (fastforce simp: interval_all)
qed

lemma sat_Since_left:
  assumes "\<And>k. sat \<sigma> V v k \<psi> \<Longrightarrow> sat \<sigma> V v k \<alpha>"
  shows "sat \<sigma> V v i (Since (And (Once (init_ivl I) \<alpha>) \<phi>) I \<psi>) = sat \<sigma> V v i (Since \<phi> I \<psi>)"
proof -
  have "sat \<sigma> V v k (Once (init_ivl I) \<alpha>)"
    if "j \<le> i" "mem I (\<tau> \<sigma> i - \<tau> \<sigma> j)" "sat \<sigma> V v j \<psi>" "k \<in> {j <.. i}" for j k
    using that assms nat_less_mem_of_init[of k j i j I \<sigma>] by (auto intro!: exI[of _ j])
  then show ?thesis
    by (auto simp del: sat.simps(20))
qed

text \<open>With 0 in the interval, the current time point may be the witness, and the restriction holds for
the other ones.\<close>

lemma sat_strict_since:
  assumes "mem I 0"
  shows "sat \<sigma> V v i (strict_since \<phi> I \<psi>) \<longleftrightarrow>
    (\<exists>j<i. mem I (\<tau> \<sigma> i - \<tau> \<sigma> j) \<and> sat \<sigma> V v j \<psi> \<and> (\<forall>k \<in> {j <.. i}. sat \<sigma> V v k \<phi>))"
proof -
  define A where "A = (\<lambda>j. sat \<sigma> V v j \<psi> \<and> (\<forall>k \<in> {j <.. i}. sat \<sigma> V v k \<phi>))"
  have same: "sat \<sigma> V v i (And \<phi> (Prev (point 0) (Since \<phi> (point 0) \<psi>))) \<longleftrightarrow>
    (\<exists>j<i. \<tau> \<sigma> i \<le> \<tau> \<sigma> j \<and> A j)"
  proof (cases i)
    case (Suc i')
    have "\<tau> \<sigma> i \<le> \<tau> \<sigma> j \<longleftrightarrow> \<tau> \<sigma> i \<le> \<tau> \<sigma> i' \<and> \<tau> \<sigma> i' \<le> \<tau> \<sigma> j" if "j \<le> i'" for j
      using \<tau>_mono[of j i' \<sigma>] \<tau>_mono[of i' i \<sigma>] that Suc by linarith
    moreover have "{j <.. i} = insert i {j <.. i'}" if "j \<le> i'" for j
      using that Suc by auto
    ultimately have "(\<exists>j\<le>i'. \<tau> \<sigma> i \<le> \<tau> \<sigma> j \<and> A j) \<longleftrightarrow>
      sat \<sigma> V v i \<phi> \<and> \<tau> \<sigma> i \<le> \<tau> \<sigma> i' \<and> (\<exists>j\<le>i'. \<tau> \<sigma> i' \<le> \<tau> \<sigma> j \<and>
        sat \<sigma> V v j \<psi> \<and> (\<forall>k \<in> {j <.. i'}. sat \<sigma> V v k \<phi>))"
      by (auto simp: A_def cong: conj_cong)
    with Suc show ?thesis
      by (auto simp: less_Suc_eq_le)
  qed simp
  have disj: "sat \<sigma> V v i (Or \<phi>1 \<phi>2) \<longleftrightarrow> sat \<sigma> V v i \<phi>1 \<or> sat \<sigma> V v i \<phi>2" for \<phi>1 \<phi>2
    by simp
  have split: "mem I n \<longleftrightarrow> n = 0 \<or> memR I 1 \<and> mem (positive I) n" for n
    using assms by (cases "n = 0") (auto elim: memR_antimono)
  have later: "sat \<sigma> V v i (Since \<phi> (positive I) \<psi>) \<longleftrightarrow>
    (\<exists>j<i. mem (positive I) (\<tau> \<sigma> i - \<tau> \<sigma> j) \<and> A j)" if "memR I 1"
    using that by (auto simp: A_def le_less)
  have "sat \<sigma> V v i (strict_since \<phi> I \<psi>) \<longleftrightarrow>
    (\<exists>j<i. \<tau> \<sigma> i \<le> \<tau> \<sigma> j \<and> A j) \<or>
    memR I 1 \<and> (\<exists>j<i. mem (positive I) (\<tau> \<sigma> i - \<tau> \<sigma> j) \<and> A j)"
    by (cases "memR I 1") (simp_all only: strict_since_def Let_def if_True if_False disj same later simp_thms)
  then show ?thesis
    unfolding split A_def by auto
qed

lemma sat_Since_split:
  assumes "mem I 0" "\<And>j. sat \<sigma> V v j \<chi> \<longleftrightarrow> sat \<sigma> V v (Suc j) \<phi> \<and> sat \<sigma> V v j \<psi>"
  shows "sat \<sigma> V v i \<psi> \<or> sat \<sigma> V v i (strict_since \<phi> I \<chi>) \<longleftrightarrow> sat \<sigma> V v i (Since \<phi> I \<psi>)"
  using assms by (fastforce simp: sat_strict_since le_less)

lemma sat_Until_split:
  assumes "mem I 0"
    "\<And>j. sat \<sigma> V v j \<chi> \<longleftrightarrow> sat \<sigma> V v j (Prev all \<phi>) \<and> sat \<sigma> V v j \<psi>"
  shows "sat \<sigma> V v i \<psi> \<or> sat \<sigma> V v i (Until \<phi> I \<chi>) \<longleftrightarrow> sat \<sigma> V v i (Until \<phi> I \<psi>)"
proof -
  have "sat \<sigma> V v j (Prev all \<phi>)" if "i < j" "\<forall>k \<in> {i ..< j}. sat \<sigma> V v k \<phi>" for j
    using that by (cases j) (auto simp: interval_all)
  then show ?thesis
    using assms by (fastforce simp del: sat.simps(14) simp: le_less)
qed

subsubsection \<open>Congruence of constructors\<close>

inductive f_con where
f_con_1_t: "f_con (\<lambda>f1. Formula.Exists t f1)"|
f_con_2_t: "f_con (\<lambda>f1. Formula.Neg f1)" |
f_con_3_t: "f_con (\<lambda>f1. Formula.Since Formula.TT I f1)" |
f_con_4_t: "f_con (\<lambda>f1. Formula.Until Formula.TT I f1)"|
f_con_5_t: "f_con (\<lambda>f1. Formula.Next I f1)"|
f_con_6_t: "f_con (\<lambda>f1. Formula.Prev I f1)"

lemma sub_1: "f_con P \<Longrightarrow> (\<And>v i. Formula.sat \<sigma> V v i (project \<alpha>) = Formula.sat \<sigma> V v i (project \<beta>)) 
  \<Longrightarrow> Formula.sat \<sigma> V v i (P (project \<alpha>)) = Formula.sat \<sigma> V v i (P (project \<beta>))"
proof(induction P arbitrary: v rule:f_con.induct)
case f_con_1_t
  then show ?case by simp
next
  case (f_con_6_t I)
  then show ?case by (simp split:nat.splits)
qed simp_all

inductive f_conr where
f_conr_1_t: "f_conr (\<lambda>f1. Exists t f1)"|
f_conr_2_t: "f_conr (\<lambda>f1. Neg f1)" |
f_conr_3_t: "f_conr (\<lambda>f1. Once I f1)"|
f_conr_4_t: "f_conr (\<lambda>f1. Eventually I f1)" |
f_conr_5_t: "f_conr (\<lambda>f1. Next I f1)"|
f_conr_6_t: "f_conr (\<lambda>f1. Prev I f1)"

inductive trans where
trans1: "trans (\<lambda>f1. Exists t f1) (\<lambda>f1. Formula.Exists t f1)" |
trans2: "trans (\<lambda>f1. Neg f1) (\<lambda>f1. Formula.Neg f1)" |
trans3: "trans (\<lambda>f1. Once I f1) (\<lambda>f1. Formula.Since Formula.TT I f1)"|
trans4: "trans (\<lambda>f1. Eventually I f1)  (\<lambda>f1. Formula.Until Formula.TT I f1)" |
trans5: "trans (\<lambda>f1. Next I f1) (\<lambda>f1. Formula.Next I f1)"|
trans6: "trans (\<lambda>f1. Prev I f1) (\<lambda>f1. Formula.Prev I f1)"

lemma trans1: "trans P P' \<Longrightarrow> f_conr P \<and> f_con P' "
proof(induction P P' rule: trans.induct)
  case trans1
  then show ?case using f_conr_1_t f_con_1_t by auto
next
  case trans2
  then show ?case using f_conr_2_t f_con_2_t by auto
next
  case (trans3 I)
  then show ?case using f_conr_3_t f_con_3_t by auto
next
case (trans4 I)
  then show ?case using f_conr_4_t f_con_4_t by auto
next
  case (trans5 I)
  then show ?case using f_conr_5_t f_con_5_t by auto
next
  case (trans6 I)
  then show ?case using f_conr_6_t f_con_6_t by auto
qed

lemma trans2: "trans P P' \<Longrightarrow> project (P r) = P' (project r)"
  by(induction P P' rule:trans.induct; simp add: once_def eventually_def)

lemma trans3: "f_conr P \<Longrightarrow> \<exists>P'. trans P P'"
  using f_conr.simps trans.trans1 trans.trans2 trans3 trans4 trans5 trans6  by metis

lemma rsub_1: "f_conr P \<Longrightarrow> (\<And>v i. sat \<sigma> V v i \<alpha> = sat \<sigma> V v i \<beta>) \<Longrightarrow> sat \<sigma> V v i (P \<alpha>) = sat \<sigma> V v i (P \<beta>)"
proof -
  assume A: "f_conr P" "(\<And>v i. sat \<sigma> V v i \<alpha> = sat \<sigma> V v i \<beta>)"
  then obtain P2 where P2: "trans P P2" using trans3[OF A(1)] by auto
  have L1: "f_con P2" using trans1[OF P2] by auto
  have L2:"(\<And>v i. Formula.sat \<sigma> V v i (project \<alpha>) = Formula.sat \<sigma> V v i (project \<beta>))" 
    using A(2) sat_project by simp
  have "sat \<sigma> V v i (P \<alpha>) = Formula.sat \<sigma> V v i (P2 (project \<alpha>))"
    by (simp add: sat_project flip: Rewriting.trans2[OF P2])
  also have "\<dots> = Formula.sat \<sigma> V v i (P2 (project \<beta>))"
    by (rule sub_1[OF L1 L2])
  also have "\<dots> = sat \<sigma> V v i (P \<beta>)"
    by (simp add: sat_project flip: Rewriting.trans2[OF P2])
  finally show ?thesis .
qed


inductive f_con2 where
f_con2_1_t: "f_con2 (\<lambda>f1 f2. Formula.Or f1 f2)" |
f_con2_2_t: "f_con2 (\<lambda>f1 f2. Formula.And f1 f2)" |
f_con2_3_t: "f_con2 (\<lambda>f1 f2. Formula.Release f1 I f2)"|
f_con2_4_t: "f_con2 (\<lambda>f1 f2. Formula.Trigger f1 I f2)" |
f_con2_5_t: "f_con2 (\<lambda>f1 f2. Formula.Since f1 I f2)"|
f_con2_6_t: "f_con2 (\<lambda>f1 f2. Formula.Until f1 I f2)"

lemma sub_2: "f_con2 P 
  \<Longrightarrow> (\<And>v i. Formula.sat \<sigma> V v i (project a1) = Formula.sat \<sigma> V v i (project b1)) 
  \<Longrightarrow> (\<And>v i. Formula.sat \<sigma> V v i (project a2) = Formula.sat \<sigma> V v i (project b2)) 
  \<Longrightarrow> Formula.sat \<sigma> V v i (P (project a1) (project a2)) = Formula.sat \<sigma> V v i (P (project b1) (project b2))"
  by(induction P rule:f_con2.induct;auto)

inductive f_conr2 where
f_conr2_1_t: "f_conr2 (\<lambda>f1 f2. Or f1 f2)" |
f_conr2_2_t: "f_conr2 (\<lambda>f1 f2. And f1 f2)" |
f_conr2_3_t: "f_conr2 (\<lambda>f1 f2. Release f1 I f2)"|
f_conr2_4_t: "f_conr2 (\<lambda>f1 f2. Trigger f1 I f2)" |
f_conr2_5_t: "f_conr2 (\<lambda>f1 f2. Since f1 I f2)"|
f_conr2_6_t: "f_conr2 (\<lambda>f1 f2. Until f1 I f2)"

inductive trans2 where
trans2_1: "trans2 (\<lambda>f1 f2. Or f1 f2)  (\<lambda>f1 f2. Formula.Or f1 f2)" |
trans2_2: "trans2 (\<lambda>f1 f2. And f1 f2) (\<lambda>f1 f2. Formula.And f1 f2)" |
trans2_3: "trans2 (\<lambda>f1 f2. Release f1 I f2) (\<lambda>f1 f2. Formula.Release f1 I f2)"|
trans2_4: "trans2 (\<lambda>f1 f2. Trigger f1 I f2) (\<lambda>f1 f2. Formula.Trigger f1 I f2)" |
trans2_5: "trans2 (\<lambda>f1 f2. Since f1 I f2) (\<lambda>f1 f2. Formula.Since f1 I f2)"|
trans2_6: "trans2 (\<lambda>f1 f2. Until f1 I f2) (\<lambda>f1 f2. Formula.Until f1 I f2)"

lemma trans2_1: "trans2 P P' \<Longrightarrow> f_conr2 P \<and> f_con2 P' "
  unfolding f_con2.simps f_conr2.simps trans2.simps by auto

lemma trans2_2: "trans2 P P' \<Longrightarrow> project (P r r2) = P' (project r) (project r2)"
  by (induction P P' rule:trans2.induct;simp)

lemma trans2_3: "f_conr2 P \<Longrightarrow> \<exists>P'. trans2 P P'"
  by (induction P rule: f_conr2.induct) (blast intro: trans2.intros)+

inductive f_con_agg where
f_con_agg_1_t: "f_con_agg (\<lambda>f1. Formula.Agg n1 op n2 t f1)"

lemma sub_agg: "f_con_agg P \<Longrightarrow> (\<And>v i. Formula.sat \<sigma> V v i (project \<alpha>) = Formula.sat \<sigma> V v i (project \<beta>)) \<Longrightarrow> fv (project \<alpha>) = fv (project \<beta>)
                          \<Longrightarrow> Formula.sat \<sigma> V v i (P (project \<alpha>)) = Formula.sat \<sigma> V v i (P (project \<beta>))"
proof(induction P rule: f_con_agg.induct)
  case (f_con_agg_1_t n1 op n2 t)
  then show ?case by simp
qed

inductive f_conr_agg where
f_conr_agg_t: "f_conr_agg (\<lambda>f1. Agg n1 op n2 t f1)"

inductive trans_agg where
trans_agg_1: "trans_agg (\<lambda>f1. Agg n1 op n2 t f1) (\<lambda>f1. Formula.Agg n1 op n2 t f1)"

lemma trans_agg_1: "trans_agg P P' \<Longrightarrow> f_conr_agg P \<and> f_con_agg P' "
  using f_con_agg.simps f_conr_agg.simps trans_agg.simps by blast

lemma trans_agg_2: "trans_agg P P' \<Longrightarrow> project (P r) = P' (project r)"
  by (induction P P' rule:trans_agg.induct;simp)

lemma trans_agg_3: "f_conr_agg P \<Longrightarrow> \<exists>P'. trans_agg P P'"
  by (induction P rule: f_conr_agg.induct) (blast intro: trans_agg.intros)

lemma rsub_agg: "f_conr_agg P \<Longrightarrow> (\<And>v i. sat \<sigma> V v i a = sat \<sigma> V v i b) 
  \<Longrightarrow> fv (project a) = fv (project b)
  \<Longrightarrow> sat \<sigma> V v i (P a) = sat \<sigma> V v i (P b)"
proof -
  assume A: "f_conr_agg P" "(\<And>v i. sat \<sigma> V v i a = sat \<sigma> V v i b)" 
    "fv (project a) = fv (project b) "
  then obtain P2 where P2: "trans_agg P P2" using trans_agg_3[OF A(1)] by auto
  moreover have L1: "f_con_agg P2" using trans_agg_1[OF P2] by auto
  moreover have L2:"(\<And>v i. Formula.sat \<sigma> V v i (project a) = Formula.sat \<sigma> V v i (project b))" 
    using A(2) by (simp add: sat_project)
  ultimately show ?thesis
    using Rewriting.trans_agg_2 sub_agg[OF L1 L2 A(3)]
    by (metis (mono_tags, lifting) sat_project)
qed

subsubsection \<open>Preservation of the semantics\<close>

lemma nfv_rewrite[simp]: "nfv (rewrite \<alpha> t) = nfv \<alpha>"
  unfolding nfv_project[symmetric] Formula.nfv_def rewrite_fv[symmetric] ..

lemma preds_shiftI[simp]: "preds (shiftI k \<phi>) = preds \<phi>"
  by (induction \<phi> arbitrary: k) (auto simp: fv_regex_alt regex.set_map)

lemma preds_TT[simp]: "preds Formula.TT = {}"
  by (simp add: Formula.TT_def)

lemma preds_conj_left[simp]: "preds (project (conj_left \<gamma> \<beta>)) = preds (project \<gamma>) \<union> preds (project \<beta>)"
  by (induction \<gamma> \<beta> rule: conj_left.induct) auto

lemma preds_conj_ord[simp]: "preds (project (conj_ord \<alpha> \<phi>)) = preds (project \<alpha>) \<union> preds (project \<phi>)"
  by (auto simp: conj_ord_def)

lemma preds_trig0[simp]: "preds (project (trig0 \<beta> I \<gamma>)) = preds (project \<beta>) \<union> preds (project \<gamma>)"
proof -
  have "(frz_name [\<beta>, \<gamma>], nfv \<gamma>) \<notin> preds (project \<beta>)"
    by (simp add: frz_name_fresh)
  then show ?thesis
    by (auto simp: trig0_def Let_def nfv_project)
qed

lemma preds_rel_ff[simp]: "preds (project (rel_ff \<alpha> \<beta> I \<gamma>)) =
    preds (project \<alpha>) \<union> preds (project \<beta>) \<union> preds (project \<gamma>)"
proof -
  have "(frz_name [\<alpha>, \<beta>, \<gamma>], nfv \<gamma>) \<notin> preds (project \<alpha>)"
    "(frz_name [\<alpha>, \<beta>, \<gamma>], nfv \<gamma>) \<notin> preds (project \<beta>)"
    by (simp_all add: frz_name_fresh)
  then show ?thesis
    by (auto simp: rel_ff_def Let_def nfv_project)
qed

lemma preds_trig_ff[simp]: "preds (project (trig_ff \<alpha> \<beta> I \<gamma>)) =
    preds (project \<alpha>) \<union> preds (project \<beta>) \<union> preds (project \<gamma>)"
proof -
  have "(frz_name [\<alpha>, \<beta>, \<gamma>], nfv \<gamma>) \<notin> preds (project \<alpha>)"
    "(frz_name [\<alpha>, \<beta>, \<gamma>], nfv \<gamma>) \<notin> preds (project \<beta>)"
    by (simp_all add: frz_name_fresh)
  then show ?thesis
    by (auto simp: trig_ff_def Let_def nfv_project)
qed

lemma preds_strict_since[simp]: "preds (project (strict_since \<phi> I \<psi>)) = preds (project \<phi>) \<union> preds (project \<psi>)"
  by (auto simp: strict_since_def Let_def)

lemma preds_guard: "preds (project (guard V \<phi>)) \<subseteq> preds (project \<phi>)"
  by (induction V \<phi> rule: guard.induct) auto

lemma preds_rewrite[simp]: "preds (project (rewrite \<phi> t)) = preds (project \<phi>)"
proof (induction \<phi> t rule: rewrite.induct)
  case (14 \<phi> I \<psi> t)
  then show ?case
    using preds_guard[of "rr True \<phi> - rr True \<psi>" \<phi>] preds_guard[of "rr True \<psi> - rr True \<phi>" \<psi>]
    by (auto simp: Let_def once_def nfv_project frz_name_fresh)
next
  case (15 \<phi> I \<psi> t)
  then show ?case
    using preds_guard[of "rr True \<phi> - rr True \<psi>" \<phi>] by (auto simp: Let_def nfv_project frz_name_fresh)
next
  case (31 I r t)
  then show ?case by (simp add: fv_regex_alt regex.set_map)
next
  case (32 I r t)
  then show ?case by (simp add: fv_regex_alt regex.set_map)
qed (simp_all add: Let_def nfv_project project_shift once_def eventually_def historically_def
  always_def frz_name_fresh Un_Diff Un_ac split: if_splits)

lemma sat_fun_upd_fresh[simp]: "p \<notin> preds (project \<phi>) \<Longrightarrow> sat \<sigma> (V(p \<mapsto> X)) v i \<phi> = sat \<sigma> V v i \<phi>"
  unfolding sat_project[symmetric]
  by (rule not_contains_pred_sat) (auto dest: contains_pred_preds)

lemma sat_frz_atom[simp]: "nfv \<alpha> = n \<Longrightarrow>
  sat \<sigma> (V((q, n) \<mapsto> \<lambda>w j. sat \<sigma> V w i \<alpha>)) v k (frz_atom q n) = sat \<sigma> V v i \<alpha>"
  unfolding sat_project[symmetric]
  by (auto simp: frz_atom_def fv_project comp_def dest!: fvi_less_nfv_r intro!: Formula.sat_fv_cong)

lemma sat_is_FF: "is_FF \<phi> \<Longrightarrow> \<not> sat \<sigma> V v i \<phi>"
  by (auto simp: is_FF_def split: formula.splits Formula.trm.splits)

lemma sat_conj_left[simp]: "sat \<sigma> V v i (conj_left \<gamma> \<beta>) = (sat \<sigma> V v i \<gamma> \<and> sat \<sigma> V v i \<beta>)"
  by (induction \<gamma> \<beta> rule: conj_left.induct) auto

lemma sat_conj_ord[simp]: "sat \<sigma> V v i (conj_ord \<alpha> \<phi>) = (sat \<sigma> V v i \<alpha> \<and> sat \<sigma> V v i \<phi>)"
  by (auto simp: conj_ord_def)

lemma sat_let_atom[simp]: "nfv \<alpha> = n \<Longrightarrow>
  sat \<sigma> (V((q, n) \<mapsto> \<lambda>w j. sat \<sigma> V w j \<alpha>)) v k (frz_atom q n) = sat \<sigma> V v k \<alpha>"
  unfolding sat_project[symmetric]
  by (auto simp: frz_atom_def fv_project comp_def dest!: fvi_less_nfv_r intro!: Formula.sat_fv_cong)

lemma sat_trig0[simp]: "sat \<sigma> V v i (trig0 \<beta> I \<gamma>) = sat \<sigma> V v i (Trigger \<beta> I \<gamma>)"
proof (cases "mem I 0 \<and> \<not> safe_left \<beta>")
  case True
  let ?q = "frz_name [\<beta>, \<gamma>]"
  let ?g = "frz_atom ?q (nfv \<gamma>)"
  have "(?q, nfv \<gamma>) \<notin> preds (project \<beta>)"
    by (simp add: frz_name_fresh)
  then have shared: "sat \<sigma> V v i (Let ?q \<gamma> (Trigger (conj_left ?g \<beta>) I ?g)) =
    sat \<sigma> V v i (Trigger (conj_left \<gamma> \<beta>) I \<gamma>)"
    by simp
  have "sat \<sigma> V v i (Trigger (conj_left \<gamma> \<beta>) I \<gamma>) = sat \<sigma> V v i (Trigger (And \<gamma> \<beta>) I \<gamma>)"
    by simp
  also have "\<dots> = sat \<sigma> V v i (Trigger \<beta> I \<gamma>)"
    using sat_trigger_conj_0[of I \<sigma> V v i "project \<gamma>" "project \<beta>"] True
    unfolding sat_project[symmetric] by simp
  finally have copy: "sat \<sigma> V v i (Trigger (conj_left \<gamma> \<beta>) I \<gamma>) = sat \<sigma> V v i (Trigger \<beta> I \<gamma>)" .
  show ?thesis
  proof (cases "shareable \<gamma>")
    assume s: "shareable \<gamma>"
    have "trig0 \<beta> I \<gamma> = Let ?q \<gamma> (Trigger (conj_left ?g \<beta>) I ?g)"
      unfolding trig0_def using True s by (simp add: Let_def)
    then show ?thesis
      by (simp only: shared copy)
  next
    assume s: "\<not> (shareable \<gamma>)"
    have "trig0 \<beta> I \<gamma> = Trigger (conj_left \<gamma> \<beta>) I \<gamma>"
      using True s by (simp only: trig0_def simp_thms if_True if_not_P[OF s] if_False)
    then show ?thesis
      by (simp only: copy)
  qed
next
  case False
  show ?thesis
    by (simp only: trig0_def if_not_P[OF False] if_False)
qed

lemma sat_rel_ff[simp]: "sat \<sigma> V v i (rel_ff \<alpha> \<beta> I \<gamma>) = sat \<sigma> V v i (And \<alpha> (Release (And \<gamma> \<beta>) I \<gamma>))"
proof (cases "shareable \<gamma>")
  case True
  let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
  have fresh: "(?q, nfv \<gamma>) \<notin> preds (project \<alpha>)" "(?q, nfv \<gamma>) \<notin> preds (project \<beta>)"
    by (simp_all add: frz_name_fresh)
  have "rel_ff \<alpha> \<beta> I \<gamma> = Let ?q \<gamma> (And \<alpha> (Release (And (frz_atom ?q (nfv \<gamma>)) \<beta>) I (frz_atom ?q (nfv \<gamma>))))"
    unfolding rel_ff_def using True by (simp add: Let_def)
  then show ?thesis
    using fresh by simp
next
  case False
  then show ?thesis
    by (simp only: rel_ff_def if_not_P[OF False] if_False)
qed

lemma sat_trig_ff[simp]: "sat \<sigma> V v i (trig_ff \<alpha> \<beta> I \<gamma>) = sat \<sigma> V v i (And \<alpha> (Trigger (And \<gamma> \<beta>) I \<gamma>))"
proof (cases "shareable \<gamma>")
  case True
  let ?q = "frz_name [\<alpha>, \<beta>, \<gamma>]"
  have fresh: "(?q, nfv \<gamma>) \<notin> preds (project \<alpha>)" "(?q, nfv \<gamma>) \<notin> preds (project \<beta>)"
    by (simp_all add: frz_name_fresh)
  have "trig_ff \<alpha> \<beta> I \<gamma> = Let ?q \<gamma> (And \<alpha> (Trigger (And (frz_atom ?q (nfv \<gamma>)) \<beta>) I (frz_atom ?q (nfv \<gamma>))))"
    unfolding trig_ff_def using True by (simp add: Let_def)
  then show ?thesis
    using fresh by simp
next
  case False
  then show ?thesis
    by (simp only: trig_ff_def if_not_P[OF False] if_False)
qed

lemma sat_guard: "sat \<sigma> V v i \<phi> \<Longrightarrow> sat \<sigma> V v i (guard V' \<phi>)"
  by (induction V' \<phi> rule: guard.induct) auto

text \<open>The two operands that a split shares.\<close>

lemma sat_share2:
  fixes \<alpha> \<beta> \<gamma>
  defines "q \<equiv> frz_name [\<alpha>, \<beta>, \<gamma>]"
  defines "a \<equiv> frz_atom q (nfv \<alpha>)"
  defines "q' \<equiv> frz_name [a, \<beta>, \<gamma>]"
  defines "b \<equiv> frz_atom q' (nfv \<beta>)"
  assumes \<alpha>': "\<And>v i. sat \<sigma> V v i \<alpha>' = sat \<sigma> V v i \<alpha>" and \<beta>': "\<And>V v i. sat \<sigma> V v i \<beta>' = sat \<sigma> V v i \<beta>"
    and n: "nfv \<alpha>' = nfv \<alpha>" "nfv \<beta>' = nfv \<beta>"
    and \<psi>: "\<And>V v i. sat \<sigma> V v i \<psi> \<longleftrightarrow> sat \<sigma> V v i a \<and> sat \<sigma> V v i \<chi>"
    and \<chi>: "\<And>W. (\<And>v i. sat \<sigma> W v i b = sat \<sigma> V v i \<beta>) \<Longrightarrow> (\<And>v i. sat \<sigma> W v i \<gamma> = sat \<sigma> V v i \<gamma>) \<Longrightarrow>
      sat \<sigma> W v i \<chi> = sat \<sigma> V v i \<chi>'"
  shows "sat \<sigma> V v i (Let q \<alpha>' (Let q' \<beta>' \<psi>)) = sat \<sigma> V v i (And \<alpha> \<chi>')"
proof -
  let ?V = "V((q, nfv \<alpha>) \<mapsto> \<lambda>w j. sat \<sigma> V w j \<alpha>)"
  let ?W = "?V((q', nfv \<beta>) \<mapsto> \<lambda>w j. sat \<sigma> V w j \<beta>)"
  have q: "(q, n) \<notin> preds (project \<beta>)" "(q, n) \<notin> preds (project \<gamma>)" for n
    by (simp_all add: q_def frz_name_fresh)
  have q': "(q', n) \<notin> preds (project a)" "(q', n) \<notin> preds (project \<gamma>)" for n
    unfolding q'_def by (rule frz_name_fresh, simp)+
  have a: "sat \<sigma> ?W v i a = sat \<sigma> V v i \<alpha>" for v i
    using q' by (simp del: fun_upd_apply) (simp add: a_def)
  have "sat \<sigma> ?W v i \<chi> = sat \<sigma> V v i \<chi>'"
    using q q' sat_let_atom[of \<beta> _ \<sigma> ?V q']
    by (intro \<chi>) (simp_all add: b_def del: fun_upd_apply)
  then show ?thesis
    using q a by (simp add: \<alpha>' \<beta>' n \<psi> nfv_project del: fun_upd_apply)
qed

lemma sat_rewrite: "sat \<sigma> V v i (rewrite r t) = sat \<sigma> V v i r"
proof(induction r t arbitrary: V v i rule: rewrite.induct)
  case (1 \<alpha> \<beta> \<gamma> t)
  then show ?case
    by (auto simp: Let_def frz_name_fresh)
next
  case (2 \<alpha> \<beta> I \<gamma> t)
  then show ?case
    by (simp add: Let_def frz_name_fresh ball_conj_distrib sat_is_FF cong: conj_cong)
next
  case (3 \<alpha> \<beta> I \<gamma> t)
  then show ?case
    by (simp add: Let_def frz_name_fresh ball_conj_distrib sat_is_FF cong: conj_cong)
next
  case (4 \<alpha> t \<beta>)
  then show ?case
  proof(cases "prop_cond \<alpha> \<beta>")
    case True
    moreover have obs: "project (shiftI_r 0 \<alpha>) = shiftI 0 (project \<alpha>)" 
      by (rule project_shift[of 0])
    ultimately show ?thesis
      using 4(1)[OF True] sat_main_4 by (simp add: sat_project[symmetric] obs)
  next
    case False
    then show ?thesis
      using 4(2,3)[OF False] by simp
  qed
next
  case (5 \<alpha> \<beta> t)
  then show ?case
    by (auto simp: Let_def frz_name_fresh)
next
  case (6 \<alpha> \<beta> I \<gamma> t)
  let ?c = "prop_cond \<alpha> (Since \<beta> I \<gamma>) \<and> frz_ok \<alpha> (Since \<beta> I \<gamma>)"
  consider (split) "?c" "split_0 False \<beta> I \<gamma>" | (freeze) "?c" "\<not> split_0 False \<beta> I \<gamma>" | (none) "\<not> ?c"
    by blast
  then show ?case
  proof cases
    case split
    then have "mem I 0"
      by (simp add: split_0_def)
    note IH = "6.IH"(1)[OF split(1)] "6.IH"(2,3,4)[OF split(1) refl refl refl split(2) refl refl]
    let ?b = "frz_atom (frz_name [frz_atom (frz_name [\<alpha>, \<beta>, \<gamma>]) (nfv \<alpha>), \<beta>, \<gamma>]) (nfv \<beta>)"
    have eq: "sat \<sigma> V v i \<gamma> \<or> sat \<sigma> V v i (strict_since ?b I (rewrite (And (Next all ?b) \<gamma>) Same)) \<longleftrightarrow>
      sat \<sigma> V v i (Since ?b I \<gamma>)" for V v i
      by (rule sat_Since_split[OF \<open>mem I 0\<close>]) (simp add: IH(4) interval_all cong: nat.case_cong)
    show ?thesis
      unfolding rewrite.simps(6) Let_def if_P[OF split(1)] if_P[OF split(2)]
    proof (rule sat_share2[where \<chi>="Since ?b I \<gamma>"], goal_cases)
      case (5 V v i)
      then show ?case
        by (simp only: IH(3) sat.simps(10,11) eq[symmetric]) blast
    qed (simp_all add: IH(1,2))
  next
    case freeze
    then show ?thesis
      using "6.IH"(1,5,6,7)
      by (simp add: Let_def frz_name_fresh ball_conj_distrib cong: conj_cong)
  next
    case none
    then show ?thesis
      using "6.IH"(8,9) by (auto simp del: rewrite.simps(14))
  qed
next
  case (7 \<alpha> \<beta> I \<gamma> t)
  let ?c = "prop_cond \<alpha> (Until \<beta> I \<gamma>) \<and> frz_ok \<alpha> (Until \<beta> I \<gamma>)"
  consider (split) "?c" "split_0 True \<beta> I \<gamma>" | (freeze) "?c" "\<not> split_0 True \<beta> I \<gamma>" | (none) "\<not> ?c"
    by blast
  then show ?case
  proof cases
    case split
    then have "mem I 0"
      by (simp add: split_0_def)
    note IH = "7.IH"(1)[OF split(1)] "7.IH"(2,3,4)[OF split(1) refl refl refl split(2) refl refl]
    let ?b = "frz_atom (frz_name [frz_atom (frz_name [\<alpha>, \<beta>, \<gamma>]) (nfv \<alpha>), \<beta>, \<gamma>]) (nfv \<beta>)"
    have eq: "sat \<sigma> V v i \<gamma> \<or> sat \<sigma> V v i (Until ?b I (rewrite (And (Prev all ?b) \<gamma>) Same)) \<longleftrightarrow>
      sat \<sigma> V v i (Until ?b I \<gamma>)" for V v i
      by (rule sat_Until_split[OF \<open>mem I 0\<close>]) (simp add: IH(4) interval_all cong: nat.case_cong)
    show ?thesis
      unfolding rewrite.simps(7) Let_def if_P[OF split(1)] if_P[OF split(2)]
    proof (rule sat_share2[where \<chi>="Until ?b I \<gamma>"], goal_cases)
      case (5 V v i)
      then show ?case
        by (simp only: IH(3) sat.simps(10,11) eq[symmetric]) blast
    qed (simp_all add: IH(1,2))
  next
    case freeze
    then show ?thesis
      using "7.IH"(1,5,6,7)
      by (simp add: Let_def frz_name_fresh ball_conj_distrib cong: conj_cong)
  next
    case none
    then show ?thesis
      using "7.IH"(8,9) by (auto simp del: rewrite.simps(15))
  qed
next
  case (8 \<alpha> I \<beta> t)
  then show ?case
    by (auto simp: Let_def frz_name_fresh)
next
  case (9 \<alpha> I \<beta> t)
  then show ?case
    by (auto simp: Let_def frz_name_fresh)
next
  case (10 \<alpha> I \<beta> t)
  then show ?case
    by (auto simp: Let_def frz_name_fresh)
next
  case (11 \<alpha> I \<beta> t)
  then show ?case
    by (auto simp: Let_def frz_name_fresh)
next
  case (12 \<alpha> I \<beta> t)
  then show ?case
    by (auto split: nat.splits)
next
  case (13 \<alpha> I \<beta> t)
  then show ?case by (auto simp add: )
next
  case (14 \<phi> I \<psi> t)
  let ?\<chi> = "Since \<phi> I \<psi>"
  consider (right) "right_push ?\<chi> I \<phi> \<psi>" | (left) "\<not> right_push ?\<chi> I \<phi> \<psi>" "left_push \<phi> I \<psi>"
    | (none) "\<not> right_push ?\<chi> I \<phi> \<psi>" "\<not> left_push \<phi> I \<psi>"
    by blast
  then show ?case
  proof cases
    case right
    then have "\<not> mem I 0"
      by (simp add: right_push_def)
    note eq = sat_Since_right[OF this, of \<sigma> V v \<phi> _ i \<psi>]
    show ?thesis
      using right "14.IH"(1-4) eq[of \<phi>] eq[OF sat_guard]
      by (simp add: Let_def frz_name_fresh)
  next
    case left
    note eq = sat_Since_left[of \<sigma> V v \<psi> _ i I \<phi>]
    show ?thesis
      using left "14.IH"(5-8) eq[of \<psi>] eq[OF sat_guard]
      by (simp add: Let_def frz_name_fresh)
  next
    case none
    then show ?thesis
      using "14.IH"(9,10) by simp
  qed
next
  case (15 \<phi> I \<psi> t)
  show ?case
  proof (cases "right_push (Until \<phi> I \<psi>) I \<phi> \<psi>")
    case True
    then have "\<not> mem I 0"
      by (simp add: right_push_def)
    note eq = sat_Until_right[OF this, of \<sigma> V v \<phi> _ i \<psi>]
    show ?thesis
      using True "15.IH"(1-4) eq[of \<phi>] eq[OF sat_guard]
      by (simp add: Let_def frz_name_fresh cong: nat.case_cong)
  next
    case False
    then show ?thesis
      using "15.IH"(5,6) by simp
  qed
next
  case (21 y \<omega> b' f \<phi> t)
  have "sat \<sigma> V v i (Agg y \<omega> b' f (rewrite \<phi> Same)) = sat \<sigma> V v i (Agg y \<omega> b' f \<phi>)"
    by (rule rsub_agg[OF f_conr_agg_t]) (simp_all add: 21 flip: rewrite_fv)
  then show ?case
    by simp
next
  case (22 I \<phi> t)
  have "sat \<sigma> V v i (Prev I (rewrite \<phi> Same)) = sat \<sigma> V v i (Prev I \<phi>)"
    by (rule rsub_1[OF f_conr_6_t]) (simp add: 22)
  then show ?case
    by simp
next
  case (31 I r t)
  then show ?case by (simp add: regex.map_comp o_def match_map_regex_cong cong: regex.map_cong)
next
  case (32 I r t)
  then show ?case by (simp add: regex.map_comp o_def match_map_regex_cong cong: regex.map_cong)
qed (simp only: rewrite.simps; auto)+

definition "rrewrite \<phi> = project (rewrite (embed \<phi>) Same)"

lemma final_sat: "\<langle>\<sigma>, V, v, i\<rangle> \<Turnstile> rrewrite \<phi> \<longleftrightarrow> \<langle>\<sigma>, V, v, i\<rangle> \<Turnstile> \<phi>"
  unfolding sat_project sat_rewrite rrewrite_def
  unfolding sat_embed[symmetric]
  by simp

lemma rrewrite_fvi:
  "Formula.fvi b (rrewrite \<phi>) = Formula.fvi b \<phi>"
  unfolding rrewrite_def by (auto simp: rewrite_fv[symmetric] project_embed)

lemma rrewrite_nfv:
  "Formula.nfv (rrewrite \<phi>) = Formula.nfv \<phi>"
  unfolding Formula.nfv_def rrewrite_fvi ..

end

text \<open>As simplification rules, these two equations would unfold every since and until.\<close>

declare rewrite.simps(14,15)[simp del]


subsection \<open>Simplification of terms\<close>

definition st where
  "st t = (if Formula.fv_trm t = {} then Formula.Const (Formula.eval_trm [] t) else t)"

lemma eval_st:
  "Formula.eval_trm v (st t) = Formula.eval_trm v t"
  unfolding st_def by (induction t) auto

fun simplify_terms where
  "simplify_terms (Formula.Pred r ts) = Formula.Pred r (map st ts)"
| "simplify_terms (Formula.Let p \<phi> \<psi>) = Formula.Let p (simplify_terms \<phi>) (simplify_terms \<psi>)"
| "simplify_terms (Formula.Frz p \<phi> \<psi>) = Formula.Frz p (simplify_terms \<phi>) (simplify_terms \<psi>)"
| "simplify_terms (Formula.LetPast p \<phi> \<psi>) = Formula.LetPast p (simplify_terms \<phi>) (simplify_terms \<psi>)"
| "simplify_terms (Formula.Eq t1 t2) = Formula.Eq (st t1) (st t2)"
| "simplify_terms (Formula.Less t1 t2) = Formula.Less (st t1) (st t2)"
| "simplify_terms (Formula.LessEq t1 t2) = Formula.LessEq (st t1) (st t2)"
| "simplify_terms (Formula.Neg \<phi>) = Formula.Neg (simplify_terms \<phi>)"
| "simplify_terms (Formula.Or \<phi> \<psi>) = Formula.Or (simplify_terms \<phi>) (simplify_terms \<psi>)"
| "simplify_terms (Formula.And \<phi> \<psi>) = Formula.And (simplify_terms \<phi>) (simplify_terms \<psi>)"
| "simplify_terms (Formula.Ands l) = Formula.Ands (map simplify_terms l)"
| "simplify_terms (Formula.Exists t \<phi>) = Formula.Exists t (simplify_terms \<phi>)"
| "simplify_terms (Formula.Agg y \<omega> tys f \<phi>) = Formula.Agg y \<omega> tys f (simplify_terms \<phi>)"
| "simplify_terms (Formula.Prev I \<phi>) = Formula.Prev I (simplify_terms \<phi>)"
| "simplify_terms (Formula.Next I \<phi>) = Formula.Next I (simplify_terms \<phi>)"
| "simplify_terms (Formula.Since \<phi> I \<psi>) = Formula.Since (simplify_terms \<phi>) I (simplify_terms \<psi>)"
| "simplify_terms (Formula.Until \<phi> I \<psi>) = Formula.Until (simplify_terms \<phi>) I (simplify_terms \<psi>)"
| "simplify_terms (Formula.Trigger \<phi> I \<psi>) = Formula.Trigger (simplify_terms \<phi>) I (simplify_terms \<psi>)"
| "simplify_terms (Formula.Release \<phi> I \<psi>) = Formula.Release (simplify_terms \<phi>) I (simplify_terms \<psi>)"
| "simplify_terms (Formula.MatchP I r) = Formula.MatchP I (regex.map_regex simplify_terms r)"
| "simplify_terms (Formula.MatchF I r) = Formula.MatchF I (regex.map_regex simplify_terms r)"
| "simplify_terms (Formula.TP t) = Formula.TP (st t)"
| "simplify_terms (Formula.TS t) = Formula.TS (st t)"
| "simplify_terms (Formula.LetRec p \<phi> \<psi>) = Formula.LetRec p (simplify_terms \<phi>) (simplify_terms \<psi>)"

lemma st_fvi:
  "Formula.fvi_trm b (st a) = Formula.fvi_trm b a"
  unfolding st_def
  by(induction a) auto

lemma simplify_terms_fvi:
  "Formula.fvi b (simplify_terms \<phi>) = Formula.fvi b \<phi>"
  by(induction \<phi> arbitrary: b rule:simplify_terms.induct) (auto simp:st_fvi fv_regex_alt regex.set_map)

lemma simplify_terms_nfv:
  "Formula.nfv (simplify_terms \<phi>) = Formula.nfv \<phi>" 
    unfolding Formula.nfv_def simplify_terms_fvi by auto

lemma simplify_terms_sat:
  "Formula.sat \<sigma> V v i (simplify_terms f) = Formula.sat \<sigma> V v i f"
proof(induction f arbitrary: V v i rule:simplify_terms.induct)
  case (1 r ts)
  then show ?case by(auto simp: comp_def eval_st split:option.splits)
next
  case (2 p \<phi> \<psi>)
  then show ?case unfolding simplify_terms.simps Formula.sat.simps 2 simplify_terms_nfv by auto
next
  case (3 p \<phi> \<psi>)
  then show ?case unfolding simplify_terms.simps Formula.sat.simps 3 simplify_terms_nfv by auto
next
  case (4 p \<phi> \<psi>)
  then show ?case unfolding simplify_terms.simps Formula.sat.simps 4 simplify_terms_nfv by auto
next
  case (24 p \<gamma> \<phi> \<psi>)
  then show ?case unfolding simplify_terms.simps Formula.sat.simps 24 simplify_terms_nfv by auto
qed (auto simp:eval_st match_map_regex_cong simplify_terms_fvi split:nat.splits)


subsection \<open>Pushing negations\<close>

text \<open>A double negation is eliminated first: @{text "\<not>\<not>(\<alpha> \<and> \<beta>)"} becomes @{text "\<alpha> \<and> \<beta>"},
not @{text "\<not>(\<not>\<alpha> \<or> \<not>\<beta>)"}.\<close>

fun push_negation where
  "push_negation (Formula.Neg (Formula.Neg \<phi>)) = push_negation \<phi>"
| "push_negation (Formula.Neg (Formula.And \<phi> \<psi>)) = Formula.Or (push_negation (Formula.Neg \<phi>)) (push_negation (Formula.Neg \<psi>))"
| "push_negation (Formula.Neg (Formula.Or \<phi> \<psi>)) = Formula.And (push_negation (Formula.Neg \<phi>)) (push_negation (Formula.Neg \<psi>))"
| "push_negation (Formula.Let p \<phi> \<psi>) = Formula.Let p (push_negation \<phi>) (push_negation \<psi>)"
| "push_negation (Formula.Frz p \<phi> \<psi>) = Formula.Frz p (push_negation \<phi>) (push_negation \<psi>)"
| "push_negation (Formula.LetPast p \<phi> \<psi>) = Formula.LetPast p (push_negation \<phi>) (push_negation \<psi>)"
| "push_negation (Formula.Neg \<phi>) = Formula.Neg (push_negation \<phi>)"
| "push_negation (Formula.Or \<phi> \<psi>) = Formula.Or (push_negation \<phi>) (push_negation \<psi>)"
| "push_negation (Formula.And \<phi> \<psi>) = Formula.And (push_negation \<phi>) (push_negation \<psi>)"
| "push_negation (Formula.Ands l) = Formula.Ands (map push_negation l)"
| "push_negation (Formula.Exists t \<phi>) = Formula.Exists t (push_negation \<phi>)"
| "push_negation (Formula.Agg y \<omega> tys f \<phi>) = Formula.Agg y \<omega> tys f (push_negation \<phi>)"
| "push_negation (Formula.Prev I \<phi>) = Formula.Prev I (push_negation \<phi>)"
| "push_negation (Formula.Next I \<phi>) = Formula.Next I (push_negation \<phi>)"
| "push_negation (Formula.Since \<phi> I \<psi>) = Formula.Since (push_negation \<phi>) I (push_negation \<psi>)"
| "push_negation (Formula.Until \<phi> I \<psi>) = Formula.Until (push_negation \<phi>) I (push_negation \<psi>)"
| "push_negation (Formula.MatchP I r) = Formula.MatchP I (regex.map_regex push_negation r)"
| "push_negation (Formula.MatchF I r) = Formula.MatchF I (regex.map_regex push_negation r)"
| "push_negation (Formula.LetRec p \<phi> \<psi>) = Formula.LetRec p (push_negation \<phi>) (push_negation \<psi>)"
| "push_negation \<phi> = \<phi>"

lemma push_negation_fvi:
  "Formula.fvi b (push_negation \<phi>) = Formula.fvi b \<phi>"
  by(induction \<phi> arbitrary: b rule:push_negation.induct) (auto simp: fv_regex_alt regex.set_map)

lemma push_negation_nfv:
  "Formula.nfv (push_negation \<phi>) = Formula.nfv \<phi>" 
  unfolding Formula.nfv_def push_negation_fvi by auto

lemma push_negation_sat:
  "Formula.sat \<sigma> V v i (push_negation f) = Formula.sat \<sigma> V v i f"
proof(induction f arbitrary: V v i rule:push_negation.induct)
  case (4 p \<phi> \<psi>)
  then show ?case unfolding push_negation.simps Formula.sat.simps 4 push_negation_nfv by auto
next
  case (5 p \<phi> \<psi>)
  then show ?case unfolding push_negation.simps Formula.sat.simps 5 push_negation_nfv by auto
next
  case (6 p \<phi> \<psi>)
  then show ?case unfolding push_negation.simps Formula.sat.simps 6 push_negation_nfv by auto
next
  case (19 p \<gamma> \<phi> \<psi>)
  then show ?case unfolding push_negation.simps Formula.sat.simps 19 push_negation_nfv by auto
qed (auto simp: match_map_regex_cong push_negation_fvi split:nat.splits)

fun elim_double_negation where
  "elim_double_negation (Formula.Neg (Formula.Neg \<phi>)) = elim_double_negation \<phi>"
| "elim_double_negation (Formula.Let p \<phi> \<psi>) = Formula.Let p (elim_double_negation \<phi>) (elim_double_negation \<psi>)"
| "elim_double_negation (Formula.Frz p \<phi> \<psi>) = Formula.Frz p (elim_double_negation \<phi>) (elim_double_negation \<psi>)"
| "elim_double_negation (Formula.LetPast p \<phi> \<psi>) = Formula.LetPast p (elim_double_negation \<phi>) (elim_double_negation \<psi>)"
| "elim_double_negation (Formula.Neg \<phi>) = Formula.Neg (elim_double_negation \<phi>)"
| "elim_double_negation (Formula.Or \<phi> \<psi>) = Formula.Or (elim_double_negation \<phi>) (elim_double_negation \<psi>)"
| "elim_double_negation (Formula.And \<phi> \<psi>) = Formula.And (elim_double_negation \<phi>) (elim_double_negation \<psi>)"
| "elim_double_negation (Formula.Ands l) = Formula.Ands (map elim_double_negation l)"
| "elim_double_negation (Formula.Exists t \<phi>) = Formula.Exists t (elim_double_negation \<phi>)"
| "elim_double_negation (Formula.Agg y \<omega> tys f \<phi>) = Formula.Agg y \<omega> tys f (elim_double_negation \<phi>)"
| "elim_double_negation (Formula.Prev I \<phi>) = Formula.Prev I (elim_double_negation \<phi>)"
| "elim_double_negation (Formula.Next I \<phi>) = Formula.Next I (elim_double_negation \<phi>)"
| "elim_double_negation (Formula.Since \<phi> I \<psi>) = Formula.Since (elim_double_negation \<phi>) I (elim_double_negation \<psi>)"
| "elim_double_negation (Formula.Until \<phi> I \<psi>) = Formula.Until (elim_double_negation \<phi>) I (elim_double_negation \<psi>)"
| "elim_double_negation (Formula.MatchP I r) = Formula.MatchP I (regex.map_regex elim_double_negation r)"
| "elim_double_negation (Formula.MatchF I r) = Formula.MatchF I (regex.map_regex elim_double_negation r)"
| "elim_double_negation (Formula.LetRec p \<phi> \<psi>) = Formula.LetRec p (elim_double_negation \<phi>) (elim_double_negation \<psi>)"
| "elim_double_negation \<phi> = \<phi>"

lemma elim_double_negation_fvi:
  "Formula.fvi b (elim_double_negation \<phi>) = Formula.fvi b \<phi>"
  by(induction \<phi> arbitrary: b rule:elim_double_negation.induct) (auto simp: fv_regex_alt regex.set_map)

lemma elim_double_negation_nfv:
  "Formula.nfv (elim_double_negation \<phi>) = Formula.nfv \<phi>" 
  unfolding Formula.nfv_def elim_double_negation_fvi by auto

lemma elim_double_negation_sat:
  "Formula.sat \<sigma> V v i (elim_double_negation f) = Formula.sat \<sigma> V v i f"
proof(induction f arbitrary: V v i rule:elim_double_negation.induct)
  case (2 p \<phi> \<psi>)
  then show ?case unfolding elim_double_negation.simps Formula.sat.simps 2 elim_double_negation_nfv by auto
next
  case (3 p \<phi> \<psi>)
  then show ?case unfolding elim_double_negation.simps Formula.sat.simps 3 elim_double_negation_nfv by auto
next
  case (4 p \<phi> \<psi>)
  then show ?case unfolding elim_double_negation.simps Formula.sat.simps 4 elim_double_negation_nfv by auto
next
  case (17 p \<gamma> \<phi> \<psi>)
  then show ?case unfolding elim_double_negation.simps Formula.sat.simps 17 elim_double_negation_nfv by auto
qed (auto simp: match_map_regex_cong elim_double_negation_fvi split:nat.splits)

subsection \<open>Conjunctions nested to the left\<close>

text \<open>Each conjunct follows those that may bind its variables: @{text "(\<alpha> \<and> \<not>\<beta>) \<and> \<not>\<gamma>"} is
monitorable, while @{text "\<alpha> \<and> (\<not>\<beta> \<and> \<not>\<gamma>)"} is not.\<close>

fun conjuncts :: "'t Formula.formula \<Rightarrow> 't Formula.formula list" where
  "conjuncts (Formula.And \<phi> \<psi>) = conjuncts \<phi> @ conjuncts \<psi>"
| "conjuncts \<phi> = [\<phi>]"

definition and_app :: "'t Formula.formula \<Rightarrow> 't Formula.formula \<Rightarrow> 't Formula.formula" where
  "and_app \<phi> \<psi> = foldl Formula.And \<phi> (conjuncts \<psi>)"

lemma and_app_And: "and_app \<phi> (Formula.And \<psi>1 \<psi>2) = and_app (and_app \<phi> \<psi>1) \<psi>2"
  by (simp add: and_app_def)

lemma and_app_cong:
  assumes "\<And>a b. P (Formula.And a b) = f (P a) (P b)" "\<And>x y z. f (f x y) z = f x (f y z)"
  shows "P (and_app \<phi> \<psi>) = P (Formula.And \<phi> \<psi>)"
  unfolding and_app_def
proof (induction \<psi> arbitrary: \<phi> rule: conjuncts.induct)
  case (1 \<psi>1 \<psi>2)
  then show ?case
    by (simp add: assms)
qed (simp_all add: assms)

lemma and_app_fvi[simp]: "Formula.fvi b (and_app \<phi> \<psi>) = Formula.fvi b \<phi> \<union> Formula.fvi b \<psi>"
  using and_app_cong[where P = "Formula.fvi b" and f = "(\<union>)"] by (simp add: sup_assoc)

lemma and_app_sat[simp]:
  "Formula.sat \<sigma> V v i (and_app \<phi> \<psi>) = (Formula.sat \<sigma> V v i \<phi> \<and> Formula.sat \<sigma> V v i \<psi>)"
  using and_app_cong[where P = "Formula.sat \<sigma> V v i" and f = "(\<and>)"] by simp

fun assoc_and where
  "assoc_and (Formula.And \<phi> \<psi>) = and_app (assoc_and \<phi>) (assoc_and \<psi>)"
| "assoc_and (Formula.Let p \<phi> \<psi>) = Formula.Let p (assoc_and \<phi>) (assoc_and \<psi>)"
| "assoc_and (Formula.Frz p \<phi> \<psi>) = Formula.Frz p (assoc_and \<phi>) (assoc_and \<psi>)"
| "assoc_and (Formula.LetPast p \<phi> \<psi>) = Formula.LetPast p (assoc_and \<phi>) (assoc_and \<psi>)"
| "assoc_and (Formula.Neg \<phi>) = Formula.Neg (assoc_and \<phi>)"
| "assoc_and (Formula.Or \<phi> \<psi>) = Formula.Or (assoc_and \<phi>) (assoc_and \<psi>)"
| "assoc_and (Formula.Ands l) = Formula.Ands (map assoc_and l)"
| "assoc_and (Formula.Exists t \<phi>) = Formula.Exists t (assoc_and \<phi>)"
| "assoc_and (Formula.Agg y \<omega> tys f \<phi>) = Formula.Agg y \<omega> tys f (assoc_and \<phi>)"
| "assoc_and (Formula.Prev I \<phi>) = Formula.Prev I (assoc_and \<phi>)"
| "assoc_and (Formula.Next I \<phi>) = Formula.Next I (assoc_and \<phi>)"
| "assoc_and (Formula.Since \<phi> I \<psi>) = Formula.Since (assoc_and \<phi>) I (assoc_and \<psi>)"
| "assoc_and (Formula.Until \<phi> I \<psi>) = Formula.Until (assoc_and \<phi>) I (assoc_and \<psi>)"
| "assoc_and (Formula.MatchP I r) = Formula.MatchP I (regex.map_regex assoc_and r)"
| "assoc_and (Formula.MatchF I r) = Formula.MatchF I (regex.map_regex assoc_and r)"
| "assoc_and (Formula.LetRec p \<phi> \<psi>) = Formula.LetRec p (assoc_and \<phi>) (assoc_and \<psi>)"
| "assoc_and \<phi> = \<phi>"

lemma assoc_and_fvi:
  "Formula.fvi b (assoc_and \<phi>) = Formula.fvi b \<phi>"
  by(induction \<phi> arbitrary: b rule:assoc_and.induct) (auto simp: fv_regex_alt regex.set_map)

lemma assoc_and_nfv:
  "Formula.nfv (assoc_and \<phi>) = Formula.nfv \<phi>" 
  unfolding Formula.nfv_def assoc_and_fvi by auto

lemma assoc_and_sat:
  "Formula.sat \<sigma> V v i (assoc_and f) = Formula.sat \<sigma> V v i f"
proof(induction f arbitrary: V v i rule:assoc_and.induct)
  case (2 p \<phi> \<psi>)
  then show ?case unfolding assoc_and.simps Formula.sat.simps 2 assoc_and_nfv by auto
next
  case (3 p \<phi> \<psi>)
  then show ?case unfolding assoc_and.simps Formula.sat.simps 3 assoc_and_nfv by auto
next
  case (4 p \<phi> \<psi>)
  then show ?case unfolding assoc_and.simps Formula.sat.simps 4 assoc_and_nfv by auto
next
  case (16 p \<gamma> \<phi> \<psi>)
  then show ?case unfolding assoc_and.simps Formula.sat.simps 16 assoc_and_nfv by auto
qed (auto simp: match_map_regex_cong assoc_and_fvi split:nat.splits)

subsection \<open>Normalization\<close>

definition normalize where
  "normalize = assoc_and \<circ> elim_double_negation \<circ> push_negation \<circ> simplify_terms"

lemma normalize_sat:
  "Formula.sat \<sigma> V v i (normalize f) = Formula.sat \<sigma> V v i f"
  unfolding normalize_def comp_apply 
  using simplify_terms_sat push_negation_sat elim_double_negation_sat assoc_and_sat
  by auto

lemma normalize_fvi:
  "Formula.fvi b (normalize \<phi>) = Formula.fvi b \<phi>"
  unfolding normalize_def by (auto simp: assoc_and_fvi elim_double_negation_fvi push_negation_fvi simplify_terms_fvi)

lemma normalize_nfv:
  "Formula.nfv (normalize \<phi>) = Formula.nfv \<phi>"
  unfolding normalize_def by (auto simp: assoc_and_nfv elim_double_negation_nfv push_negation_nfv simplify_terms_nfv)


unbundle MFODL_no_notation
unbundle rewrite_no_notation

end
