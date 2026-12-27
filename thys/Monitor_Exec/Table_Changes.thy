(*<*)
theory Table_Changes
  imports Short_Tuples
begin
(*>*)

section \<open>Changes of tables\<close>

text \<open>A change lets a tuple enter (@{const True}) or leave a table.  A list of changes is exact if
  each of them has an effect.\<close>

type_synonym change = "event_data tuple \<times> bool"

fun chg :: "change \<Rightarrow> utable \<Rightarrow> utable" where
  "chg (x, b) T = (if b then Set.insert x T else T - {x})"

abbreviation chgs :: "change list \<Rightarrow> utable \<Rightarrow> utable" where
  "chgs \<equiv> fold chg"

fun exact :: "change list \<Rightarrow> utable \<Rightarrow> bool" where
  "exact [] T = True"
| "exact ((x, b) # cs) T = ((x \<in> T) = (\<not> b) \<and> exact cs (chg (x, b) T))"

lemma exact_append[simp]: "exact (cs @ ds) T \<longleftrightarrow> exact cs T \<and> exact ds (chgs cs T)"
  by (induct cs T rule: exact.induct) auto

lemma finite_chg[simp]: "finite (chg c T) \<longleftrightarrow> finite T"
  by (cases c) simp

lemma finite_chgs[simp]: "finite (chgs cs T) \<longleftrightarrow> finite T"
  by (induct cs arbitrary: T) simp_all

lemma exact_ins: "distinct xs \<Longrightarrow> set xs \<inter> T = {} \<Longrightarrow>
    exact (map (\<lambda>x. (x, True)) xs) T \<and> chgs (map (\<lambda>x. (x, True)) xs) T = T \<union> set xs"
  by (induct xs arbitrary: T) auto

lemma exact_del: "distinct xs \<Longrightarrow> set xs \<subseteq> T \<Longrightarrow>
    exact (map (\<lambda>x. (x, False)) xs) T \<and> chgs (map (\<lambda>x. (x, False)) xs) T = T - set xs"
proof (induct xs arbitrary: T)
  case (Cons x xs)
  then have "distinct xs" "set xs \<subseteq> T - {x}" by auto
  from Cons(1)[OF this] Cons(2,3) show ?case by auto
qed simp

definition replace :: "event_data tuple option \<Rightarrow> event_data tuple option \<Rightarrow> change list" where
  "replace old new = (if old = new then [] else
     (case old of None \<Rightarrow> [] | Some y \<Rightarrow> [(y, False)])
     @ (case new of None \<Rightarrow> [] | Some y \<Rightarrow> [(y, True)]))"

lemma replace_exact:
  assumes "\<And>y. old = Some y \<Longrightarrow> y \<notin> R" "\<And>y. new = Some y \<Longrightarrow> y \<notin> R"
  shows "exact (replace old new) (R \<union> set_option old)"
    "chgs (replace old new) (R \<union> set_option old) = R \<union> set_option new"
  using assms by (auto simp: replace_def split: option.split)

subsection \<open>Tables that follow another table\<close>

text \<open>A state @{term "M T"} that is kept for a table @{term T}, and a table @{term "K T"} that is
  derived from it: a step updates the state for a change of @{term T} and gives the changes of
  the derived table.\<close>

definition follows :: "(change \<Rightarrow> 's \<Rightarrow> 's \<times> change list) \<Rightarrow> (utable \<Rightarrow> 's) \<Rightarrow>
    (utable \<Rightarrow> utable) \<Rightarrow> bool" where
  "follows s M K \<longleftrightarrow> (\<forall>T x b. finite T \<longrightarrow> (x \<in> T) = (\<not> b) \<longrightarrow>
     (\<exists>ds. s (x, b) (M T) = (M (chg (x, b) T), ds) \<and>
     exact ds (K T) \<and> chgs ds (K T) = K (chg (x, b) T)))"

lemma followsI: "(\<And>T x b. finite T \<Longrightarrow> (x \<in> T) = (\<not> b) \<Longrightarrow>
     \<exists>ds. s (x, b) (M T) = (M (chg (x, b) T), ds) \<and>
     exact ds (K T) \<and> chgs ds (K T) = K (chg (x, b) T)) \<Longrightarrow> follows s M K"
  unfolding follows_def by blast

fun crun :: "(change \<Rightarrow> 's \<Rightarrow> 's \<times> change list) \<Rightarrow>
    change list \<Rightarrow> 's \<Rightarrow> 's \<times> change list" where
  "crun s [] m = (m, [])"
| "crun s (c # cs) m = (let (m, ds) = s c m; (m, es) = crun s cs m in (m, ds @ es))"

lemma crun_code[code]: "crun s cs m = (case cs of [c] \<Rightarrow> s c m
   | _ \<Rightarrow> map_prod id rev (fold (\<lambda>c (m, acc). let (m, ds) = s c m in (m, rev_prepend ds acc)) cs (m, [])))"
proof -
  have "fold (\<lambda>c (m, acc). let (m, ds) = s c m in (m, rev_prepend ds acc)) cs (m, acc) =
      map_prod id (\<lambda>ds. rev ds @ acc) (crun s cs m)" for acc
    by (induct cs arbitrary: m acc) (simp_all add: Let_def rev_prepend_eq split: prod.split)
  from this[of "[]"] show ?thesis
    by (cases cs) (auto simp: Let_def map_prod_def split: list.split prod.split)
qed

theorem crun_follows:
  assumes "follows s M K"
  shows "finite T \<Longrightarrow> exact cs T \<Longrightarrow> \<exists>ds. crun s cs (M T) = (M (chgs cs T), ds) \<and>
     exact ds (K T) \<and> chgs ds (K T) = K (chgs cs T)"
proof (induct cs arbitrary: T)
  case (Cons c cs)
  obtain x b where c: "c = (x, b)" by fastforce
  obtain ds where ds: "s c (M T) = (M (chg c T), ds)" "exact ds (K T)" "chgs ds (K T) = K (chg c T)"
    using assms[unfolded follows_def, rule_format, OF Cons(2), of x b] Cons(3) unfolding c by (metis exact.simps(2))
  obtain es where es: "crun s cs (M (chg c T)) = (M (chgs cs (chg c T)), es)"
      "exact es (K (chg c T))" "chgs es (K (chg c T)) = K (chgs cs (chg c T))"
    using Cons(1)[of "chg c T"] Cons(2,3) by (auto simp: c)
  show ?case using ds es by (intro exI[of _ "ds @ es"]) simp
qed simp

(*<*)
end
(*>*)
