(*<*)
theory Replay_Window_Simulation
  imports "Monitor_Exec.Replay_Window" Exec_Tables_Simulation
begin
(*>*)

section \<open>Correctness of the Since structure for replays\<close>

text \<open>The kernel's list of tables is a function of the events that the structure keeps, oldest first.\<close>

fun kstep :: "cols \<Rightarrow> cols \<Rightarrow> bool \<Rightarrow> 'b list set + ts \<times> 'b list set \<Rightarrow>
    (ts \<times> 'b list set) list \<Rightarrow> (ts \<times> 'b list set) list" where
  "kstep kR kL pos (Inl X) aux = map (\<lambda>(t, rel). (t, join kR rel pos kL X)) aux"
| "kstep kR kL pos (Inr (u, Y)) aux = (case aux of [] \<Rightarrow> [(u, Y)]
     | (t, y) # r \<Rightarrow> if t = u then (t, y \<union> Y) # r else (u, Y) # aux)"

definition kaux :: "cols \<Rightarrow> cols \<Rightarrow> bool \<Rightarrow> ('b list set + ts \<times> 'b list set) list \<Rightarrow> (ts \<times> 'b list set) list" where
  "kaux kR kL pos es = fold (kstep kR kL pos) es []"

lemma kaux_simps[simp]:
  "kaux kR kL pos [] = []"
  "kaux kR kL pos (es @ [e]) = kstep kR kL pos e (kaux kR kL pos es)"
  "kaux kR kL pos (Inl X # es) = kaux kR kL pos es"
  by (simp_all add: kaux_def)

text \<open>Dropping the oldest right table only changes the last entry of the list.\<close>

definition ktail :: "ts \<Rightarrow> (ts \<times> 'b list set) list \<Rightarrow> (ts \<times> 'b list set) list \<Rightarrow> bool" where
  "ktail u A B \<longleftrightarrow> (\<exists>L y. B = L @ [(u, y)] \<and> (A = L \<or> (\<exists>z. A = L @ [(u, z)])))"

lemma ktail_kstep: "ktail u A B \<Longrightarrow> ktail u (kstep kR kL pos e A) (kstep kR kL pos e B)"
proof (cases e)
  case (Inl X)
  assume "ktail u A B"
  then show ?thesis unfolding Inl ktail_def by (elim exE conjE disjE) auto
next
  case (Inr p)
  obtain v Y where p: "p = (v, Y)" by fastforce
  assume "ktail u A B"
  then obtain L y where B: "B = L @ [(u, y)]" and A: "A = L \<or> (\<exists>z. A = L @ [(u, z)])"
    unfolding ktail_def by blast
  show ?thesis
  proof (cases L)
    case Nil
    then show ?thesis using A unfolding Inr p B ktail_def by (cases "u = v") auto
  next
    case (Cons a L')
    obtain t w where a: "a = (t, w)" by fastforce
    show ?thesis using A unfolding Inr p B Cons a ktail_def by (cases "t = v") (auto simp: Cons_eq_append_conv)
  qed
qed

lemma ktail_kaux: "ktail u (kaux kR kL pos es) (kaux kR kL pos (Inr (u, Y) # es))"
proof -
  have "ktail u A B \<Longrightarrow> ktail u (fold (kstep kR kL pos) es A) (fold (kstep kR kL pos) es B)" for A B
    by (induct es arbitrary: A B) (simp_all add: ktail_kstep)
  moreover have "ktail u [] [(u, Y)]" by (simp add: ktail_def)
  ultimately show ?thesis by (simp add: kaux_def)
qed

lemma filter_ktail: "ktail u A B \<Longrightarrow> \<not> P u \<Longrightarrow> filter (\<lambda>(t, rel). P t) A = filter (\<lambda>(t, rel). P t) B"
  by (auto simp: ktail_def)

lemma filter_kaux_dropWhile:
  "filter (\<lambda>(t, rel). memR (args_ivl args) (nt - t)) (kaux kR kL pos (dropWhile (rp_old args nt) es)) =
   filter (\<lambda>(t, rel). memR (args_ivl args) (nt - t)) (kaux kR kL pos es)"
proof (induct es)
  case (Cons e es)
  show ?case
  proof (cases "rp_old args nt e")
    case old: True
    show ?thesis
    proof (cases e)
      case (Inl X)
      then show ?thesis using Cons old by simp
    next
      case (Inr p)
      then show ?thesis
        using Cons old filter_ktail[OF ktail_kaux, of "\<lambda>t. memR (args_ivl args) (nt - t)" "fst p" kR kL pos es "snd p"]
        by (cases p) (simp add: rp_old_def)
    qed
  qed simp
qed simp

subsection \<open>Validity\<close>

definition etimes :: "('b list set + ts \<times> 'b list set) list \<Rightarrow> ts list" where
  "etimes es = concat (map (case_sum (\<lambda>_. []) (\<lambda>(t, _). [t])) es)"

lemma etimes_simps[simp]:
  "etimes [] = []" "etimes (Inl X # es) = etimes es" "etimes (Inr (t, Y) # es) = t # etimes es"
  "etimes (es @ es') = etimes es @ etimes es'"
  by (simp_all add: etimes_def)

lemma set_kaux: "fst ` set (kaux kR kL pos es) \<subseteq> set (etimes es)"
proof (induct es rule: rev_induct)
  case (snoc e es)
  have add: "fst ` set (kstep kR kL pos (Inr p) aux) \<subseteq> Set.insert (fst p) (fst ` set aux)" for p aux
    by (cases p) (auto split: list.splits if_splits)
  show ?case
  proof (cases e)
    case (Inl X)
    then show ?thesis using snoc by force
  next
    case (Inr p)
    have "fst ` set (kaux kR kL pos (es @ [e])) \<subseteq> Set.insert (fst p) (fst ` set (kaux kR kL pos es))"
      unfolding Inr kaux_simps by (rule add)
    then show ?thesis using snoc unfolding Inr by (cases p) (auto simp del: kaux_simps(2))
  qed
qed simp

lemma etimes_dropWhile: "set (etimes (dropWhile P es)) \<subseteq> set (etimes es)"
  by (auto simp: etimes_def dest: set_dropWhileD)

lemma sorted_etimes_dropWhile: "sorted (etimes es) \<Longrightarrow> sorted (etimes (dropWhile P es))"
  by (induct es) (auto simp: etimes_def sorted_append)

lemma etimes_young:
  assumes "sorted (etimes es)" "t \<in> set (etimes (dropWhile (rp_old args nt) es))"
  shows "memR (args_ivl args) (nt - t)"
proof (cases "dropWhile (rp_old args nt) es")
  case Nil
  then show ?thesis using assms(2) by (simp only: etimes_simps list.set empty_iff)
next
  case (Cons e es')
  then have n: "\<not> rp_old args nt e" by (metis hd_dropWhile list.distinct(1) list.sel(1))
  then obtain u Y where e: "e = Inr (u, Y)" and u: "memR (args_ivl args) (nt - u)"
    by (cases e) (auto simp: rp_old_def)
  have "u \<le> t"
    using sorted_etimes_dropWhile[OF assms(1), of "rp_old args nt"] assms(2) unfolding Cons e by auto
  then show ?thesis using u by (auto elim: memR_antimono)
qed

text \<open>The left tables are over the ascending columns @{text cL}, in the kernel's join, too.\<close>

definition evt_ok :: "cols \<Rightarrow> cols \<Rightarrow> 'b list set + ts \<times> 'b list set \<Rightarrow> bool" where
  "evt_ok kR cL e = (case e of Inl X \<Rightarrow> table cL X | Inr (t, Y) \<Rightarrow> table kR Y \<and> finite Y)"

definition evt_emb :: "cols \<Rightarrow> cols \<Rightarrow> 'b list set + ts \<times> 'b list set \<Rightarrow> 'b list set + ts \<times> 'b list set" where
  "evt_emb kR cR = map_sum id (apsnd (etabc kR cR))"

definition rp_events :: "cols \<Rightarrow> cols \<Rightarrow> cols \<Rightarrow> args \<Rightarrow> ts \<Rightarrow> 'b rpwin \<Rightarrow> (ts \<times> 'b list set) list \<Rightarrow>
    ('b list set + ts \<times> 'b list set) list \<Rightarrow> bool" where
  "rp_events kR cR cL args cur d aux es \<longleftrightarrow> eframe kR cR \<and> eframe cL cL \<and> set cL \<subseteq> set kR \<and>
     (\<forall>e \<in> set es. evt_ok kR cL e) \<and> sorted (etimes es) \<and>
     (\<forall>t \<in> set (etimes es). t \<le> cur \<and> memR (args_ivl args) (cur - t)) \<and>
     fst d = cur \<and> linearize (snd d) = map (evt_emb kR cR) es \<and> aux = kaux kR cL (args_pos args) es"

definition rp_valid :: "cols \<Rightarrow> cols \<Rightarrow> cols \<Rightarrow> args \<Rightarrow> ts \<Rightarrow> 'b rpwin \<Rightarrow> (ts \<times> 'b list set) list \<Rightarrow> bool" where
  "rp_valid kR cR cL args cur d aux \<longleftrightarrow> (\<exists>es. rp_events kR cR cL args cur d aux es)"

lemma kaux_tables:
  "set cL \<subseteq> set kR \<Longrightarrow> \<forall>e \<in> set es. evt_ok kR cL e \<Longrightarrow> \<forall>(t, rel) \<in> set (kaux kR cL pos es). table kR rel"
proof (induct es rule: rev_induct)
  case (snoc e es)
  then have IH: "\<forall>(t, rel) \<in> set (kaux kR cL pos es). table kR rel" and ok: "evt_ok kR cL e"
    by simp_all
  show ?case
  proof (cases e)
    case (Inl X)
    then show ?thesis
      using eauxlist_wf_join[OF IH snoc(2), of X pos] ok by (simp add: evt_ok_def)
  next
    case (Inr p)
    obtain u Y where p: "p = (u, Y)" by fastforce
    show ?thesis
      unfolding Inr p kaux_simps kstep.simps
      by (intro eauxlist_wf_add_new_table IH) (use ok in \<open>auto simp: Inr p evt_ok_def\<close>)
  qed
qed simp

lemma rp_valid_tables: "rp_valid kR cR cL args cur d aux \<Longrightarrow> \<forall>(t, rel) \<in> set aux. table kR rel"
  using kaux_tables unfolding rp_valid_def rp_events_def by blast

lemma eframe_asc: "eframe ks cs \<Longrightarrow> eframe cs cs"
  using eframeD(2,4)[of ks cs] by (simp add: eframe_def)

lemma rp_valid_init:
  "eframe kR cR \<Longrightarrow> eframe kL cL \<Longrightarrow> set kL \<subseteq> set kR \<Longrightarrow> rp_valid kR cR cL args 0 rp_init []"
  unfolding rp_valid_def rp_events_def
  by (intro exI[of _ "[]"]) (simp add: rp_init_def empty_queue_rep eframe_asc eframeD(3)[of kL cL])

lemma rp_old_emb[simp]: "rp_old args nt (evt_emb kR cR e) = rp_old args nt e"
  by (cases e) (auto simp: rp_old_def evt_emb_def)

lemma dropWhile_map_emb:
  "dropWhile (rp_old args nt) (map (evt_emb kR cR) es) = map (evt_emb kR cR) (dropWhile (rp_old args nt) es)"
  by (induct es) simp_all

lemma rp_valid_add_new_ts:
  assumes v: "rp_valid kR cR cL args cur d aux" and nt: "cur \<le> nt"
  shows "rp_valid kR cR cL args nt (rp_add_new_ts (eargs cR cL args) nt d)
    (filter (\<lambda>(t, rel). memR (args_ivl args) (nt - t)) aux)"
proof -
  obtain es where v: "rp_events kR cR cL args cur d aux es"
    using v unfolding rp_valid_def by blast
  then have ok: "\<forall>e \<in> set es. evt_ok kR cL e" and s: "sorted (etimes es)"
    and t: "\<forall>t \<in> set (etimes es). t \<le> cur" and aux: "aux = kaux kR cL (args_pos args) es"
    unfolding rp_events_def by auto
  let ?es = "dropWhile (rp_old args nt) es"
  have old: "rp_old (eargs cR cL args) nt = (rp_old args nt :: 'a list set + ts \<times> 'a list set \<Rightarrow> bool)"
    by (auto simp: rp_old_def fun_eq_iff split: sum.split)
  have young: "memR (args_ivl args) (nt - t)" if "t \<in> set (etimes ?es)" for t
    by (rule etimes_young[OF s that])
  have "filter (\<lambda>(t, rel). memR (args_ivl args) (nt - t)) aux = kaux kR cL (args_pos args) ?es"
    unfolding aux filter_kaux_dropWhile[symmetric, of args nt kR cL "args_pos args" es]
    using young set_kaux[of kR cL "args_pos args" ?es] by (intro filter_True) auto
  moreover have "\<forall>e \<in> set ?es. evt_ok kR cL e" using ok by (auto dest: set_dropWhileD)
  moreover have "\<forall>t \<in> set (etimes ?es). t \<le> nt \<and> memR (args_ivl args) (nt - t)"
    using young t nt etimes_dropWhile[of "rp_old args nt" es] by fastforce
  ultimately show ?thesis
    using v sorted_etimes_dropWhile[OF s, of "rp_old args nt"] unfolding rp_valid_def rp_events_def
    by (intro exI[of _ ?es])
      (cases d; simp add: rp_add_new_ts_def dropWhile_queue_rep old dropWhile_map_emb del: dropWhile_queue.simps)
qed

lemma join_etabc_left:
  assumes "distinct kR" "eframe kL cL" "set kL \<subseteq> set kR" "table kL X" "table kR T"
  shows "join kR T pos kL X = join kR T pos cL (etabc kL cL X)"
proof -
  have c: "set cL \<subseteq> set kR" "distinct kL" "distinct cL"
    using assms(2,3) eframeD(1,3,4)[of kL cL] by auto
  have "(restrict cL kR a \<in> etabc kL cL X) = (restrict kL kR a \<in> X)" for a :: "'a list"
    using etabc_in_iff[OF assms(2,4), of "restrict kL kR a"] c assms(3) eframeD(3)[OF assms(2)]
    by (simp add: restrict_restrict)
  then show ?thesis
    using assms c by (simp add: join_sub_eq table_etabc)
qed

lemma rp_valid_join:
  assumes v: "rp_valid kR cR cL args cur d aux" and fL: "eframe kL cL" and sub: "set kL \<subseteq> set kR" and t: "table kL X"
  shows "rp_valid kR cR cL args cur (rp_join (etabc kL cL X) d)
    (map (\<lambda>(t, rel). (t, join kR rel (args_pos args) kL X)) aux)"
proof -
  obtain es where v': "rp_events kR cR cL args cur d aux es"
    using v unfolding rp_valid_def by blast
  have "distinct kR" using v' by (auto simp: rp_events_def dest: eframeD(1))
  then have "map (\<lambda>(t, rel). (t, join kR rel (args_pos args) kL X)) aux =
      map (\<lambda>(t, rel). (t, join kR rel (args_pos args) cL (etabc kL cL X))) aux"
    using rp_valid_tables[OF v] by (auto simp: join_etabc_left[OF _ fL sub t])
  then show ?thesis
    unfolding rp_valid_def using v'
    by (intro exI[of _ "es @ [Inl (etabc kL cL X)]"])
      (cases d; auto simp: rp_events_def rp_join_def append_queue_rep evt_emb_def evt_ok_def table_etabc)
qed

lemma rp_valid_add_new_table:
  assumes v: "rp_valid kR cR cL args cur d aux" and t: "table kR Y" "finite Y"
  shows "rp_valid kR cR cL args cur (rp_add_new_table (etabc kR cR Y) d)
    (case aux of [] \<Rightarrow> [(cur, Y)] | (t, y) # r \<Rightarrow> if t = cur then (t, y \<union> Y) # r else (cur, Y) # aux)"
proof -
  obtain es where v': "rp_events kR cR cL args cur d aux es"
    using v unfolding rp_valid_def by blast
  then show ?thesis
    unfolding rp_valid_def using t
    by (intro exI[of _ "es @ [Inr (cur, Y)]"])
      (cases d; auto simp: rp_events_def rp_add_new_table_def append_queue_rep evt_emb_def evt_ok_def sorted_append)
qed

subsection \<open>Result\<close>

definition ksel :: "bool list \<Rightarrow> bool \<Rightarrow> 'b list set option \<Rightarrow> 'b list set \<Rightarrow> 'b list set" where
  "ksel msk pos K Y = {y \<in> Y. \<forall>X. K = Some X \<longrightarrow> (eproj msk y \<in> X) = pos}"

lemma eproj_no_True: "True \<notin> set msk \<Longrightarrow> eproj msk xs = []"
  by (induct msk xs rule: eproj.induct) auto

lemma rp_semi_ksel: "rp_semi msk pos K Y = ksel msk pos K Y"
  by (auto simp: rp_semi_def ksel_def esemi_def eproj_no_True split: option.split)

lemma ksel_acc: "ksel msk pos K (esemi msk pos Y X) = ksel msk pos (rp_acc pos K X) Y"
  by (auto simp: ksel_def esemi_def rp_acc_def split: option.splits)

lemma ksel_Un: "ksel msk pos K (A \<union> B) = ksel msk pos K A \<union> ksel msk pos K B"
  by (auto simp: ksel_def)

definition kres :: "\<I> \<Rightarrow> ts \<Rightarrow> (ts \<times> 'b list set) list \<Rightarrow> 'b list set" where
  "kres I t aux = foldr (\<union>) [rel. (u, rel) \<leftarrow> aux, memL I (t - u)] {}"

lemma kres_simps[simp]:
  "kres I t [] = {}"
  "kres I t ((u, Y) # aux) = (if memL I (t - u) then Y else {}) \<union> kres I t aux"
  by (simp_all add: kres_def)

lemma table_kres: "\<forall>(t, rel) \<in> set aux. table n rel \<Longrightarrow> table n (kres I t aux)"
  by (induct aux) (auto simp: table_def split: if_splits)

lemma kres_join:
  assumes "distinct kR" "distinct cL" "set cL \<subseteq> set kR" "table cL X"
  shows "\<forall>(t, rel) \<in> set aux. table kR rel \<Longrightarrow>
    kres I t (map (\<lambda>(t, rel). (t, join kR rel pos cL X)) aux) = join kR (kres I t aux) pos cL X"
proof (induct aux)
  case Nil
  then show ?case using assms by (simp add: join_sub_eq table_def)
next
  case (Cons p aux)
  have t: "table kR (snd p)" "table kR (kres I t aux)"
    using Cons(2) table_kres[of aux kR I t] by auto
  then have "table kR (snd p \<union> kres I t aux)" by (auto simp: table_def)
  then show ?case
    using Cons t assms by (cases p) (auto simp: join_sub_eq)
qed

lemma kres_kstep: "kres I t (kstep kR kL pos (Inr (u, Y)) aux) = kres I t aux \<union> (if memL I (t - u) then Y else {})"
  by (cases aux) (auto split: if_splits)

lemma rp_read_kaux:
  assumes f: "eframe kR cR" "eframe cL cL" "set cL \<subseteq> set kR"
  shows "\<forall>e \<in> set es. evt_ok kR cL e \<Longrightarrow>
    rp_read I (emsk cR cL) pos t K A (rev (map (evt_emb kR cR) es)) =
      A \<union> ksel (emsk cR cL) pos K (etabc kR cR (kres I t (kaux kR cL pos es)))"
proof (induct es arbitrary: K A rule: rev_induct)
  case Nil
  then show ?case by (simp add: ksel_def etabc_def)
next
  case (snoc e es)
  let ?aux = "kaux kR cL pos es" and ?msk = "emsk cR cL"
  have IH: "rp_read I ?msk pos t K A (rev (map (evt_emb kR cR) es)) =
      A \<union> ksel ?msk pos K (etabc kR cR (kres I t ?aux))" for K A
    using snoc by simp
  have tb: "\<forall>(t, rel) \<in> set ?aux. table kR rel"
    by (rule kaux_tables[OF f(3)]) (use snoc(2) in simp)
  show ?case
  proof (cases e)
    case (Inl X)
    then have X: "table cL X" using snoc(2) by (simp add: evt_ok_def)
    have tU: "table kR (kres I t ?aux)" by (rule table_kres[OF tb])
    have "kres I t (map (\<lambda>(t, rel). (t, join kR rel pos cL X)) ?aux) = join kR (kres I t ?aux) pos cL X"
      by (rule kres_join[OF eframeD(1)[OF f(1)] eframeD(1)[OF f(2)] f(3) X tb])
    then have "etabc kR cR (kres I t (kstep kR cL pos e ?aux)) = esemi ?msk pos (etabc kR cR (kres I t ?aux)) X"
      using esemi_join[OF f(1,2) _ tU X, of pos] f(3) eframeD(3)[OF f(1)] etabc_same[OF eframeD(4)[OF f(2)] X]
      unfolding Inl emsk_def by simp
    then show ?thesis
      using IH by (simp add: Inl evt_emb_def ksel_acc)
  next
    case (Inr p)
    obtain u Y where p: "p = (u, Y)" by fastforce
    have "kres I t (kstep kR cL pos e ?aux) = kres I t ?aux \<union> (if memL I (t - u) then Y else {})"
      unfolding Inr p by (rule kres_kstep)
    moreover have "etabc kR cR {} = {}" "ksel ?msk pos K {} = {}" by (auto simp: etabc_def ksel_def)
    ultimately show ?thesis
      using IH by (auto simp: Inr p evt_emb_def etabc_Un_img ksel_Un rp_semi_ksel simp del: kstep.simps)
  qed
qed

lemma rp_valid_result:
  "rp_valid kR cR cL args cur d aux \<Longrightarrow>
    rp_result (eargs cR cL args) d = etabc kR cR (foldr (\<union>) [rel. (t, rel) \<leftarrow> aux, memL (args_ivl args) (cur - t)] {})"
  unfolding rp_valid_def rp_events_def kres_def[symmetric]
  by (elim exE conjE, cases d) (simp add: rp_result_def rp_read_kaux ksel_def)

(*<*)
end
(*>*)
