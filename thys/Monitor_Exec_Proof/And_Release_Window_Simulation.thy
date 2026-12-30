(*<*)
theory And_Release_Window_Simulation
  imports "Monitor_Exec.And_Release_Window" Trigger_Window_Simulation
begin
(*>*)

section \<open>Simulation of the release structure in a conjunction\<close>

subsection \<open>Refinement relation\<close>

text \<open>
  On an empty window the kernel reads the unit table over no columns, the executable node
  @{term None}, and the join step skips.
\<close>

definition etres :: "cols \<Rightarrow> cols \<Rightarrow> cols \<times> event_data table \<Rightarrow> event_data table option \<Rightarrow> bool"
  where
  "etres kR cR p q \<longleftrightarrow> (case q of
      None \<Rightarrow> p = ([], unit_table)
    | Some d \<Rightarrow> fst p = kR \<and> ftable kR (snd p) \<and> d = etabc kR cR (snd p))"

text \<open>The verdict of the first point of a list of pending points, and the relation of the state
  to the list of pending points (\<open>rwin\<close>) and to the kernel's list of entries.\<close>

definition rres :: "args \<Rightarrow> bool list \<Rightarrow> (ts \<times> 'b list set \<times> 'b list set) list \<Rightarrow>
    'b list set option" where
  "rres args msk L = (case L of [] \<Rightarrow> None | (t, _) # _ \<Rightarrow>
     let W = filter (\<lambda>x. mem (args_ivl args) (fst x - t)) L in
     if W = [] then None
     else Some ((\<Union>x \<in> set (filter (\<lambda>x. \<not> memL (args_ivl args) (fst x - t)) L). fst (snd x)) \<union>
       eunion (the (efold (map (\<lambda>x. esum_of args msk (fst (snd x)) (snd (snd x))) W)))))"

definition rent :: "args \<Rightarrow> bool list \<Rightarrow> ts \<times> 'b list set \<times> 'b list set \<Rightarrow>
    ts \<times> 'b list set \<times> 'b esum" where
  "rent args msk x = (fst x, fst (snd x), esum_of args msk (fst (snd x)) (snd (snd x)))"

definition rwin :: "args \<Rightarrow> bool list \<Rightarrow> ts \<Rightarrow> 'b rwaux \<Rightarrow> (ts \<times> 'b list set \<times> 'b list set) list \<Rightarrow>
    bool" where
  "rwin args msk t ax P \<longleftrightarrow> (case ax of (msk', c, outs, U, S) \<Rightarrow> msk' = msk \<and> c = length P \<and>
     sw_rel (\<union>) id U
       (map (\<lambda>x. (fst x, fst (snd x))) (filter (\<lambda>x. \<not> memL (args_ivl args) (fst x - t)) P)) \<and>
     sw_rel ecomp snd S (map (rent args msk) (filter (\<lambda>x. memL (args_ivl args) (fst x - t)) P)))"

definition rrel :: "args \<Rightarrow> bool list \<Rightarrow> ts \<Rightarrow> 'b rwaux \<Rightarrow> (ts \<times> 'b list set \<times> 'b list set) list \<Rightarrow>
    bool" where
  "rrel args msk cur ax L \<longleftrightarrow> (let n = length (fst (snd (snd ax))) in
     n \<le> length L \<and> fst (snd (snd ax)) = map (\<lambda>k. rres args msk (drop k L)) [0..<n] \<and>
     List.sorted (map fst L) \<and> (\<forall>x \<in> set L. fst x \<le> cur) \<and>
     (\<forall>x \<in> set (take n L). \<not> memR (args_ivl args) (cur - fst x)) \<and>
     (\<forall>x \<in> set (drop n L). memR (args_ivl args) (cur - fst x)) \<and>
     rwin args msk (fst (hd (drop n L))) ax (drop n L))"

subsection \<open>Window operations\<close>

text \<open>Each operation keeps the relation of the windows to the list of pending points; a round of
  the shift removes the points with the oldest timestamp, with the verdicts of
  @{const rres}.\<close>

lemma sw_peek:
  assumes r: "sw_rel f g s W" and p: "sw_peek f g s = (to, s')"
  shows "to = (case W of [] \<Rightarrow> None | y # _ \<Rightarrow> Some (fst y)) \<and> sw_rel f g s' W"
proof -
  obtain fr bk B where s: "s = (fr, bk, B)" by (cases s)
  have W: "W = sw_strip fr @ rev bk" and sf: "sw_sfx f g fr"
    and B: "B = sw_fold f (map (g \<circ> snd) (rev bk))" using r by (auto simp: s sw_rel_def)
  show ?thesis
  proof (cases fr)
    case (Cons x fr')
    obtain t e a where x: "x = (t, e, a)" by (cases x)
    show ?thesis using p r by (auto simp: sw_peek_def s Cons x W)
  next
    case Nil
    show ?thesis
    proof (cases bk)
      case Nil
      then show ?thesis using p r \<open>fr = []\<close> by (auto simp: sw_peek_def s W)
    next
      case (Cons b bk')
      define fl where "fl = sw_flip f g bk []"
      have fl: "sw_sfx f g fl" "sw_strip fl = rev bk" using sw_flip[of f g "[]" bk] by (simp_all add: fl_def)
      have flne: "fl \<noteq> []" using fl(2) Cons by auto
      have p': "to = Some (fst (hd fl))" "s' = (fl, [], None)"
        using p unfolding fl_def by (auto simp: sw_peek_def s \<open>fr = []\<close> Cons Let_def)
      have hd: "fst (hd fl) = fst (hd (rev bk))"
      proof -
        have "fst (hd fl) = fst (hd (sw_strip fl))" using flne by (cases fl) (auto simp: sw_strip_def split_beta)
        then show ?thesis using fl(2) by simp
      qed
      show ?thesis using p' fl hd Cons by (auto simp: sw_rel_def W \<open>fr = []\<close> split: list.splits)
    qed
  qed
qed

lemma rwin_split:
  assumes s: "List.sorted (map fst P)"
  shows "P = filter (\<lambda>x. \<not> memL I (fst x - t)) P @ filter (\<lambda>x. memL I (fst x - t)) P"
proof -
  have "takeWhile (\<lambda>x. \<not> memL I (fst x - t)) P = filter (\<lambda>x. \<not> memL I (fst x - t)) P \<and>
      dropWhile (\<lambda>x. \<not> memL I (fst x - t)) P = filter (\<lambda>x. \<not> \<not> memL I (fst x - t)) P"
    by (rule sorted_takeWhile_filter[OF s, of "\<lambda>u. \<not> memL I (u - t)"])
      (meson diff_le_mono memL_mono)
  then show ?thesis by (metis takeWhile_dropWhile_id not_not)
qed

lemma rw_front:
  assumes r: "rwin args msk t ax P" and s: "List.sorted (map fst P)"
    and f: "rw_front ax = (to, ax1)"
  shows "to = (case P of [] \<Rightarrow> None | y # _ \<Rightarrow> Some (fst y)) \<and> rwin args msk t ax1 P \<and>
    fst (snd (snd ax1)) = fst (snd (snd ax))"
proof -
  let ?I = "args_ivl args"
  obtain c outs U S where ax: "ax = (msk, c, outs, U, S)" using r by (cases ax) (auto simp: rwin_def)
  define UL where "UL = filter (\<lambda>x. \<not> memL ?I (fst x - t)) P"
  define SL where "SL = filter (\<lambda>x. memL ?I (fst x - t)) P"
  have P: "P = UL @ SL" unfolding UL_def SL_def by (rule rwin_split[OF s])
  have rU: "sw_rel (\<union>) id U (map (\<lambda>x. (fst x, fst (snd x))) UL)"
    and rS: "sw_rel ecomp snd S (map (rent args msk) SL)" and c: "c = length P"
    using r by (simp_all add: rwin_def ax UL_def SL_def)
  obtain tu U' where pu: "sw_peek (\<union>) id U = (tu, U')" by (metis surj_pair)
  have tu: "tu = (case UL of [] \<Rightarrow> None | y # _ \<Rightarrow> Some (fst y))" and rU': "sw_rel (\<union>) id U' (map (\<lambda>x. (fst x, fst (snd x))) UL)"
    using sw_peek[OF rU pu] by (auto split: list.splits)
  show ?thesis
  proof (cases UL)
    case (Cons y UL')
    have PS: "(case P of [] \<Rightarrow> None | y # _ \<Rightarrow> Some (fst y)) = tu" using P Cons tu by simp
    have "rwin args msk t (msk, c, outs, U', S) P"
      using rU' rS c by (simp add: rwin_def UL_def[symmetric] SL_def[symmetric])
    then show ?thesis using f tu Cons PS by (auto simp: rw_front_def ax pu)
  next
    case Nil
    obtain ts S' where ps: "sw_peek ecomp snd S = (ts, S')" by (metis surj_pair)
    have ts: "ts = (case SL of [] \<Rightarrow> None | y # _ \<Rightarrow> Some (fst y))" and rS': "sw_rel ecomp snd S' (map (rent args msk) SL)"
      using sw_peek[OF rS ps] by (auto simp: rent_def split: list.splits)
    have PS: "(case P of [] \<Rightarrow> None | y # _ \<Rightarrow> Some (fst y)) = ts" using P Nil ts by simp
    have "rwin args msk t (msk, c, outs, U', S') P"
      using rU' rS' c by (simp add: rwin_def UL_def[symmetric] SL_def[symmetric])
    then show ?thesis using f tu Nil PS by (auto simp: rw_front_def ax pu ps)
  qed
qed


lemma sw_push_fold:
  "sw_rel (\<union>) id U X \<Longrightarrow>
   sw_rel (\<union>) id (fold (\<lambda>(u, l, _). sw_push (\<union>) id u l) ms U) (X @ map (\<lambda>x. (fst x, fst (snd x))) ms)"
proof (induct ms arbitrary: U X)
  case (Cons m ms)
  obtain u l e where m: "m = (u, l, e)" by (cases m)
  have "sw_rel (\<union>) id (sw_push (\<union>) id u l U) (X @ [(u, l)])"
    by (rule sw_rel_push[OF sw_assoc_Un Cons(2)])
  from Cons(1)[OF this] show ?case by (simp add: m id_def)
qed simp

lemma fst_rent[simp]: "fst (rent args msk x) = fst x"
  by (simp add: rent_def)

lemma rw_move:
  assumes r: "rwin args msk t ax P" and s: "List.sorted (map fst P)" and tt: "t \<le> t'"
  shows "rwin args msk t' (rw_move args t' ax) P \<and> fst (snd (snd (rw_move args t' ax))) = fst (snd (snd ax))"
proof -
  let ?I = "args_ivl args"
  obtain c outs U S where ax: "ax = (msk, c, outs, U, S)" using r by (cases ax) (auto simp: rwin_def)
  define UL where "UL = filter (\<lambda>x. \<not> memL ?I (fst x - t)) P"
  define SL where "SL = filter (\<lambda>x. memL ?I (fst x - t)) P"
  have P: "P = UL @ SL" unfolding UL_def SL_def by (rule rwin_split[OF s])
  have rU: "sw_rel (\<union>) id U (map (\<lambda>x. (fst x, fst (snd x))) UL)"
    and rS: "sw_rel ecomp snd S (map (rent args msk) SL)" and c: "c = length P"
    using r by (simp_all add: rwin_def ax UL_def SL_def)
  obtain ms S' where p: "sw_pop ecomp snd (\<lambda>u. \<not> memL ?I (u - t')) S = (ms, S')" by (metis surj_pair)
  have ms: "ms = takeWhile (\<lambda>x. \<not> memL ?I (fst x - t')) (map (rent args msk) SL)"
    and rS': "sw_rel ecomp snd S' (dropWhile (\<lambda>x. \<not> memL ?I (fst x - t')) (map (rent args msk) SL))"
    using sw_pop[OF rS p] by simp_all
  have sSL: "List.sorted (map fst SL)" using s by (simp add: SL_def sorted_filter)
  have tdw: "takeWhile (\<lambda>x. \<not> memL ?I (fst x - t')) SL = filter (\<lambda>x. \<not> memL ?I (fst x - t')) SL \<and>
      dropWhile (\<lambda>x. \<not> memL ?I (fst x - t')) SL = filter (\<lambda>x. \<not> \<not> memL ?I (fst x - t')) SL"
    by (rule sorted_takeWhile_filter[OF sSL, of "\<lambda>u. \<not> memL ?I (u - t')"]) (meson diff_le_mono memL_mono)
  have ms': "ms = map (rent args msk) (filter (\<lambda>x. \<not> memL ?I (fst x - t')) SL)"
    using ms tdw by (simp add: takeWhile_map comp_def)
  have S': "dropWhile (\<lambda>x. \<not> memL ?I (fst x - t')) (map (rent args msk) SL)
      = map (rent args msk) (filter (\<lambda>x. memL ?I (fst x - t')) SL)"
    using tdw by (simp add: dropWhile_map comp_def)
  have Lt: "memL ?I (u - t') \<Longrightarrow> memL ?I (u - t)" for u
    by (erule memL_mono) (use tt in simp)
  have e1: "filter (\<lambda>x. \<not> memL ?I (fst x - t')) P = UL @ filter (\<lambda>x. \<not> memL ?I (fst x - t')) SL"
  proof -
    have "filter (\<lambda>x. \<not> memL ?I (fst x - t')) UL = UL"
      by (rule filter_True) (auto simp: UL_def dest: Lt)
    then show ?thesis by (simp add: P)
  qed
  have e2: "filter (\<lambda>x. memL ?I (fst x - t')) P = filter (\<lambda>x. memL ?I (fst x - t')) SL"
  proof -
    have "filter (\<lambda>x. memL ?I (fst x - t')) UL = []"
      by (rule filter_False) (auto simp: UL_def dest: Lt)
    then show ?thesis by (simp add: P)
  qed
  have m: "rw_move args t' ax = (msk, c, outs, fold (\<lambda>(u, l, _). sw_push (\<union>) id u l) ms U, S')"
    by (simp add: rw_move_def ax p)
  have rU': "sw_rel (\<union>) id (fold (\<lambda>(u, l, _). sw_push (\<union>) id u l) ms U)
      (map (\<lambda>x. (fst x, fst (snd x))) (filter (\<lambda>x. \<not> memL ?I (fst x - t')) P))"
    using sw_push_fold[OF rU, of ms] by (simp add: e1 ms' comp_def rent_def)
  show ?thesis unfolding m using rU' rS' c by (simp add: rwin_def S' e2 ax)
qed

lemma takeWhile_dropWhile_split:
  "\<forall>x \<in> set xs. P x \<Longrightarrow> \<forall>y \<in> set ys. \<not> P y \<Longrightarrow> takeWhile P (xs @ ys) = xs \<and> dropWhile P (xs @ ys) = ys"
  by (induct xs) (cases ys; auto)+

lemma rw_pop:
  assumes r: "rwin args msk t ax P" and s: "List.sorted (map fst P)" and ne: "P \<noteq> []"
    and t: "t = fst (hd P)" and n0: "\<not> memL (args_ivl args) 0"
    and mR: "\<forall>x \<in> set P. memR (args_ivl args) (fst x - t)"
  defines "g \<equiv> length (takeWhile (\<lambda>x. fst x \<le> t) P)"
  shows "0 < g \<and> rwin args msk t (rw_pop t ax) (drop g P) \<and>
    fst (snd (snd (rw_pop t ax))) = fst (snd (snd ax)) @ map (\<lambda>k. rres args msk (drop k P)) [0..<g]"
proof -
  let ?I = "args_ivl args"
  let ?ru = "\<lambda>x :: ts \<times> 'a list set \<times> 'a list set. (fst x, fst (snd x))"
  obtain c outs U S where ax: "ax = (msk, c, outs, U, S)" using r by (cases ax) (auto simp: rwin_def)
  define UL where "UL = filter (\<lambda>x. \<not> memL ?I (fst x - t)) P"
  define SL where "SL = filter (\<lambda>x. memL ?I (fst x - t)) P"
  have rU: "sw_rel (\<union>) id U (map ?ru UL)"
    and rS: "sw_rel ecomp snd S (map (rent args msk) SL)" and c: "c = length P"
    using r by (simp_all add: rwin_def ax UL_def SL_def)
  define G where "G = take g P"
  define D where "D = drop g P"
  have PGD: "P = G @ D" by (simp add: G_def D_def)
  have G: "G = takeWhile (\<lambda>x. fst x \<le> t) P" unfolding G_def g_def by (rule takeWhile_eq_take[symmetric])
  have ge: "\<forall>x \<in> set P. t \<le> fst x"
    using s ne t by (cases P) (auto simp: )
  have Gt: "\<forall>x \<in> set G. fst x = t"
    using ge G by (auto dest: set_takeWhileD intro: antisym)
  have Dt: "\<forall>x \<in> set D. t < fst x"
  proof
    fix x assume x: "x \<in> set D"
    show "t < fst x"
    proof (cases D)
      case (Cons d D')
      have d: "\<not> fst d \<le> t"
        using Cons G PGD by (metis append_eq_append_conv takeWhile_dropWhile_id dropWhile_eq_Cons_conv)
      have "List.sorted (map fst (d # D'))" using s PGD Cons by (simp add: sorted_append)
      then show ?thesis using x Cons d by auto
    qed (use x in simp)
  qed
  have g0: "0 < g" using ne t by (cases P) (simp_all add: g_def)
  have lG: "length G = g" unfolding G_def g_def by (simp add: min_absorb2 length_takeWhile_le)
  have UL: "UL = G @ filter (\<lambda>x. \<not> memL ?I (fst x - t)) D"
    using Gt n0 by (simp add: UL_def PGD)
  have SL: "SL = filter (\<lambda>x. memL ?I (fst x - t)) D"
    using Gt n0 by (simp add: SL_def PGD)
  obtain ys U' where p: "sw_popx (\<union>) id (\<lambda>u. u \<le> t) U = (ys, U')" by (metis surj_pair)
  note pp = sw_popx[OF rU p]
  have tw: "takeWhile (\<lambda>x. fst x \<le> t) (map ?ru UL) = map ?ru G"
    and dw: "dropWhile (\<lambda>x. fst x \<le> t) (map ?ru UL) = map ?ru (filter (\<lambda>x. \<not> memL ?I (fst x - t)) D)"
  proof -
    have a: "\<forall>x \<in> set (map ?ru G). fst x \<le> t" using Gt by auto
    have b: "\<forall>x \<in> set (map ?ru (filter (\<lambda>x. \<not> memL ?I (fst x - t)) D)). \<not> fst x \<le> t" using Dt by auto
    show "takeWhile (\<lambda>x. fst x \<le> t) (map ?ru UL) = map ?ru G"
      using takeWhile_dropWhile_split[OF a b] by (simp add: UL)
    show "dropWhile (\<lambda>x. fst x \<le> t) (map ?ru UL) = map ?ru (filter (\<lambda>x. \<not> memL ?I (fst x - t)) D)"
      using takeWhile_dropWhile_split[OF a b] by (simp add: UL)
  qed
  have lys: "length ys = g"
    using arg_cong[OF pp[THEN conjunct1], of length] tw lG by (simp add: sw_strip4_def)
  have v: "map_option eunion (sw_query ecomp S) =
      (if SL = [] then None else Some (eunion (the (efold (map (\<lambda>x. esum_of args msk (fst (snd x)) (snd (snd x))) SL)))))"
    unfolding sw_query[OF sw_assoc_ecomp rS] by (cases SL) (simp_all add: rent_def comp_def)
  have out: "Some (sw_out (\<union>) (ys ! k)) = Some (\<Union>x \<in> set (drop k UL). fst (snd x))" if k: "k < g" for k
  proof -
    have "Some (sw_out (\<union>) (ys ! k)) = sw_fold (\<union>) (map (id \<circ> snd) (drop k (map ?ru UL)))"
      using pp[THEN conjunct2, THEN conjunct2] sw_assoc_Un k lys by auto
    moreover have "drop k UL \<noteq> []" using k lG by (simp add: UL)
    ultimately show ?thesis by (simp add: sw_fold_Un drop_map image_image)
  qed
  have rr: "rres args msk (drop k P) =
      (if SL = [] then None else Some ((\<Union>x \<in> set (drop k UL). fst (snd x)) \<union>
        eunion (the (efold (map (\<lambda>x. esum_of args msk (fst (snd x)) (snd (snd x))) SL)))))"
    if k: "k < g" for k
  proof -
    have kP: "drop k P = drop k G @ D" using k lG by (simp add: PGD)
    obtain y G' where dG: "drop k G = y # G'" using k lG by (cases "drop k G") auto
    have yt: "fst y = t" using dG Gt by (metis in_set_dropD list.set_intros(1))
    have GtD: "\<forall>x \<in> set (drop k G). fst x = t" using Gt by (auto dest: in_set_dropD)
    have W1: "filter (\<lambda>x. mem ?I (fst x - t)) (drop k G) = []"
      using GtD n0 by (force simp: filter_empty_conv)
    have W2: "filter (\<lambda>x. mem ?I (fst x - t)) D = filter (\<lambda>x. memL ?I (fst x - t)) D"
      using mR by (auto simp: PGD intro!: filter_cong)
    have W: "filter (\<lambda>x. mem ?I (fst x - t)) (drop k P) = SL"
      by (simp only: kP filter_append W1 W2 SL append_Nil)
    have U1: "filter (\<lambda>x. \<not> memL ?I (fst x - t)) (drop k G) = drop k G"
      by (rule filter_True) (use GtD n0 in force)
    have U: "filter (\<lambda>x. \<not> memL ?I (fst x - t)) (drop k P) = drop k UL"
      using k lG by (simp add: kP UL U1)
    show ?thesis unfolding rres_def kP dG list.case using yt W[unfolded kP dG] U[unfolded kP dG]
      by (cases y) (simp add: Let_def)
  qed
  have pop: "rw_pop t ax = (msk, c - g, outs @ map (\<lambda>y. map_option (\<lambda>e. e \<union> sw_out (\<union>) y)
      (map_option eunion (sw_query ecomp S))) ys, U', S)"
    by (simp add: rw_pop_def ax p lys Let_def)
  have vs: "map (\<lambda>y. map_option (\<lambda>e. e \<union> sw_out (\<union>) y) (map_option eunion (sw_query ecomp S))) ys
      = map (\<lambda>k. rres args msk (drop k P)) [0..<g]"
  proof (rule nth_equalityI)
    fix k assume "k < length (map (\<lambda>y. map_option (\<lambda>e. e \<union> sw_out (\<union>) y) (map_option eunion (sw_query ecomp S))) ys)"
    then have k: "k < g" using lys by simp
    show "map (\<lambda>y. map_option (\<lambda>e. e \<union> sw_out (\<union>) y) (map_option eunion (sw_query ecomp S))) ys ! k
        = map (\<lambda>k. rres args msk (drop k P)) [0..<g] ! k"
      using k lys out[OF k] rr[OF k] by (simp add: v Un_commute)
  qed (simp add: lys)
  have lD: "length D = c - g" using c by (simp add: D_def)
  have rw: "rwin args msk t (msk, c - g, outs @ map (\<lambda>k. rres args msk (drop k P)) [0..<g], U', S) D"
    using pp[THEN conjunct2, THEN conjunct1] rS lD dw by (simp add: rwin_def SL[symmetric])
  show ?thesis using g0 rw pop vs by (simp add: ax D_def)
qed


lemma rwin_Nil: "rwin args msk t ax [] \<longleftrightarrow> rwin args msk t' ax []"
  by (simp add: rwin_def)

lemma map_upt_split: "map f [0..<g + k] = map f [0..<g] @ map (\<lambda>i. f (g + i)) [0..<k]"
  by (induct k) auto

lemma rw_shift:
  assumes "rwin args msk (fst (hd P)) ax P" "List.sorted (map fst P)" "\<not> memL (args_ivl args) 0"
    "\<forall>x \<in> set P. memR (args_ivl args) (fst x - fst (hd P))" "length P \<le> n"
    "k = length (takeWhile (\<lambda>x. \<not> memR (args_ivl args) (nt - fst x)) P)"
  shows "rwin args msk (fst (hd (drop k P))) (rw_shift args nt n ax) (drop k P) \<and>
    fst (snd (snd (rw_shift args nt n ax))) = fst (snd (snd ax)) @ map (\<lambda>i. rres args msk (drop i P)) [0..<k]"
  using assms
proof (induct n arbitrary: ax P k)
  case 0
  then show ?case by simp
next
  case (Suc n)
  note r = Suc(2) and s = Suc(3) and n0 = Suc(4) and mR = Suc(5) and len = Suc(6) and k = Suc(7)
  let ?I = "args_ivl args"
  obtain to ax1 where f: "rw_front ax = (to, ax1)" by (metis surj_pair)
  have to: "to = (case P of [] \<Rightarrow> None | y # _ \<Rightarrow> Some (fst y))" and r1: "rwin args msk (fst (hd P)) ax1 P"
    and o1: "fst (snd (snd ax1)) = fst (snd (snd ax))"
    using rw_front[OF r s f] by simp_all
  show ?case
  proof (cases P)
    case Nil
    then show ?thesis using f to r1 o1 k by simp
  next
    case (Cons y P0)
    define t where "t = fst y"
    have tP: "t = fst (hd P)" by (simp add: t_def Cons)
    show ?thesis
    proof (cases "memR ?I (nt - t)")
      case True
      have k0: "k = 0" using k True by (simp add: Cons t_def)
      show ?thesis using f to r1 o1 True k0 by (simp add: Cons t_def)
    next
      case False
      define g where "g = length (takeWhile (\<lambda>x. fst x \<le> t) P)"
      have ne: "P \<noteq> []" using Cons by simp
      have pop: "0 < g \<and> rwin args msk t (rw_pop t ax1) (drop g P) \<and>
          fst (snd (snd (rw_pop t ax1))) = fst (snd (snd ax1)) @ map (\<lambda>k. rres args msk (drop k P)) [0..<g]"
        unfolding g_def by (rule rw_pop[OF r1[folded tP] s ne tP n0 mR[folded tP]])
      define P' where "P' = drop g P"
      have s': "List.sorted (map fst P')" using s by (simp add: P'_def drop_map[symmetric] sorted_wrt_drop)
      have G: "takeWhile (\<lambda>x. fst x \<le> t) P = take g P" by (simp add: g_def takeWhile_eq_take[symmetric])
      have ge: "\<forall>x \<in> set P. t \<le> fst x" using s by (simp add: Cons t_def)
      have Gt: "\<forall>x \<in> set (take g P). fst x = t"
        using ge G[symmetric] by (auto dest: set_takeWhileD intro: antisym)
      have kk: "takeWhile (\<lambda>x. \<not> memR ?I (nt - fst x)) P = take g P @ takeWhile (\<lambda>x. \<not> memR ?I (nt - fst x)) P'"
      proof -
        have "takeWhile (\<lambda>x. \<not> memR ?I (nt - fst x)) (take g P @ P') = take g P @ takeWhile (\<lambda>x. \<not> memR ?I (nt - fst x)) P'"
          by (rule takeWhile_append2) (use Gt False in auto)
        then show ?thesis by (simp add: P'_def)
      qed
      have lg: "g \<le> length P" by (simp add: g_def length_takeWhile_le)
      obtain to2 ax2 where f2: "rw_front (rw_pop t ax1) = (to2, ax2)" by (metis surj_pair)
      have to2: "to2 = (case P' of [] \<Rightarrow> None | y # _ \<Rightarrow> Some (fst y))" and r2: "rwin args msk t ax2 P'"
        and o2: "fst (snd (snd ax2)) = fst (snd (snd (rw_pop t ax1)))"
        using rw_front[OF pop[THEN conjunct2, THEN conjunct1, folded P'_def] s' f2] by simp_all
      show ?thesis
      proof (cases P')
        case Nil
        have kg: "k = g" using k kk Nil lg by simp
        have "rwin args msk (fst (hd (drop k P))) ax2 (drop k P)"
          using r2 Nil kg rwin_Nil by (metis P'_def)
        then show ?thesis using f to False f2 to2 Nil o2 pop o1 kg
          by (simp add: Cons t_def[symmetric] P'_def[symmetric])
      next
        case (Cons y' P1)
        define t' where "t' = fst y'"
        have tt: "t \<le> t'" using ge Cons by (simp add: P'_def t'_def) (metis in_set_dropD list.set_intros(1))
        have mv: "rwin args msk t' (rw_move args t' ax2) P' \<and>
            fst (snd (snd (rw_move args t' ax2))) = fst (snd (snd ax2))"
          by (rule rw_move[OF r2 s' tt])
        have hd': "fst (hd P') = t'" by (simp add: Cons t'_def)
        have mR': "\<forall>x \<in> set P'. memR ?I (fst x - fst (hd P'))"
        proof
          fix x assume "x \<in> set P'"
          then have "x \<in> set P" unfolding P'_def by (rule in_set_dropD)
          then have "memR ?I (fst x - t)" using mR tP by simp
          then show "memR ?I (fst x - fst (hd P'))" using tt hd' by (meson diff_le_mono2 memR_antimono)
        qed
        have len': "length P' \<le> n" using len pop[THEN conjunct1] by (simp add: P'_def)
        define k' where "k' = length (takeWhile (\<lambda>x. \<not> memR ?I (nt - fst x)) P')"
        have IH: "rwin args msk (fst (hd (drop k' P'))) (rw_shift args nt n (rw_move args t' ax2)) (drop k' P') \<and>
            fst (snd (snd (rw_shift args nt n (rw_move args t' ax2)))) =
            fst (snd (snd (rw_move args t' ax2))) @ map (\<lambda>i. rres args msk (drop i P')) [0..<k']"
          by (rule Suc(1)[OF _ s' n0 mR' len' k'_def]) (use mv hd' in simp)
        have kk': "k = g + k'" using k kk lg by (simp add: k'_def)
        have dd: "drop k P = drop k' P'" by (simp add: kk' P'_def add.commute)
        have sh: "rw_shift args nt (Suc n) ax = rw_shift args nt n (rw_move args t' ax2)"
          using f to False f2 to2 by (simp add: \<open>P = y # P0\<close> t_def[symmetric] Cons t'_def)
        show ?thesis unfolding sh dd using IH mv o2 pop o1
          by (simp add: kk' map_upt_split P'_def add.commute)
      qed
    qed
  qed
qed


lemma rrel_init: "rrel args msk 0 (rw_init msk) []"
  by (simp add: rrel_def rwin_def rw_init_def sw_rel_empty)

lemma rres_append:
  assumes ne: "xs \<noteq> []" and ys: "\<forall>y \<in> set ys. \<not> memR (args_ivl args) (fst y - fst (hd xs))"
  shows "rres args msk (xs @ ys) = rres args msk xs"
proof -
  obtain t e xs' where xs: "xs = (t, e) # xs'" using ne by (cases xs) auto
  have a: "filter (\<lambda>x. mem (args_ivl args) (fst x - t)) ys = []"
    using ys by (auto simp: xs filter_empty_conv)
  have b: "filter (\<lambda>x. \<not> memL (args_ivl args) (fst x - t)) ys = []"
    using ys by (auto simp: xs filter_empty_conv dest: not_memR_imp_memL)
  show ?thesis using a b by (simp add: rres_def xs Let_def)
qed

lemma rwin_hd:
  assumes s: "List.sorted (map fst P)" and le: "\<forall>x \<in> set P. fst x \<le> cur"
    and m: "\<forall>x \<in> set P. memR I (cur - fst x)"
  shows "\<forall>x \<in> set P. memR I (fst x - fst (hd P))"
proof (cases P)
  case (Cons y P')
  have h: "memR I (cur - fst y)" using m Cons by simp
  have "memR I (fst x - fst y)" if "x \<in> set P" for x
    using that le h by (meson diff_le_mono memR_antimono)
  then show ?thesis using Cons by simp
qed simp

lemma takeWhile_eq_take_split:
  assumes "\<forall>x \<in> set (take n xs). P x" "\<forall>x \<in> set (drop n xs). \<not> P x" "n \<le> length xs"
  shows "length (takeWhile P xs) = n"
proof -
  have "takeWhile P (take n xs @ drop n xs) = take n xs"
    using takeWhile_dropWhile_split[OF assms(1,2)] by blast
  then show ?thesis using assms(3) by simp
qed

lemma sorted_memR_drop:
  assumes s: "List.sorted (map fst P)" and h: "P \<noteq> [] \<Longrightarrow> memR I (nt - fst (hd P))"
  shows "\<forall>x \<in> set P. memR I (nt - fst x)"
proof (cases P)
  case (Cons y P')
  have h: "memR I (nt - fst y)" using h Cons by simp
  have "memR I (nt - fst x)" if "x \<in> set P" for x
    using that s h Cons by (auto intro: memR_antimono[OF h] diff_le_mono2)
  then show ?thesis by simp
qed simp

lemma rrel_shift:
  assumes r: "rrel args msk cur ax L" and nt: "cur \<le> nt" and n0: "\<not> memL (args_ivl args) 0"
  shows "rrel args msk nt (rw_shift args nt (fst (snd ax)) ax) L"
proof -
  let ?I = "args_ivl args"
  define n where "n = length (fst (snd (snd ax)))"
  define P where "P = drop n L"
  have nL: "n \<le> length L" and outs: "fst (snd (snd ax)) = map (\<lambda>k. rres args msk (drop k L)) [0..<n]"
    and s: "List.sorted (map fst L)" and le: "\<forall>x \<in> set L. fst x \<le> cur"
    and tk: "\<forall>x \<in> set (take n L). \<not> memR ?I (cur - fst x)"
    and dr: "\<forall>x \<in> set P. memR ?I (cur - fst x)"
    and rw: "rwin args msk (fst (hd P)) ax P"
    using r by (simp_all add: rrel_def n_def P_def Let_def)
  have sP: "List.sorted (map fst P)" using s by (simp add: P_def drop_map[symmetric] sorted_wrt_drop)
  have leP: "\<forall>x \<in> set P. fst x \<le> cur" using le by (auto simp: P_def dest: in_set_dropD)
  have c: "fst (snd ax) = length P" using rw by (cases ax) (simp add: rwin_def)
  define k where "k = length (takeWhile (\<lambda>x. \<not> memR ?I (nt - fst x)) P)"
  have sh: "rwin args msk (fst (hd (drop k P))) (rw_shift args nt (fst (snd ax)) ax) (drop k P) \<and>
      fst (snd (snd (rw_shift args nt (fst (snd ax)) ax))) = fst (snd (snd ax)) @ map (\<lambda>i. rres args msk (drop i P)) [0..<k]"
    by (rule rw_shift[OF rw sP n0 rwin_hd[OF sP leP dr] _ k_def]) (simp add: c)
  define ax' where "ax' = rw_shift args nt (fst (snd ax)) ax"
  have kP: "k \<le> length P" by (simp add: k_def length_takeWhile_le)
  have e: "map (\<lambda>i. rres args msk (drop i P)) [0..<k] = map (\<lambda>i. rres args msk (drop (n + i) L)) [0..<k]"
    by (simp add: P_def add.commute)
  have o': "fst (snd (snd ax')) = map (\<lambda>j. rres args msk (drop j L)) [0..<n + k]"
    using sh unfolding map_upt_split by (simp only: ax'_def outs e)
  have ln: "length (fst (snd (snd ax'))) = n + k" using o' by simp
  have dd: "drop (n + k) L = drop k P" by (simp add: P_def add.commute)
  have tt: "take (n + k) L = take n L @ take k P" by (simp add: P_def take_add)
  have tk': "\<forall>x \<in> set (take k P). \<not> memR ?I (nt - fst x)"
    by (simp add: k_def takeWhile_eq_take[symmetric]) (auto dest: set_takeWhileD)
  have tkn: "\<forall>x \<in> set (take n L). \<not> memR ?I (nt - fst x)"
  proof
    fix x assume "x \<in> set (take n L)"
    then have "\<not> memR ?I (cur - fst x)" using tk by blast
    then show "\<not> memR ?I (nt - fst x)" using nt by (meson diff_le_mono memR_antimono)
  qed
  have dr': "\<forall>x \<in> set (drop k P). memR ?I (nt - fst x)"
  proof (rule sorted_memR_drop)
    show "List.sorted (map fst (drop k P))" using sP by (simp add: drop_map[symmetric] sorted_wrt_drop)
    assume ne: "drop k P \<noteq> []"
    have "hd (drop k P) = hd (dropWhile (\<lambda>x. \<not> memR ?I (nt - fst x)) P)"
      by (simp add: k_def dropWhile_eq_drop[symmetric])
    moreover have "dropWhile (\<lambda>x. \<not> memR ?I (nt - fst x)) P \<noteq> []"
      using ne by (simp add: k_def dropWhile_eq_drop[symmetric])
    ultimately show "memR ?I (nt - fst (hd (drop k P)))"
      by (metis hd_dropWhile)
  qed
  show ?thesis unfolding ax'_def[symmetric] rrel_def Let_def ln dd tt
    using o' nL kP s le nt tkn tk' dr' sh by (auto simp: ax'_def P_def)
qed


lemma rrel_update:
  assumes r: "rrel args msk cur ax L" and nt: "cur \<le> nt" and n0: "\<not> memL (args_ivl args) 0"
  shows "rrel args msk nt (rw_update args nt l r ax) (L @ [(nt, l, r)])"
proof -
  let ?I = "args_ivl args"
  define ax1 where "ax1 = rw_shift args nt (fst (snd ax)) ax"
  have r1: "rrel args msk nt ax1 L" unfolding ax1_def by (rule rrel_shift[OF r nt n0])
  define n where "n = length (fst (snd (snd ax1)))"
  define P where "P = drop n L"
  have nL: "n \<le> length L" and outs: "fst (snd (snd ax1)) = map (\<lambda>k. rres args msk (drop k L)) [0..<n]"
    and s: "List.sorted (map fst L)" and le: "\<forall>x \<in> set L. fst x \<le> nt"
    and tk: "\<forall>x \<in> set (take n L). \<not> memR ?I (nt - fst x)"
    and dr: "\<forall>x \<in> set P. memR ?I (nt - fst x)"
    and rw: "rwin args msk (fst (hd P)) ax1 P"
    using r1 by (simp_all add: rrel_def n_def P_def Let_def)
  have sP: "List.sorted (map fst P)" using s by (simp add: P_def drop_map[symmetric] sorted_wrt_drop)
  obtain to ax2 where f: "rw_front ax1 = (to, ax2)" by (metis surj_pair)
  have to: "to = (case P of [] \<Rightarrow> None | y # _ \<Rightarrow> Some (fst y))" and r2: "rwin args msk (fst (hd P)) ax2 P"
    and o2: "fst (snd (snd ax2)) = fst (snd (snd ax1))"
    using rw_front[OF rw sP f] by simp_all
  obtain c outs U S where ax2: "ax2 = (msk, c, outs, U, S)" using r2 by (cases ax2) (auto simp: rwin_def)
  define t where "t = fst (hd P)"
  have c: "c = length P" and rU: "sw_rel (\<union>) id U (map (\<lambda>x. (fst x, fst (snd x))) (filter (\<lambda>x. \<not> memL ?I (fst x - t)) P))"
    and rS: "sw_rel ecomp snd S (map (rent args msk) (filter (\<lambda>x. memL ?I (fst x - t)) P))"
    using r2 by (simp_all add: rwin_def ax2 t_def)
  have leP: "\<forall>x \<in> set P. fst x \<le> nt" using le by (auto simp: P_def dest: in_set_dropD)
  define P' where "P' = P @ [(nt, l, r)]"
  have u: "rw_update args nt l r ax = (if (case to of None \<Rightarrow> False | Some t \<Rightarrow> memL ?I (nt - t))
      then (msk, Suc c, outs, U, sw_push ecomp snd nt (l, esum_of args msk l r) S)
      else (msk, Suc c, outs, sw_push (\<union>) id nt l U, S))"
    by (simp add: rw_update_def ax1_def[symmetric] f ax2)
  have rw': "rwin args msk (fst (hd P')) (rw_update args nt l r ax) P'"
  proof (cases P)
    case Nil
    have to': "to = None" using to Nil by simp
    have "sw_rel (\<union>) id U []" "sw_rel ecomp snd S []" using rU rS Nil by simp_all
    then show ?thesis using sw_rel_push[OF sw_assoc_Un \<open>sw_rel (\<union>) id U []\<close>, of nt l] n0 c Nil
      by (simp add: u to' rwin_def P'_def)
  next
    case (Cons y P0)
    have to': "to = Some t" using to Cons by (simp add: t_def)
    have hd': "fst (hd (P @ [(nt, l, r)])) = t" by (simp add: t_def Cons)
    show ?thesis
    proof (cases "memL ?I (nt - t)")
      case True
      have "sw_rel ecomp snd (sw_push ecomp snd nt (l, esum_of args msk l r) S)
          (map (rent args msk) (filter (\<lambda>x. memL ?I (fst x - t)) P) @ [(nt, l, esum_of args msk l r)])"
        by (rule sw_rel_push[OF sw_assoc_ecomp rS])
      then show ?thesis using True rU c
        by (simp add: u to' rwin_def hd' P'_def rent_def del: fst_rent)
    next
      case False
      have "\<not> memL ?I (fst x - t)" if "x \<in> set P" for x
        using that leP False by (meson diff_le_mono memL_mono)
      then have nS: "filter (\<lambda>x. memL ?I (fst x - t)) P = []"
        by (simp add: filter_empty_conv)
      have nU: "filter (\<lambda>x. \<not> memL ?I (fst x - t)) P = P"
        using nS by (simp add: filter_empty_conv)
      have "sw_rel (\<union>) id (sw_push (\<union>) id nt l U) (map (\<lambda>x. (fst x, fst (snd x))) P @ [(nt, l)])"
        using sw_rel_push[OF sw_assoc_Un rU, of nt l] nU by simp
      then show ?thesis using False rS c nS nU
        by (simp add: u to' rwin_def hd' P'_def)
    qed
  qed
  have o': "fst (snd (snd (rw_update args nt l r ax))) = fst (snd (snd ax1))"
    by (simp add: u o2[symmetric] ax2)
  have ra: "rres args msk (drop k (L @ [(nt, l, r)])) = rres args msk (drop k L)" if k: "k < n" for k
  proof -
    have ne: "drop k L \<noteq> []" using k nL by simp
    have "hd (drop k L) \<in> set (take n L)" using k nL
      by (auto simp: hd_drop_conv_nth in_set_conv_nth intro!: exI[of _ k])
    then have "\<not> memR ?I (nt - fst (hd (drop k L)))" using tk by blast
    then show ?thesis using k nL by (simp add: rres_append[OF ne])
  qed
  have om: "map (\<lambda>k. rres args msk (drop k (L @ [(nt, l, r)]))) [0..<n] = map (\<lambda>k. rres args msk (drop k L)) [0..<n]"
    using ra by simp
  have dd: "drop n (L @ [(nt, l, r)]) = P'" using nL by (simp add: P_def P'_def)
  have tt: "take n (L @ [(nt, l, r)]) = take n L" using nL by simp
  have s': "List.sorted (map fst (L @ [(nt, l, r)]))" using s le by (simp add: sorted_append)
  show ?thesis unfolding rrel_def Let_def o' n_def[symmetric] dd tt
    using nL outs om s' le tk dr rw' by (simp add: P'_def)
qed

lemma rrel_eval:
  assumes r: "rrel args msk cur ax L" and nt: "cur \<le> nt" and n0: "\<not> memL (args_ivl args) 0"
    and e: "rw_eval args nt ax = (zs, ax')"
  shows "length zs = length (takeWhile (\<lambda>x. \<not> memR (args_ivl args) (nt - fst x)) L) \<and>
    zs = map (\<lambda>k. rres args msk (drop k L)) [0..<length zs] \<and>
    rrel args msk nt ax' (drop (length zs) L)"
proof -
  let ?I = "args_ivl args"
  define ax1 where "ax1 = rw_shift args nt (fst (snd ax)) ax"
  have r1: "rrel args msk nt ax1 L" unfolding ax1_def by (rule rrel_shift[OF r nt n0])
  obtain m c outs U S where ax1: "ax1 = (m, c, outs, U, S)" by (metis prod_cases5)
  have zs: "zs = outs" and ax': "ax' = (m, c, [], U, S)" using e by (simp_all add: rw_eval_def ax1_def[symmetric] ax1)
  have nL: "length outs \<le> length L" and outs: "outs = map (\<lambda>k. rres args msk (drop k L)) [0..<length outs]"
    and s: "List.sorted (map fst L)" and le: "\<forall>x \<in> set L. fst x \<le> nt"
    and tk: "\<forall>x \<in> set (take (length outs) L). \<not> memR ?I (nt - fst x)"
    and dr: "\<forall>x \<in> set (drop (length outs) L). memR ?I (nt - fst x)"
    and rw: "rwin args msk (fst (hd (drop (length outs) L))) ax1 (drop (length outs) L)"
    using r1 by (simp_all add: rrel_def ax1 Let_def)
  have k: "length (takeWhile (\<lambda>x. \<not> memR ?I (nt - fst x)) L) = length outs"
    by (rule takeWhile_eq_take_split[OF tk _ nL]) (use dr in auto)
  have rw': "rwin args msk (fst (hd (drop (length outs) L))) ax' (drop (length outs) L)"
    using rw by (simp add: rwin_def ax1 ax')
  have "rrel args msk nt ax' (drop (length outs) L)"
    using rw' s le dr by (auto simp: rrel_def ax' drop_map[symmetric] sorted_wrt_drop dest: in_set_dropD)
  then show ?thesis using k outs zs by simp
qed

subsection \<open>Verdicts\<close>

text \<open>The summaries of the interval compose to the tuples alive in it, and the verdict is the
  kernel's over ascending columns.\<close>

lemma eunion_esum_of: "eunion (esum_of args msk l r) = r"
  by (auto simp: esum_of_eq eunion_def esemi_def)

lemma efold_rel_alive:
  fixes xs :: "(ts \<times> event_data list set \<times> event_data list set) list"
  assumes pos: "args_pos args" and ne: "xs \<noteq> []"
    and id: "\<forall>x \<in> set xs. \<forall>a \<in> snd (snd x). eproj msk a = a"
  shows "eunion (the (efold (map (\<lambda>x. esum_of args msk (fst (snd x)) (snd (snd x))) xs))) = rel_alive xs"
  using ne id
proof (induct xs rule: rel_alive.induct)
  case (2 t l r)
  then show ?case by (simp add: sw_comp_def eunion_esum_of)
next
  case (3 t l r y ys)
  let ?f = "\<lambda>x. esum_of args msk (fst (snd x)) (snd (snd x))"
  obtain E where E: "efold (map ?f (y # ys)) = Some E" by simp
  have IH: "eunion E = rel_alive (y # ys)" using 3(1) 3(3) E by simp
  have e: "esum_of args msk l r = (r - l, r \<inter> l)"
    using 3(3) pos by (auto simp: esum_of_eq esemi_def)
  obtain a2 r2 where E2: "E = (a2, r2)" by (cases E)
  have "eunion (ecomp (r - l, r \<inter> l) (a2, r2)) = (r \<inter> l) \<union> (r \<inter> (a2 \<union> r2))"
    by (auto simp: ecomp_alt eunion_def)
  then show ?case using E IH by (simp add: sw_comp_def e E2 eunion_def)
qed simp

lemma rel_alive_sub: "xs \<noteq> [] \<Longrightarrow> rel_alive xs \<subseteq> snd (snd (hd xs))"
  by (induct xs rule: rel_alive.induct) auto

lemma etabc_rel_alive:
  assumes f: "eframe k c" and w: "\<forall>x \<in> set xs. table k (fst (snd x)) \<and> table k (snd (snd x))"
  shows "etabc k c (rel_alive xs) = rel_alive (eauxlist3 k c k c xs)"
  using w
proof (induct xs rule: rel_alive.induct)
  case (3 t l r y ys)
  have tl: "table k l" "table k r" using 3(2) by simp_all
  have ta: "table k (rel_alive (y # ys))"
    using rel_alive_sub[of "y # ys"] 3(2) by (auto simp: table_def)
  show ?case using 3 tl ta
    by (simp add: eauxlist3_def etabc_Un_img etabc_Int[OF f] table_Int)
qed (simp_all add: eauxlist3_def empty_table_def)

lemma foldr_Un_snd: "foldr (\<lambda>(_, l, _) X. l \<union> X) xs {} = (\<Union>x \<in> set xs. fst (snd x))"
  by (induct xs) auto

lemma release_verdict_filter:
  assumes s: "List.sorted (map fst L)" and L: "L = (t, e) # L'"
  shows "release_verdict args L = (let W = filter (\<lambda>x. mem (args_ivl args) (fst x - t)) L in
     if W = [] then ([], unit_table)
     else (args_R args, (\<Union>x \<in> set (filter (\<lambda>x. \<not> memL (args_ivl args) (fst x - t)) L). fst (snd x)) \<union> rel_alive W))"
proof -
  let ?I = "args_ivl args"
  have rv: "release_verdict args L = (let pre = takeWhile (\<lambda>x. \<not> memL ?I (fst x - t)) L;
      win = takeWhile (\<lambda>x. memR ?I (fst x - t)) (dropWhile (\<lambda>x. \<not> memL ?I (fst x - t)) L) in
      if win = [] then ([], unit_table)
      else (args_R args, foldr (\<lambda>(_, l, _) X. l \<union> X) pre empty_table \<union> rel_alive win))"
    unfolding release_verdict_def L by (simp only: list.case prod.case Let_def case_prod_beta' fst_conv)
  have a: "takeWhile (\<lambda>x. \<not> memL ?I (fst x - t)) L = filter (\<lambda>x. \<not> memL ?I (fst x - t)) L \<and>
      dropWhile (\<lambda>x. \<not> memL ?I (fst x - t)) L = filter (\<lambda>x. \<not> \<not> memL ?I (fst x - t)) L"
    by (rule sorted_takeWhile_filter[OF s, of "\<lambda>u. \<not> memL ?I (u - t)"]) (meson diff_le_mono memL_mono)
  have s2: "List.sorted (map fst (filter (\<lambda>x. memL ?I (fst x - t)) L))" using s by (simp add: sorted_filter)
  have b: "takeWhile (\<lambda>x. memR ?I (fst x - t)) (filter (\<lambda>x. memL ?I (fst x - t)) L) =
      filter (\<lambda>x. memR ?I (fst x - t)) (filter (\<lambda>x. memL ?I (fst x - t)) L)"
    using sorted_takeWhile_filter[OF s2, of "\<lambda>u. memR ?I (u - t)"] by (meson diff_le_mono memR_antimono)
  have c: "filter (\<lambda>x. memR ?I (fst x - t)) (filter (\<lambda>x. memL ?I (fst x - t)) L) = filter (\<lambda>x. mem ?I (fst x - t)) L"
    by (simp add: filter_filter conj_commute)
  show ?thesis using a b c by (simp add: rv Let_def foldr_Un_snd empty_table_def)
qed


lemma eproj_emsk_same:
  assumes f: "eframe kR cR" and l: "length a = length cR"
  shows "eproj (emsk cR cR) a = a"
proof -
  have dm: "emsk_args (eargs cR cR args) (emsk cR cR)"
    unfolding emsk_def by (rule emsk_args_dargs[OF eframeD(2)[OF f] eframeD(2)[OF f] order_refl])
  have "eproj (emsk cR cR) a = restrict cR cR a"
    using emsk_args_dproj[OF dm] l by simp
  then show ?thesis using restrict_idle[OF eframeD(4)[OF f]] l by (simp add: wf_tuple_def)
qed

lemma filter_eauxlist3: "filter (\<lambda>x. P (fst x)) (eauxlist3 kL cL kR cR L) = eauxlist3 kL cL kR cR (filter (\<lambda>x. P (fst x)) L)"
  by (induct L) (auto simp: eauxlist3_def)

lemma etres_release_verdict:
  assumes fR: "eframe kR cR" and s: "List.sorted (map fst L)"
    and w: "\<forall>x \<in> set L. ftable kR (fst (snd x)) \<and> ftable kR (snd (snd x))"
    and aR: "args_R args = kR" and pos: "args_pos args"
  shows "etres kR cR (release_verdict args L) (rres (eargs cR cR args) (emsk cR cR) (eauxlist3 kR cR kR cR L))"
proof (cases L)
  case Nil
  then show ?thesis by (simp add: release_verdict_def rres_def etres_def eauxlist3_def)
next
  case (Cons y L')
  obtain t e where y: "y = (t, e)" by (cases y)
  let ?I = "args_ivl args"
  let ?E = "eauxlist3 kR cR kR cR"
  define W where "W = filter (\<lambda>x. mem ?I (fst x - t)) L"
  define U where "U = filter (\<lambda>x. \<not> memL ?I (fst x - t)) L"
  have rv: "release_verdict args L = (if W = [] then ([], unit_table) else (kR, (\<Union>x \<in> set U. fst (snd x)) \<union> rel_alive W))"
    using release_verdict_filter[OF s, of t e L' args] Cons y by (simp add: W_def U_def Let_def aR)
  have EL: "?E L = (t, etabc kR cR (fst e), etabc kR cR (snd e)) # ?E L'"
    by (simp add: Cons y eauxlist3_def split_beta)
  have EW: "filter (\<lambda>x. mem ?I (fst x - t)) (?E L) = ?E W"
    unfolding W_def by (rule filter_eauxlist3[where P = "\<lambda>u. mem ?I (u - t)"])
  have EU: "filter (\<lambda>x. \<not> memL ?I (fst x - t)) (?E L) = ?E U"
    unfolding U_def by (rule filter_eauxlist3[where P = "\<lambda>u. \<not> memL ?I (u - t)"])
  have EN: "?E W = [] \<longleftrightarrow> W = []" by (simp add: eauxlist3_def)
  have rr: "rres (eargs cR cR args) (emsk cR cR) (?E L) = (if W = [] then None else
      Some ((\<Union>x \<in> set (?E U). fst (snd x)) \<union> eunion (the (efold (map (\<lambda>x. esum_of (eargs cR cR args) (emsk cR cR) (fst (snd x)) (snd (snd x))) (?E W))))))"
  proof -
    have "rres (eargs cR cR args) (emsk cR cR) (?E L) = (let W' = filter (\<lambda>x. mem ?I (fst x - t)) (?E L) in
        if W' = [] then None else Some ((\<Union>x \<in> set (filter (\<lambda>x. \<not> memL ?I (fst x - t)) (?E L)). fst (snd x)) \<union>
          eunion (the (efold (map (\<lambda>x. esum_of (eargs cR cR args) (emsk cR cR) (fst (snd x)) (snd (snd x))) W')))))"
      by (simp only: rres_def EL list.case prod.case eargs_simps)
    then show ?thesis by (simp only: EW EU EN Let_def)
  qed
  show ?thesis
  proof (cases "W = []")
    case True
    then show ?thesis by (simp add: rv rr etres_def)
  next
    case False
    have wW: "\<forall>x \<in> set W. table kR (fst (snd x)) \<and> table kR (snd (snd x))" using w by (auto simp: W_def)
    have idW: "\<forall>x \<in> set (?E W). \<forall>a \<in> snd (snd x). eproj (emsk cR cR) a = a"
      by (auto simp: eauxlist3_def etabc_def restrict_def intro!: eproj_emsk_same[OF fR])
    have ra: "eunion (the (efold (map (\<lambda>x. esum_of (eargs cR cR args) (emsk cR cR) (fst (snd x)) (snd (snd x))) (?E W))))
        = rel_alive (?E W)"
      by (rule efold_rel_alive[OF _ _ idW]) (use pos False in \<open>simp_all add: eauxlist3_def\<close>)
    have ea: "etabc kR cR (rel_alive W) = rel_alive (?E W)" by (rule etabc_rel_alive[OF fR wW])
    have eu: "etabc kR cR (\<Union>x \<in> set U. fst (snd x)) = (\<Union>x \<in> set (?E U). fst (snd x))"
      by (force simp: etabc_def eauxlist3_def)
    have tU: "ftable kR (\<Union>x \<in> set U. fst (snd x))" using w by (auto simp: U_def table_def)
    have tW: "ftable kR (rel_alive W)"
    proof -
      have "hd W \<in> set W" by (rule hd_in_set[OF False])
      then have "hd W \<in> set L" unfolding W_def by (rule subsetD[OF filter_is_subset])
      then have "ftable kR (snd (snd (hd W)))" using w by blast
      then show ?thesis using rel_alive_sub[OF False] by (auto simp: table_def intro: finite_subset)
    qed
    show ?thesis using False tU tW
      by (simp add: rv rr etres_def ra ea[symmetric] eu[symmetric] etabc_Un_img)
  qed
qed

subsection \<open>Kernel entries\<close>

lemma eframe_same_set: "eframe kL cL \<Longrightarrow> eframe kR cR \<Longrightarrow> set kL = set kR \<Longrightarrow> cL = cR"
  using sorted_distinct_set_unique[of cL cR] by (auto simp: eframe_def strict_sorted_iff)

lemma etabc_reorder_same:
  assumes fR: "eframe kR cR" and fL: "eframe kL cL" and LR: "set kL = set kR" and t: "ftable kL l"
  shows "etabc kR cR (reorder kR kL l) = etabc kL cL l" and "ftable kR (reorder kR kL l)"
proof -
  have c: "cL = cR" by (rule eframe_same_set[OF fL fR LR])
  have sub: "set cR \<subseteq> set kR" using fR by (simp add: eframe_def)
  have len: "length kL = length kR"
    using eframeD(1)[OF fL] eframeD(1)[OF fR] LR by (metis distinct_card)
  show "etabc kR cR (reorder kR kL l) = etabc kL cL l"
    using sub by (auto simp: reorder_def etabc_def c restrict_restrict image_image)
  show "ftable kR (reorder kR kL l)"
  proof (cases "kR = kL")
    case True
    then show ?thesis using t by (simp add: reorder_def)
  next
    case False
    then show ?thesis using t by (auto simp: reorder_def table_def wf_tuple_def restrict_map)
  qed
qed

lemma length_takeWhile_eauxlist3:
  "length (takeWhile (\<lambda>x. P (fst x)) (eauxlist3 kL cL kR cR L)) = length (takeWhile (\<lambda>x. P (fst x)) L)"
  by (induct L) (auto simp: eauxlist3_def)

lemma drop_eauxlist3: "drop k (eauxlist3 kL cL kR cR L) = eauxlist3 kL cL kR cR (drop k L)"
  by (simp add: eauxlist3_def drop_map)

(*<*)
end
(*>*)
