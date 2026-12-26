(*<*)
theory Indexed_Views
  imports Indexed_Tables Multiway_Join
begin
(*>*)

section \<open>Views of indexed tables\<close>

text \<open>A union or an anti-join of large tables that a join only looks into need not be built.  A
  view describes it by the tables that it is computed from, and a look-up in the view asks their
  clusterings.  A view is a table, a union, or a selection of the tuples that pass a test: a
  comparison, the absence of the tuple or of its projection from another view, or its presence
  among the keys of another view.\<close>

subsection \<open>Views\<close>

text \<open>A table that was built from a view carries the view's weight and whether its tables lack
  clusterings (@{text vweight} and @{text vbare} below).\<close>

datatype view = VTab "(nat \<times> bool) option" itable | VOr view view | VSel view test
  and test = TCmp "Formula.trm \<times> bool \<times> mconstraint \<times> Formula.trm" | TNotIn "bool list option" view
  | TKey tkey view

fun vkey :: "bool list option \<Rightarrow> event_data tuple \<Rightarrow> event_data tuple" where
  "vkey None x = x"
| "vkey (Some msk) x = eproj msk x"

primrec vset :: "view \<Rightarrow> utable" and passes :: "test \<Rightarrow> event_data tuple \<Rightarrow> bool" where
  "vset (VTab w A) = iset A"
| "vset (VOr V W) = vset V \<union> vset W"
| "vset (VSel V t) = Set.filter (passes t) (vset V)"
| "passes (TCmp c) x = ueval_constraint c x"
| "passes (TNotIn k V) x = (vkey k x \<notin> vset V)"
| "passes (TKey f V) x = (x \<in> kimg f (vset V))"

abbreviation vtab :: "utable \<Rightarrow> view" where
  "vtab X \<equiv> VTab None (itab X)"

subsection \<open>Sizes\<close>

text \<open>The sizes of the tables bound that of the view (@{text leaves_room}), which suffices to
  choose between equal computations.  The multi-way join needs the number of the view's tuples
  (@{text vroom}): it is counted up to the bound, and a tuple of a union's second operand counts
  only if the first one lacks it.  The count is right for finite tables; the test for them is
  free on trees.  Without tuples in its tables, a view has none (@{text vnone}); the converse fails,
  as a selection may keep nothing, but the test only saves time.\<close>

fun leaves_room :: "nat \<Rightarrow> view \<Rightarrow> nat" where
  "leaves_room n (VTab w A) = room n (iset A)"
| "leaves_room n (VOr V W) = leaves_room (leaves_room n V) W"
| "leaves_room n (VSel V t) = leaves_room n V"

definition vfew :: "nat \<Rightarrow> view \<Rightarrow> view \<Rightarrow> bool" where
  "vfew k V W = few k (\<lambda>n. leaves_room n V) (\<lambda>n. leaves_room n W)"

definition vsmall :: "view \<Rightarrow> bool" where
  "vsmall V \<longleftrightarrow> 0 < leaves_room 64 V"

fun vfin :: "view \<Rightarrow> bool" where
  "vfin (VTab w A) = finite (iset A)"
| "vfin (VOr V W) = (vfin V \<and> vfin W)"
| "vfin (VSel V t) = vfin V"

lemma vfin_finite: "vfin V \<Longrightarrow> finite (vset V)"
  by (induct V rule: vfin.induct) auto

fun vnone :: "view \<Rightarrow> bool" where
  "vnone (VTab w A) = Set.is_empty (iset A)"
| "vnone (VOr V W) = (vnone V \<and> vnone W)"
| "vnone (VSel V t) = vnone V"

lemma vnone_empty: "vnone V \<Longrightarrow> vset V = {}"
  by (induct V rule: vnone.induct) auto

text \<open>Views share their parts, but look-ups walk them as trees, whose size can double with every
  let.  The weight of a view is the number of the tree's leaves, counted up to a bound; heavier views
  are built.  The bound 256 is a measured compromise: with 64, four nested unions of four selections
  each are built although a join only looks into them.\<close>

definition max_weight :: nat where
  "max_weight = 256"

fun weight_room :: "nat \<Rightarrow> view \<Rightarrow> nat" and test_room :: "nat \<Rightarrow> test \<Rightarrow> nat" where
  "weight_room n (VTab w A) = n - (case w of None \<Rightarrow> 1 | Some (m, _) \<Rightarrow> m)"
| "weight_room n (VOr V W) = (let m = weight_room n V in if m = 0 then 0 else weight_room m W)"
| "weight_room n (VSel V t) = (let m = weight_room n V in if m = 0 then 0 else test_room m t)"
| "test_room n (TCmp c) = n"
| "test_room n (TNotIn k V) = weight_room n V"
| "test_room n (TKey f V) = weight_room n V"

definition vweight :: "view \<Rightarrow> nat" where
  "vweight V = Suc max_weight - weight_room (Suc max_weight) V"

text \<open>Whether look-ups by a key find no clusterings, so that the view is computed for them.  A small
  side of a union is no obstacle, as it is clustered at once (@{text clu_or} below).\<close>

fun vbare :: "view \<Rightarrow> bool" where
  "vbare (VTab w A) = (case w of None \<Rightarrow> ibare A | Some (_, b) \<Rightarrow> b)"
| "vbare (VOr V W) \<longleftrightarrow> vbare V \<and> \<not> vsmall V \<or> vbare W \<and> \<not> vsmall W"
| "vbare (VSel V t) = vbare V"

definition origin :: "view \<Rightarrow> (nat \<times> bool) option" where
  "origin V = Some (vweight V, vbare V)"

subsection \<open>Look-up and membership\<close>

text \<open>The clustering of a view by a key, where the clusterings of its tables give one.  If only one
  side of a union has it and the other side is small, the small side is clustered at once.\<close>

definition clu_or :: "tkey \<Rightarrow> view \<Rightarrow> view \<Rightarrow> (event_data tuple \<Rightarrow> utable) option \<Rightarrow>
    (event_data tuple \<Rightarrow> utable) option \<Rightarrow> (event_data tuple \<Rightarrow> utable) option" where
  "clu_or f V W g h = (let un = (\<lambda>g h y. g y \<union> h y);
       now = (\<lambda>V. ebucket (cluster (kapp f) (vset V))) in case (g, h) of
     (Some g, Some h) \<Rightarrow> Some (un g h)
   | (Some g, None) \<Rightarrow> if vsmall W then Some (un g (now W)) else None
   | (None, Some h) \<Rightarrow> if vsmall V then Some (un (now V) h) else None
   | (None, None) \<Rightarrow> None)"

definition has_key :: "tkey \<Rightarrow> view \<Rightarrow> (event_data tuple \<Rightarrow> utable) option \<Rightarrow>
    event_data tuple \<Rightarrow> bool" where
  "has_key f V h = (case h of Some h \<Rightarrow> (\<lambda>y. \<not> Set.is_empty (h y))
     | None \<Rightarrow> let K = kimg f (vset V) in (\<lambda>y. y \<in> K))"

fun vclu :: "view \<Rightarrow> tkey \<Rightarrow> (event_data tuple \<Rightarrow> utable) option"
  and vmem :: "view \<Rightarrow> event_data tuple \<Rightarrow> bool"
  and vtest :: "test \<Rightarrow> event_data tuple \<Rightarrow> bool" where
  "vclu (VTab w A) f = (case iclu A f of None \<Rightarrow> None | Some m \<Rightarrow> Some (ebucket m))"
| "vclu (VOr V W) f = clu_or f V W (vclu V f) (vclu W f)"
| "vclu (VSel V t) f = (case vclu V f of None \<Rightarrow> None
     | Some h \<Rightarrow> let p = vtest t in Some (\<lambda>y. Set.filter p (h y)))"
| "vmem (VTab w A) = (let T = iset A in (\<lambda>x. x \<in> T))"
| "vmem (VOr V W) = (let p = vmem V; q = vmem W in (\<lambda>x. p x \<or> q x))"
| "vmem (VSel V t) = (let p = vmem V; q = vtest t in (\<lambda>x. p x \<and> q x))"
| "vtest (TCmp c) = ueval_constraint c"
| "vtest (TNotIn k V) = (let p = vmem V in (\<lambda>x. \<not> p (vkey k x)))"
| "vtest (TKey f V) = has_key f V (vclu V f)"

lemma vclu_vmem_vtest:
  "vclu V f = Some h \<Longrightarrow> h = (\<lambda>y. {x \<in> vset V. kapp f x = Some y})"
  "vmem V = (\<lambda>x. x \<in> vset V)"
  "vtest t = passes t"
proof (induct V f and V and t arbitrary: h and and rule: vclu_vmem_vtest.induct)
  case (2 V W f)
  then show ?case
    by (auto simp: clu_or_def Let_def ebucket_cluster intro!: ext split: option.splits if_splits)
next
  case (9 f V)
  show ?case
  proof (cases "vclu V f")
    case (Some h)
    then show ?thesis using 9[OF Some] by (auto simp: has_key_def fun_eq_iff kimg_iff)
  qed (simp add: has_key_def fun_eq_iff)
qed (auto simp: ebucket_cluster intro!: ext dest!: iclu_cluster split: option.splits)

lemmas vmem_iff = vclu_vmem_vtest(2) and vtest_passes = vclu_vmem_vtest(3)

lemma vclu_Some: "vclu V f = Some h \<Longrightarrow> h y = {x \<in> vset V. kapp f x = Some y}"
  by (drule vclu_vmem_vtest(1)) simp

text \<open>The table of a view.  A difference of tables takes the time of the smaller one.\<close>

lemma vset_code[code]:
  "vset (VTab w A) = iset A"
  "vset (VOr V W) = vset V \<union> vset W"
  "vset (VSel V t) = (case t of TNotIn None (VTab w B) \<Rightarrow> vset V - iset B
     | _ \<Rightarrow> Set.filter (vtest t) (vset V))"
  by (auto simp: vtest_passes split: test.split option.split view.split)

fun vroom_where :: "(event_data tuple \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> view \<Rightarrow> nat" where
  "vroom_where p n (VTab w A) = room_where p n (iset A)"
| "vroom_where p n (VOr V W) = (let m = vroom_where p n V in
     if m = 0 then 0 else let q = vmem V in vroom_where (\<lambda>x. \<not> q x \<and> p x) m W)"
| "vroom_where p n (VSel V t) = (let q = vtest t in vroom_where (\<lambda>x. q x \<and> p x) n V)"

definition vroom :: "nat \<Rightarrow> view \<Rightarrow> nat" where
  "vroom n V = (if vfin V then vroom_where (\<lambda>_. True) n V else room n (vset V))"

subsection \<open>The keys of a view\<close>

text \<open>The table of a view's keys is again a view.  For a selection it consists of those keys of the
  tables below that the selection still has.  A comparison becomes a selection unless the table
  has the derived table or no clusterings at all.\<close>

fun vtop :: "view \<Rightarrow> view" where
  "vtop (VSel V t) = vtop V"
| "vtop V = V"

lemma size_vtop: "size (vtop V) \<le> size V"
  by (induct V rule: vtop.induct) auto

lemma vtop_sub: "vset V \<subseteq> vset (vtop V)"
  by (induct V rule: vtop.induct) auto

function vimg :: "tkey \<Rightarrow> view \<Rightarrow> view" where
  "vimg f (VTab w A) = VTab w (iview f A)"
| "vimg f (VOr V W) = VOr (vimg f V) (vimg f W)"
| "vimg f (VSel V t) = (let U = VSel V t in case vclu U f of
     None \<Rightarrow> VTab (origin U) (itab (kimg f (vset U)))
   | Some _ \<Rightarrow> VSel (vimg f (vtop V)) (TKey f U))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(_, V). size V)") (auto simp: less_Suc_eq_le intro: le_trans[OF size_vtop])

definition vview :: "tkey \<Rightarrow> view \<Rightarrow> view" where
  "vview f V = (case (f, V) of
     (KSel c, VTab w A) \<Rightarrow> if ibare A \<or> iderived f A then vimg f V else VSel V (TCmp c)
   | (KSel c, _) \<Rightarrow> VSel V (TCmp c)
   | _ \<Rightarrow> vimg f V)"

subsection \<open>Building a view\<close>

definition hits :: "(event_data tuple \<Rightarrow> utable) \<Rightarrow> utable \<Rightarrow> utable" where
  "hits h K = fold (\<lambda>k acc. acc \<union> h k) (csl K) {}"

text \<open>The table that is built keeps its clusterings under the conditions of @{const iunion} and
  @{const iminus}.  An anti-join finds the few tuples that it removes by the clustering.  Two tables
  are subtracted without counting them here, as @{const iminus} counts.\<close>

fun removed :: "itable \<Rightarrow> test \<Rightarrow> utable option" where
  "removed A (TNotIn None (VTab w B)) = Some (iset B)"
| "removed A (TNotIn k V) = (if ibare A \<or> \<not> vfin V \<or> \<not> vfew 4 V (VTab None A) then None
     else case k of None \<Rightarrow> Some (vset V)
     | Some msk \<Rightarrow> map_option (\<lambda>m. hits (ebucket m) (vset V)) (iclu A (KProj msk)))"
| "removed A t = None"

fun imat :: "view \<Rightarrow> itable" where
  "imat (VTab w A) = A"
| "imat (VOr V W) = iunion (imat V) (imat W)"
| "imat (VSel V t) = (let A = imat V in case removed A t of
     Some D \<Rightarrow> iminus A D
   | None \<Rightarrow> itab (vset (VSel (VTab None A) t)))"

definition vbuild :: "view \<Rightarrow> view" where
  "vbuild V = (if vnone V then vtab {} else VTab (origin V) (imat V))"

subsection \<open>Joins\<close>

definition probe :: "mrg list \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> utable) \<Rightarrow> utable \<Rightarrow> utable" where
  "probe p lk h A = fold (\<lambda>a acc. acc \<union> emerge p a ` h (eproj lk a)) (csl A) {}"

definition probe_l :: "mrg list \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> utable) \<Rightarrow> utable \<Rightarrow> utable" where
  "probe_l p rk h B = fold (\<lambda>b acc. acc \<union> (\<lambda>a. emerge p a b) ` h (eproj rk b)) (csl B) {}"

text \<open>Where both sides contribute columns, a join without a clustering builds an index of the
  smaller side.  An existing clustering is thus always used; if both sides have one, the smaller
  side probes the other.  Where one side only selects tuples of the other, the clustering is used if
  that side has at most a quarter of the tuples: a larger part of the table is cheaper to select by
  reading the table.  An anti-join is a view.\<close>

definition vsemi :: "bool list \<Rightarrow> view \<Rightarrow> view \<Rightarrow> utable" where
  "vsemi msk V W = (case if vfew 4 W V then vclu V (KProj msk) else None of
     Some h \<Rightarrow> hits h (vset W)
   | None \<Rightarrow> let p = vmem W in Set.filter (\<lambda>x. p (eproj msk x)) (vset V))"

fun vjoin_pos :: "ejoin_plan \<Rightarrow> view \<Rightarrow> view \<Rightarrow> view" where
  "vjoin_pos EJEq V W = vtab (if vfew 1 V W then Set.filter (vmem W) (vset V)
     else Set.filter (vmem V) (vset W))"
| "vjoin_pos EJEmp V W = (if vmem W [] then V else vtab {})"
| "vjoin_pos (EJSub msk) V W = vtab (vsemi msk V W)"
| "vjoin_pos (EJSup msk) V W = vtab (vsemi msk W V)"
| "vjoin_pos (EJGen p lk rk) V W = vtab (case (vclu V (KProj lk), vclu W (KProj rk)) of
     (Some g, Some h) \<Rightarrow> if vfew 1 V W then probe p lk h (vset V) else probe_l p rk g (vset W)
   | (Some g, None) \<Rightarrow> probe_l p rk g (vset W)
   | (None, Some h) \<Rightarrow> probe p lk h (vset V)
   | (None, None) \<Rightarrow> ggen_join p lk rk (vset V) (vset W))"

fun vjoin_neg :: "ejoin_plan \<Rightarrow> view \<Rightarrow> view \<Rightarrow> view" where
  "vjoin_neg EJEq V W = VSel V (TNotIn None W)"
| "vjoin_neg EJEmp V W = (if vmem W [] then vtab {} else V)"
| "vjoin_neg (EJSub msk) V W = VSel V (TNotIn (Some msk) W)"
| "vjoin_neg pl V W = V"

definition vjoin :: "ejoin_plan \<Rightarrow> view \<Rightarrow> bool \<Rightarrow> view \<Rightarrow> view" where
  "vjoin pl V pos W = (if vnone V then V
     else if vnone W then (if pos then vtab {} else V)
     else if \<not> pos then vjoin_neg pl V W
     else if vfin V \<and> vfin W then vjoin_pos pl V W
     else vtab (gbin_join pl (vset V) True (vset W)))"

definition vbuckets :: "view \<Rightarrow> bool list \<Rightarrow> (event_data tuple \<Rightarrow> event_data tuple list) option" where
  "vbuckets V msk =
     (if vfin V then map_option (\<lambda>h k. csl (h k)) (vclu V (KProj msk)) else None)"

definition vmulti_join :: "join_plan \<Rightarrow> ejoin_plan list \<Rightarrow> view list \<Rightarrow> view" where
  "vmulti_join = multi_join vset (\<lambda>X. vtab X) vroom vmem vjoin vbuckets"

(*<*)
end
(*>*)
