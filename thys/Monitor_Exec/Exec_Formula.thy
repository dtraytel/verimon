(*<*)
theory Exec_Formula
  imports Multiway_Join Indexed_Windows Match_Window Release_Window Trigger_Window And_Release_Window
begin
(*>*)

section \<open>Executable formulas\<close>

text \<open>
  An executable formula mirrors the kernel's @{typ "('msaux, 'muaux, 'mtaux) mformula"} node by
  node, with the data of the ascending representation; @{term EFail} marks an uncovered node.
  A node @{text ELetRec} runs the kernel's fixpoint loop for a recursive
  definition with this evaluator.
\<close>

datatype ('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula =
    EFail
  | ERel "event_data table"
  | EPredS Formula.name nat
  | EPredM Formula.name nat "Formula.trm list" cols
  | EAndRel "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "Formula.trm \<times> bool \<times> mconstraint \<times> Formula.trm"
  | ENeg "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula"
  | EExists "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" bool
  | EAgg bool "ty Formula.agg_op" Formula.trm nat nat "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula"
  | EOr "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" 'b2
  | EAnd ejoin_plan "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" bool "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" 'b2
  | EPrev \<I> "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" bool 'bp "ts mbuf_t"
  | ENext \<I> "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" bool "ts mbuf_t"
  | EAnds join_plan "ejoin_plan list" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula list" 'bn
  | ESince args "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" uebuf2S 'bs
  | EUntil args "bool list" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" uebuf2 "ts mbuf_t" ts 'bu
  | EAndAssign nat Formula.trm "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula"
  | ETP mtrm nat
  | ETS mtrm
  | ELet Formula.name nat "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula"
  | EFrz Formula.name nat "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" nat nat nat "event_data table list"
      "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" nat nat "ts list" "event_data table list" enat bool bool "nat option" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula"
      "(event_data list set, event_data table) frz_sep" "nat list" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula"
  | ELetPast Formula.name nat "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" nat 'bl
  | ETrigger args "nat option list" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" uebuf2 "ts mbuf_t" "event_data twaux"
  | ERelease args "bool list" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" uebuf2 "ts mbuf_t" ts "event_data eraux"
  | EAndTrigger ejoin_plan "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" 'ba
      args "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" uebuf2 "ts mbuf_t" "event_data twaux"
  | EMatchP nat \<I> mregex "mregex list" "nat option list list" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula list"
      uebufn "ts mbuf_t" "event_data mr\<delta>aux"
  | EMatchF nat \<I> mregex "mregex list" "nat option list list" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula list"
      uebufn "ts mbuf_t" ts "event_data ml\<delta>aux"
  | ELetRec Formula.name nat bool "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula"
      "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" nat "event_data table list"
  | EAndRelease ejoin_plan "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" 'ba
      args "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" uebuf2 "ts mbuf_t" ts
      "event_data rwaux"

text \<open>The buffers are type parameters so that they do not count towards a formula's size, which
  evaluation preserves: @{text "LET PAST"} compares it across a step, and the termination of the
  evaluator goes by it.\<close>

text \<open>The compiler answers @{const EFail} at a node it does not cover; its caller checks with this
  count that there is none.  In a compiled freeze node the fields for the copies of the body
  (\<open>\<rho>\<close>, \<open>\<rho>L\<close>, \<open>\<rho>S\<close>, \<open>\<rho>E\<close>) hold the compiled body \<open>\<psi>\<close> again, so the count
  visits only \<open>\<psi>\<close>; visiting the copies too would take time exponential in the nesting depth of
  freezes.\<close>

fun efail_nodes :: "('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula \<Rightarrow> nat" where
  "efail_nodes EFail = 1"
| "efail_nodes (EAndRel \<phi> conf) = efail_nodes \<phi>"
| "efail_nodes (ENeg \<phi>) = efail_nodes \<phi>"
| "efail_nodes (EExists \<phi> b) = efail_nodes \<phi>"
| "efail_nodes (EAgg g0 \<omega> f k pos \<phi>) = efail_nodes \<phi>"
| "efail_nodes (EOr \<phi> \<psi> buf) = efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (EAnd pl \<phi> pos \<psi> buf) = efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (EPrev I \<phi> f buf nts) = efail_nodes \<phi>"
| "efail_nodes (ENext I \<phi> f nts) = efail_nodes \<phi>"
| "efail_nodes (EAnds ps ns L buf) = sum_list (map efail_nodes L)"
| "efail_nodes (ESince args \<phi> \<psi> buf aux) = efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (EUntil args msk \<phi> \<psi> buf nts t aux) = efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (EAndAssign p t \<phi>) = efail_nodes \<phi>"
| "efail_nodes (ELet p m \<phi> \<psi>) = efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (EFrz p m \<phi> \<psi> jfrz jpsi0 jphi \<alpha>s \<rho> w pR tq rb d po ng lv \<rho>L sx cS \<rho>S \<rho>E) =
    efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (ELetPast p m \<phi> \<psi> i buf) = efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (ETrigger dags pl \<phi> \<psi> dbuf nts daux) = efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (ERelease dags msk \<phi> \<psi> dbuf nts t daux) = efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (EAndTrigger pl \<alpha> dbuf1 dags \<phi> \<psi> ebuf2 nts daux) =
     efail_nodes \<alpha> + efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (EMatchP m I mr mrs pls L dbuf nts daux) = sum_list (map efail_nodes L)"
| "efail_nodes (EMatchF m I mr mrs pls L dbuf nts t daux) = sum_list (map efail_nodes L)"
| "efail_nodes (ELetRec p m lin \<phi> \<psi> i ybuf) = efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes (EAndRelease pl \<alpha> dbuf1 dags \<phi> \<psi> ebuf2 nts t daux) =
     efail_nodes \<alpha> + efail_nodes \<phi> + efail_nodes \<psi>"
| "efail_nodes \<phi> = 0"

text \<open>A map of the structure of a Since at the top of a formula.\<close>

fun map_since :: "(args \<Rightarrow> 'bs \<Rightarrow> 'bs) \<Rightarrow> ('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula \<Rightarrow>
    ('b2, 'bn, 'ba, 'bs, 'bu, 'bp, 'bl) geformula" where
  "map_since f (ESince args \<phi> \<psi> buf aux) = ESince args \<phi> \<psi> buf (f args aux)"
| "map_since f \<phi> = \<phi>"

lemma size_map_since[simp]: "size (map_since f \<phi>) = size \<phi>"
  by (cases \<phi>) simp_all

(*<*)
end
(*>*)
