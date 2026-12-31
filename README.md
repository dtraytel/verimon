VeriMon 2.0
===========

VeriMon is a monitor for metric first-order dynamic logic (MFODL). It checks a log, a sequence
of time-stamped databases of events, against a policy given as a formula, and reports at which
time points and for which values of its free variables the formula is satisfied.

VeriMon 2.0 is formally verified end to end. Its decisions are made by code generated from a
formalization in Isabelle/HOL (`thys/`):

- the formula file is parsed by a verified parser for MonPoly's formula syntax;
- the signature file is read by a verified reader;
- the parsed formula is converted, type checked, and, if needed, rewritten into a monitorable
  formula (with `-no_rw`, it is monitored as given);
- the log is read by a verified parser and monitored by the verified monitor.

The correctness theorems relate the bytes of the three files to the verdicts output. Each verdict is a
tuple of values that satisfies the formula, by the semantics of MFODL, on every well-typed trace that
begins with the log and, if the formula has a future operator, the time point that VeriMon adds at the
end of the log (not with `-nonewlastts`, see [Usage](#usage)). Conversely, each tuple that satisfies the
formula on a trace is output once enough of the trace has been read. The conversion of the parsed
formula, the parsing of the options and the printing of the verdicts belong to what the theorems take as
given (see [Correctness](#correctness)).

VeriMon reads MonPoly's command line and input formats and words its messages as MonPoly does,
so it can be used where [MonPoly](https://bitbucket.org/jshs/monpoly) was. VeriMon 1 was a mode
of MonPoly (`monpoly -verified`), in which MonPoly's unverified front end read the inputs and
prepared the formula for the verified monitor. VeriMon 2.0 is a program of its own.


Installation
------------

VeriMon is written in OCaml (version 4.14 or later) and built with Dune. It depends on the
Zarith library. With the [OPAM package manager](https://opam.ocaml.org):

```
opam install --deps-only .
dune build --release
dune install
```

`dune install` puts the `verimon` command on the PATH of the current OPAM switch (or under
`--prefix=PATH`). For development:

```
dune build              # build _build/default/src/verimon.exe
dune test               # run the tests (tests/*.t)
dune exec -- verimon ARGS
```

VeriMon is faster when compiled with flambda: create the switch with the
`ocaml-option-flambda` package, for example
`opam switch create verimon --packages=ocaml-variants.5.5.1+options,ocaml-option-flambda`,
and build with `dune build --release`, whose profile passes `-O3`.

A web version, the same monitor compiled to JavaScript with js_of_ocaml, is built with
`dune build --profile=release web/verimon_js.zip` (see `web/README.md`); it is deployed at
<https://dtraytel.github.io/verimon/>.


Usage
-----

```
verimon -sig <file> -formula <file> [-negate] [-log <file>]
        [-help] [-version] [-verbose] [-no_rw] [-no_mw]
        [-check] [-sigout] [-unix] [-mem] [-nonewlastts] [-nofilterrel]
        [-ignore_parse_errors] [-stop_at_first_viol]
```

The main options are:

```
-sig <file>            the signature file
-formula <file>        the formula file
-log <file>            the log file (default: standard input)
-negate                monitor the negation of the formula (report violations)
-check                 only check whether the formula is monitorable
-sigout                show the signature of the output (and exit)
-verbose               print the free variables and every time point
-unix                  timestamps are Unix time, printed as dates
-nonewlastts           do not add a last time point at the end of the log (see below)
-nofilterrel           do not skip the events of predicates the formula does not use
-ignore_parse_errors   skip ill-formed entries of the log instead of stopping
-stop_at_first_viol    stop at the first verdict
-no_rw                 monitor the formula as given: no rewriting at all
-mem                   print the peak resident set size (VmHWM, kB) on standard error
-gc_minor_heap <n>     the OCaml GC's minor heap size in words
-gc_space_overhead <n> the OCaml GC's space overhead in percent
```

If the formula has a future operator, VeriMon, like MonPoly, adds at the end of the log a time point
without events with the timestamp 2^64. It completes the future windows that the log leaves open, so that
their verdicts are output (`NEXT NEXT phi` at the last time point of the log remains undecided). It is
monitored as a part of the trace: `NOT NEXT R()` holds at the last time point of a log because the
added one has no `R()`, and the added time point may have verdicts itself, printed with the timestamp
`MaxTS`. With `-nonewlastts`, it is not added, and time points whose windows the log does not complete
have no verdicts.

`verimon -help` lists all options. MonPoly's options that do not apply to VeriMon are accepted
and ignored, except `-load` and `-combine`, which are refused.


Example
-------

The policy "a report that is published must have been approved within the last 7 days" is the
formula (file `rv11.mfotl`)

```
publish(r) IMPLIES ONCE[0,7d] approve(r)
```

over the signature (file `rv11.sig`)

```
publish(int)
approve(int)
```

which declares two predicates with one integer argument each. A log (file `rv11.log`) lists
the events at each time point, after its timestamp:

```
@1307955600 approve(163) publish(160)
@1308477599 approve(187) publish(163) publish(152)
@1308496000 publish(187)
```

With `-negate`, VeriMon reports the violations of the policy:

```
$ verimon -sig rv11.sig -formula rv11.mfotl -log rv11.log -negate
@1307955600 (time point 0): (160)
@1308477599 (time point 1): (152)
```

Report 160 is published without an approval, and report 152 without one in the 7 days before;
report 163 is published 6 days after its approval, and report 187 on the day of its approval.
Since the formula uses days as a time unit, timestamps are seconds (Unix time). Errors and
other messages are written to standard error.

Formulas are written in MonPoly's syntax: predicates over variables and constants, equalities and
comparisons of terms with arithmetic, the Boolean connectives, `EXISTS` and `FORALL`, the past and
future temporal operators with intervals (`PREV`, `NEXT`, `ONCE`, `EVENTUALLY`, `PAST_ALWAYS`,
`ALWAYS`, `SINCE`, `UNTIL`, `TRIGGER`, `RELEASE`; future intervals must be bounded), the regular
expressions of `MATCHF` and `MATCHP`, aggregations (`CNT`, `SUM`, `AVG`, `MIN`, `MAX`, `MED`), and
`LET`, `LETPAST` and `LETREC` definitions (the last is VeriMon's own, see "Recursive definitions"
below). The parameters of a definition must be distinct variables and exactly the free variables of
its body, so other variables of the body are bound with `EXISTS` or written `_`. Integers are
unbounded; `/` and `MOD` on them round towards zero, with `x / 0 = 0` and `x MOD 0 = x`. Floating-point
numbers are IEEE doubles. `i2f` gives the nearest one, on a tie the one with the even mantissa, and
infinity for integers from 2^1024 - 2^970 on (minus infinity for their negations);
`f2i` truncates, and gives 0 for NaN and the infinities. A formula is monitorable if VeriMon can
compute its finite set of satisfying valuations at each time point. Otherwise VeriMon tries
equivalent formulas in turn (`prepare_verimon` in
`MFODL_Logic/Preparation`): the normalized formula (negations pushed inwards, conjunctions nested
to the left), the normalized formula with the temporal operators that have a negated right operand
and 0 in their interval replaced by their duals (if the left operand has no further variables and
the right one is not a negated constraint; from the inside out, so that `ONCE[0,2] (P(x) SINCE[0,3]
NOT Q(x))` becomes the negation of `PAST_ALWAYS[0,2] ((NOT P(x)) TRIGGER[0,3] Q(x))`), and the
latter with the conjuncts that bind variables propagated into temporal operators, disjunctions,
negations and quantifiers, also inside the definition and the body of a LET, LETPAST, LETREC or
FRZ. If none of them is monitorable, they are tried again with the conjuncts reordered: first those
that are monitorable, then those that bind their variables after rewriting, then the others.

A conjunct `alpha` of `alpha AND op(...)`, with `op` one of `ONCE`, `EVENTUALLY`,
`SINCE`, `UNTIL`, `TRIGGER` and `RELEASE`, is frozen at the current time point:
`P(x) AND ONCE[1,2] NOT Q(x)` becomes `FRZ q(x) = P(x) IN q(x) AND ONCE[1,2] (q(x) AND NOT Q(x))`,
where the atom `q(x)` takes the place of `alpha` also outside the operator, so that `alpha`
occurs once and a freeze nested in `alpha` does not double the formula (`rewrite` in
`MFODL_Logic/Rewriting`). It is frozen into both operands of a trigger or release, and into the
right operand of a since or until and the left one if that misses the variables, too. A freeze
replays the operand's window at every time point, which mostly costs more than restricting the
operand to the values of the conjunct saves. So a conjunct is propagated only if it binds a variable
that the operand does not bind after its own rewriting, and frozen only if the operator is not
monitorable without it. The exception is a since with a large left operand (below).

A since or until whose interval does not contain 0 needs no conjunct from outside and no freeze:
its left operand holds at the time point next to the one where the right operand is needed. So
`(P(x) AND S(x)) SINCE[1,30] NOT Q(x)` becomes `LET q(x) = P(x) AND S(x) IN q(x) SINCE[1,30] ((NEXT
q(x)) AND NOT Q(x))`, and `(P(x) AND S(x)) UNTIL[1,30] NOT Q(x)` becomes `LET q(x) = P(x) AND S(x) IN
q(x) UNTIL[1,30] ((PREVIOUS q(x)) AND NOT Q(x))`. No verdict comes later for it (`progress_rewrite`
in `Monitor_Algorithm_Proof/Progress_Rewriting`). In a since whose interval contains 0, the right
operand restricts the left one: `(x > 5) SINCE[0,3] P(x)` becomes `((ONCE[0,3] P(x)) AND x > 5)
SINCE[0,3] P(x)`. With these rules, `P(x) SINCE[1,30] NOT Q(x)` is monitorable by itself, and in `S(x)
AND ONCE[0,3] (P(x) SINCE[1,2] NOT Q(x))`, `S(x)` is not frozen into the `ONCE`.

If the interval contains 0, `phi SINCE psi` holds if `psi` holds now or if the since has an earlier
witness, and only the first case needs the conjunct from outside. The second case restricts `psi`
as above; as `NEXT phi` would delay the verdict if the witness could be the current time point, the
since is split at the distance 0, where the earlier witness has the same timestamp
(`strict_since`). So with `q(x) = P(x) AND S(x)`, `T(x) AND ((P(x) AND S(x)) SINCE[0,30] x > 5)` becomes
`(T(x) AND x > 5) OR (T(x) AND ((q(x) AND PREVIOUS[0,0] (q(x) SINCE[0,0] rho)) OR (q(x) SINCE[1,30]
rho)))` with `rho = (NEXT q(x)) AND x > 5`. An until is not split at 0: `phi UNTIL psi` becomes `psi OR
(phi UNTIL ((PREVIOUS phi) AND psi))`. Below an operator, as in `T(x) AND ONCE[0,2] (...)`, only
`T(x) AND x > 5` then depends on the frozen conjunct, and the rest is floated out of the freeze
(below). The rule applies if `phi` binds its own variables, all of those up to the largest one, and
those that `psi` misses, and if `psi`, which occurs twice in the result, is built from atoms with
`AND`, `OR` and `NOT` (`split_0`). Otherwise the conjunct is frozen into the operands.

In both cases the whole relation of the left operand is joined with the right one at every time
point. That is cheap for the events of one time point, but not for a state that grows, as in `P(x)
AND ((ONCE S(x)) SINCE[1,2] NOT Q(x))`, where the freeze only looks at the values of `P(x)`. So if
the left operand of a since is large and the conjunct binds all variables of the operand, the
conjunct is frozen (`prop_cond`). The left operand is small if one of its atoms binds all its
variables and the operators above that atom do not look much further than the interval of the since
(`small`); `ONCE S(x)` and `P(x) AND S(y)` are large there. The sizes of the relations are not
known: with a small left operand and a rare conjunct directly outside the operator, the freeze
would take about half the time, and with a frequent conjunct or a large window many times as much.

A related rule is in Raszyk's thesis [6, Section 4.3], in the translation of arbitrary MFOTL queries
into ones that can be evaluated with finite relations: for an interval from 0 without an upper bound,
Lemma 4.24 splits a since by when a variable is first bound, also with `PREVIOUS`.

In `alpha AND NOT beta` and `alpha AND (beta OR gamma)`, `alpha` moves into `beta` and `gamma` if they
need it. In each of the cases above in which a formula occurs twice, it is bound once with `LET` to a
fresh predicate, as below.

A conjunct `ALWAYS[a,b] psi` or `PAST_ALWAYS[a,b] psi` whose interval does not contain 0 (a release
or trigger with the left operand `FALSE`) gets the left operand `psi AND FALSE`, so that `alpha AND
ALWAYS[a,b] psi` is monitorable when `alpha` binds the variables of `psi` (`is_FF` in
`MFODL_Logic/Rewriting`), and a trigger `phi TRIGGER I psi` whose interval contains 0 and whose
left operand is neither monitorable nor the negation of a monitorable formula gets the left operand
`psi AND phi` (the conjuncts of `phi` nested to the left), as a release with 0 in its interval has
it, so that `(x > 5) TRIGGER[0,3] P(x)` is monitorable; a conjunct that is not monitorable, such as
a constraint, comes after one that is, as in `x < 8 AND ((x > 5) TRIGGER[0,3] P(x))` (`trig0` and
`conj_ord` in `MFODL_Logic/Rewriting`). The rewrites of the left operand copy `psi` into it; the
copy is shared: `psi` is bound once with `LET` to a fresh predicate `q` (a name `qq...q` longer
than all names in the operands), and `q(x0, ..., xk)` takes its place in both operands, so that `(x
> 5) TRIGGER[0,3] psi` becomes `LET q(x) = psi IN (q(x) AND x > 5) TRIGGER[0,3] q(x)` and a trigger
nested in the right operand of another one no longer doubles the formula (`trig0`, `rel_ff` and
`trig_ff`). `psi`, and each formula above that is bound with `LET`, is copied instead if it is an
atom or if its free variables are not all the variables below the largest one, which the `LET`
needs to be monitorable (for a since or until, only a conjunct that binds the missing variables, if
there is one, `guard`); and if the rewritten formula is not monitorable, the rewriting that copies
everywhere, and freezes unless the operand binds the variables as it is written, is tried as well.
If none of them is monitorable, it tries them again with the conjuncts of each conjunction put in
an order that binds every variable before it is used (`x = y + 1 AND R(y)` becomes `R(y) AND x = y
+ 1`), and reports that the formula is not monitorable if that does not help either.

The monitor then starts on the formula prepared for evaluation (`eprep` in
`Monitor_Exec/Exec_Preparation`): a transitive closure written by squaring is evaluated as the
linear one (`sq_opt`), frozen predicates are hoisted (`frz_opt`; a hoisted atom that is already the
left operand of the conjunction it lands in is not repeated, and a predicate bound by `LET` to a
formula that never lags counts as not lagging), quantifiers and equalities with constants are moved
inward (`push_ex`), subformulas are floated out of freezes (`float_opt`, below), and conjuncts that
are known earlier than the others are joined on their own (`early_opt`, below). Before the
multiway conversion, definitions that are used once are inlined (`inline_opt`, below), and the right
operands of releases are shared (`share_opt`, below). With `-no_rw`,
VeriMon rewrites nothing: not the front end's elimination of syntactic sugar and folding of ground
terms, not the rewrites into a monitorable formula, and not these; the monitor runs on the formula
as given, after the multiway conversion of conjunctions unless `-no_mw` is given (`eminit_verimon_no_rw` and
`prepare_verimon_no_rw` in `Monitor_Exec/Exec_Preparation`). What remains is the translation of the
surface syntax into the core language (`IMPLIES`, `FORALL`, `ONCE`, ... in terms of the core
operators) and the algorithm's own evaluation of `RELEASE`: with 0 in the interval, the multiway
conversion and the monitor's initialization (`minit0`) conjoin the left operand with the right one;
with a nonzero lower bound, the release is the right operand of a conjunction, which `minit0`
evaluates as one node (`MAndRelease`). The executable monitor evaluates this node with two sliding
windows over the pending time points, one over the left tables before the oldest point's interval
and one over the summaries in it (`EAndRelease`, `Monitor_Exec/And_Release_Window`).

A freeze node starts with several copies of the initial state of its body, and a freeze nested in
the body has copies of its own. The initial state holds one value for the copies of a node
(`minit0_Frz_code` in `Monitor_Exec/Exec_Compiler`). The compiler `eof` compiles a freeze node's
body once and puts the result in the fields of all its copies (`eof_MFrz_code` binds it with
`let`), and the check for uncovered nodes (`efail_nodes` in `Monitor_Exec/Exec_Formula`) visits the
compiled body once. The compiler's correctness proof covers this: it is about initial states,
where the copies equal the body's state. The safety
check of a multiway conjunction checks each conjunct once (`safe_formula_Ands_code` in
`Monitor_Exec/Exec_Preparation`), and the free variables of a formula, which every step of the
preparation asks for, are collected in a list and not from sets of sets (`fvi_code` in
`Monitor_Impl/Monitor_Instance`). So the preparation and the initialization take time polynomial
in the nesting depth of freezes: forty nested sinces of `tests/frz_atom.t` are checked in under a
second. The evaluation advances the copies separately, so a freeze in the body of another one
multiplies its time per time point by a constant factor.

For every frozen table, a copy of the body is run again over the time points that the body looks back
to, and one of its results is used. If the body is a SINCE or ONCE at the top, the copy thus keeps no
counts or indices, but only the window's tables in the order in which they came
(`Monitor_Exec/Replay_Window`). The result is computed when the freeze reads it, in one pass from the
newest table to the oldest one, which filters each table of the right operand once by all later tables
of the left one. Where the body can be run with the union of the frozen tables instead (the separable
mode in `Monitor_Algorithm/Monitor`), its copies are not run again but advance with the log. When they
start, the tables that they kept enter the window's usual structure.

`float_opt` (`Monitor_Exec/Freeze_Floating`) avoids this where the body does not need it. A
subformula of the body of `FRZ p(xs) = phi IN psi` that does not depend on `p` has the same value in
every copy, so it is bound with `LET` outside the freeze: `FRZ q(x) = S(x) IN ONCE[1,2] ((NOT q(x))
AND (ONCE[0,5] P(x)))` is evaluated as `LET r(x) = ONCE[0,5] P(x) IN FRZ q(x) = S(x) IN ONCE[1,2]
(r(x) AND NOT q(x))`. This applies to every freeze, whether it comes from the formula or from the
rewriting, below all operators, and moves each subformula past all the freezes on which it does not
depend, together with the `LET` definitions that it mentions. The largest such subformulas are
bound. A subformula is bound if it contains a temporal operator, `FRZ`, `LETPAST` or `LETREC`
(looking up the result of any other costs about as much as computing it) and is monitorable by
itself, after its free variables are renumbered; the smaller ones inside one that is not are tried
instead. If the result is not monitorable, the formula is kept as it is. This can happen in the
definition of a `LETREC`: an aggregation may produce a column of the recursive predicate `p` only if it
refers to `p` at earlier time points alone, and `PREVIOUS p(y)` no longer counts as such a
reference once it is a definition of its own (`tests/float_fallback.t`). The names of the
definitions are longer than all names in the formula. So the time per time point of `(alpha AND
S(x)) SINCE[1,2] NOT Q(x)`, of `S(x) AND ONCE[1,2] (NOT Q(x) OR alpha)` or of `FRZ q(x) = S(x) IN
ONCE[0,2] (q(x) AND alpha)`, nested in `alpha`, grows linearly with the depth. The factor per level
remains if the inner freezes depend on the predicates that the outer ones freeze, and with `-no_rw`.
What does not depend on the predicate of a `LETPAST` or `LETREC` stays in the definition's body, and
equal definitions are not merged.

`share_opt` (`Monitor_Exec/Release_Sharing`) does the same for the copy that the multiway conversion
makes of the right operand of a release with 0 in its interval: `psi RELEASE[0,2] phi` becomes `LET
q(x) = phi IN psi RELEASE[0,2] q(x)`, with a name `qq...q` longer than all names in `psi`,
and only the atom is copied. It applies below every operator, also in freezes, in the definitions of
`LETPAST` and `LETREC` and in regular expressions, unless `phi` is an atom, and keeps the formula as
it is if the result were not monitorable. `float_opt` then moves the definition out of the freezes on
which it does not depend. The safety check of a release checks each operand once
(`safe_formula_Release_code`). So releases nested in each other's right operands, with or without
freezes between them, take time linear in the depth per time point (`tests/release_share.t`), except
with `-no_rw`, where each level doubles it.

`inline_opt` (`Monitor_Exec/Let_Inlining`) replaces the use of a predicate bound by `LET` by its definition if
there is only one: `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT EXISTS y. r(x,y)` becomes `B(x,z)
AND NOT EXISTS y. ONCE[0,4] A(x,y)`. A name saves no work there, but hides the definition from the
rewrites, here from `push_ex`, which moves the quantifier into the window, and from the multiway
conversion; and it fixes the order of the window's columns, which the use may need in another one. The
formulas of the suite's `state` group that name a window once take 0.2 to 1.0 of the time without the
name. A definition stays if it is used below an aggregation, since a window that has a name keeps
the aggregation up to date; in the body of `FRZ`, `LETPAST` or `LETREC`; as an operand of `TRIGGER`,
`RELEASE` or in a regular expression; with an argument that is not a variable; or if the result were not
monitorable. A definition that is not used is dropped.

`early_opt` (`Monitor_Exec/Early_Join`) nests multiway conjunctions. A conjunction joins the tables of
its conjuncts when all of them are known, so in `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT EVENTUALLY[0,5]
C(y)` the tables of the window would wait for five time units, although few of their tuples have a
partner in `A`. With `A(x,y) AND ONCE[0,20] B(x,y)` as a conjunction of its own, only its result
waits. This is done for the conjuncts that do not refer to the future (nor to a predicate defined by
a formula that does), if one of them is a predicate of the log, or built from such predicates by `OR`,
`EXISTS`, `PREVIOUS`, comparisons or aggregations, and has the variables of the others. The nested join
is then not larger than the events of one time point. Without such a conjunct it could be larger than
the tables that it joins, or take longer than starting with the conjunct that is known last, so windows
alone, and conjuncts with a variable that the predicate lacks, stay in one conjunction.

`thys/MFODL_Parser/README.md` and `thys/VeriMon_CLI/README.md` list where VeriMon's reading of
the inputs differs from MonPoly's.


Correctness
-----------

The section "Main results" of the theory `CLI_Correctness` (`thys/VeriMon_CLI_Proof`) states the
correctness in six parts. The first three are about the specification `verdict_spec L phi pi` of the
verdicts for a prefix `pi` of a trace, a set of triples of a time point, its timestamp and a tuple of
values of the free variables of `phi`:

1. it is monotone in the prefix (`verdict_spec_mono`);
2. it is sound: on every well-typed trace that extends the prefix, the tuple satisfies the formula at
   the time point (`verdict_spec_sound`);
3. it is eventually complete: every tuple that satisfies the formula at a time point of a well-typed
   trace is a verdict for some prefix of the trace (`verdict_spec_complete`).

The other three are about the program:

4. when VeriMon starts monitoring, the formula file and the signature file denote the formula `phi`
   and the signature `L` (with `-negate`, the formula's negation), the state represents the empty log,
   and a time point is added at the end of the log exactly as described above (`verimon_start`);
5. each chunk of the log outputs exactly the verdicts that the prefix read has in addition to those of
   the prefix read before, or an error if the bytes no longer begin a log (`verimon_chunk`);
6. the end of the log outputs the remaining ones (`verimon_end`), so that all outputs together are the
   verdicts of the prefix that the log denotes, however it is split into chunks (`verimon_whole_log`).

Moreover, the time points of the verdicts output strictly increase (`verimon_increasing`): each is
output at most once, in order. Conversely, VeriMon starts on every formula that is converted, passes
MonPoly's checks of the input, type checks and is monitorable already before any rewriting
(`verimon_starts`). The formula and the signature are derived by the grammars of MonPoly's formulas and
signatures (`monitored_Some_iff`).

The theorems do not promise a verdict at the earliest possible moment. The entry of a time point is read
once a `;`, the next `@` or `>`, or the end of the log follows (`read_prefix_prompt` states this for an
`@` on the next line), and a verdict is output once the monitor's *progress* passes its time point. The
progress depends on the formula and the timestamps, not on the events, so a verdict that the events
decide earlier waits for it.

The progress of a release (theory `Progress` in `thys/Monitor_Algorithm_Proof`) is that of an
until for every interval: a time point is decided once a later time point lies past its window.
For a release with a nonzero lower bound this is, by an informal argument (no lemma states
it), never below the progress of the encoding by bounded future operators that earlier versions
of the monitor evaluated instead, so these verdicts come earlier, and at the end of
a log also those the encoding never reached; random testing against such a version agrees.

The log is read without the events that VeriMon skips, those of declared predicates that do
not occur in the formula (with `-nofilterrel`, no event is skipped); the verdicts do not depend
on them (`whole_prefix_verdicts`). The prefix that the log denotes includes the time point that
VeriMon adds at the end (above).

The following is trusted, not verified:

- the conversion of the parse tree into the core syntax (`conv_formula`, which numbers the variables,
  expands the abbreviations and evaluates ground terms, and `postprocess`, which precedes it): the
  theorems are about its result, and no theorem relates that to the meaning of the formula as written.
  Only the following is proved about it: its free variables are the columns of the output, the
  parameters of a definition are the free variables of its body (`fv_conv_formula`,
  `conv_definition`), and evaluating the ground terms changes neither the meaning nor the types
  (`sat_fold_ground`, `wty_fold_ground`);
- the parsing of the options (`parse_command`), MonPoly's checks of the input (`input_error`), which
  only decide whether VeriMon starts, and the messages;
- the printing of the verdicts (`rows_of`, which orders the tuples, `verdict_out` and the names and the
  number of the columns): the theorems end at the sets of tuples;
- the OCaml driver (`src/verimon.ml`, `src/verimon_io.ml`): it reads the files and the log, prints the
  texts and verdicts that the generated code gives it, ends the run at the first time point with a
  verdict with `-stop_at_first_viol` (the output is then only the beginning of what the theorems
  describe), stops at the first error or, with `-ignore_parse_errors`, continues after it, finds the
  outputs that precede the first error of a chunk by running the monitor on parts of the chunk again,
  and locates errors by line and column. The theorems say nothing about the outputs of a chunk with an
  error, except that there is one;
- the code printings, which map types and operations of the logic to OCaml's: characters, byte strings,
  the literals of natural numbers, the machine words of the AFP entry Native_Word, floating-point
  numbers, Zarith's integer comparison, and four functions of `CLI_Export` (byte strings of character
  lists, the decimal representation of integers, implemented in `src/verimon_runtime.ml`, and the test
  whether a string is quoted), none of which relies on how Zarith represents integers;
- the reading of floating-point numbers, a parameter of the theorems about which nothing is assumed;
- the code generator of Isabelle, the OCaml compiler and the libraries used.

`thys/VeriMon_CLI/README.md` describes the theorems in detail.


The formalization
-----------------

| Directory | Sessions | Content |
|---|---|---|
| `thys/MFODL_Syntax` | `MFODL_Syntax` | The parse trees of MonPoly's formula syntax, byte strings, and the escaping of strings in messages (the bottom of the logic; the parsers produce these parse trees) |
| `thys/MFOTL_Monitor_Devel` | `MFOTL_Monitor_Devel` | Traces, intervals, tables, event data, the abstract monitor (the logic's base) |
| `thys/MFODL_Logic` | `MFODL_Logic` | MFODL: syntax, semantics, typing, safety and monitorability, rewriting, VeriMon's preparation, the specification of a monitor |
| `thys/MFODL_Frontend` | `MFODL_Frontend` | From parse trees to typed formulas, independent of the parsers |
| `thys/Log_Parser` | `Log_Parser` | The log and signature formats and their verified parsers |
| `thys/MFODL_Parser` | `MFODL_Grammar`, `MFODL_Parser`, `MFODL_Parser_Code` | The lexer and the grammar of MonPoly's formula syntax and the verified lexer and parser generated from them by the AFP entry [TIGER_Lexer_Parser](https://www.isa-afp.org/entries/TIGER_Lexer_Parser.html) |
| `thys/VeriMon_Parsers` | `VeriMon_Parsers` | Both parsers and Containers in one heap, the parent of the monitor's sessions; the OCaml setup of Native_Word's machine words and the log lexer's loops and integer fields with machine-word indices, scanning the tuples of events without building tokens (`Log_Native`) |
| `thys/Monitor_Algorithm` | `Monitor_Algorithm` | The monitoring algorithm, in a locale over its auxiliary structures and joins |
| `thys/Monitor_Algorithm_Proof` | `Monitor_Algorithm_Proof` | Progress, the algorithm's invariant and correctness |
| `thys/Monitor_Data_Structures` | `Monitor_Data_Structures` | Generic data structures: queues, deques, order-statistic trees, clusters, grouping by keys, facts on mappings, sliding-window aggregation |
| `thys/Monitor_Impl` | `Monitor_Impl` | The concrete auxiliary structures and joins and the algorithm's instance with them (definitions and code equations) |
| `thys/Monitor_Impl_Proof` | `Monitor_Impl_Proof` | The invariants of the concrete structures; the instance meets the algorithm's assumptions |
| `thys/Monitor_Exec` | `Monitor_Exec` | The executable monitor, the monitor on the bytes of a log, and the code-generator setup (definitions and code equations) |
| `thys/Monitor_Exec_Proof` | `Monitor_Exec_Proof` | The executable monitor simulates the algorithm and inherits its correctness |
| `thys/VeriMon_CLI` | `VeriMon_CLI` | The command line, the outputs, and the code export |
| `thys/VeriMon_CLI_Proof` | `VeriMon_CLI_Proof` | The end-to-end theorems |

A theory is named after what it is about. A theory of a proof session takes the name of the
theory whose definitions it is about, plus one word for what it proves: `_Valid` (a concrete
structure meets the algorithm's specification of it), `_Simulation` (the executable monitor
simulates the algorithm's instance) or `_Correctness`. The prefixes `Optimized_`, `Exec_` and
`Indexed_` mark the layer of a subject that occurs in several (the concrete structures, the
executable monitor, its indexed tables), and `Efficient_` and `Monomorphic_` name the theories
that only make the generated code faster.

The theories are checked with Isabelle2026 and the
[Archive of Formal Proofs](https://www.isa-afp.org) for Isabelle2026 (`afp-2026`, revision
`e08c175f3199`, the first with the entry TIGER_Lexer_Parser).

```
cd thys
isabelle build -b -e -d . VeriMon_CLI VeriMon_CLI_Proof
cp VeriMon_CLI/verimon_code.ocaml ../src/verimon_code.ml
```

checks all theories and exports the generated code, which is in the repository as
`src/verimon_code.ml`. The sessions without `_Proof` contain the definitions and code
equations only, so `isabelle build -e -d . VeriMon_CLI` exports the code without checking
the correctness proofs. The sessions form one chain: the formula parser, `VeriMon_Parsers`,
the code sessions from `MFOTL_Monitor_Devel` to `Monitor_Exec`, and on top of them both
`VeriMon_CLI` (the code export) and the proof sessions from `Monitor_Algorithm_Proof` to
`VeriMon_CLI_Proof`, which checks the command-line theories of `VeriMon_CLI` again. The small
sessions `MFODL_Syntax`, `Log_Parser`, `MFODL_Frontend` and `Monitor_Data_Structures` also
build on their own and are checked again where the chain imports them.


Recursive definitions
---------------------

`LETREC p(x̄) = φ IN ψ` defines the predicate `p` for use in `ψ` by recursion through the
current time point: at each time point, taken in order, `p` is the least relation with
`p(x̄) ⟷ φ`, where the body `φ` may refer to `p` itself. `LETPAST` is the case in which the body
refers to `p` at earlier time points only. An example is the transitive closure of the edges `e`
reported at a time point (`tests/letrec.t` has this and other formulas):

    LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)

In the formalization, a recursive definition is `LetRec p φ ψ` (theory `Formula`). The monitor
computes the least fixpoint as it is defined: at each time point it starts from the empty
relation and adds the tuples that satisfy the body, `X := X ∪ φ(X)`, until nothing is added.
If the body is linear in `p` (below), each round evaluates it only on the tuples the previous
round added, `Δ := φ(Δ) − X; X := X ∪ Δ`, and once more on the fixpoint for the body's state.
Nothing bounds the iteration at run time. That it ends is a matter of the proof only: a static
analysis of the body (`letrec_bounded`, part of the safety condition) shows that the relation is
finite at every time point, and since each round adds a tuple of that finite relation, the
iteration stops.

The construct and its analysis follow J. Schneider's development for MonPoly (branch
`letrec2`), whose theory of lexicographic least fixpoints is `Lexicographic_Fixpoint`; the
monitoring algorithm, the proofs below and the syntax are new.

| Where | What |
|---|---|
| `MFODL_Logic/Formula` | `letrec_sat`: the least fixpoint at a time point, given the predicate at the earlier ones; defined for every body |
| `MFODL_Logic/Recursive_Predicates` | The modes in which a formula refers to a predicate (`safe_letrec`: unused, past, positive, negative, non-future, any) and their meaning (`safe_letrec_rel`); for a body that is positive at the current time point, `letrec_sat` is the lexicographic least fixpoint (`letrec_sat_llfp`), satisfies its definition (`letrec_sat_unfold`) and is the least such predicate (`letrec_sat_least`); `sat_LetRec_LetPast` |
| `MFODL_Logic/Safety` | The time points at which a formula refers to a predicate, read off its mode (`safe_letrec p φ ≤ RPast`: only earlier ones; `≤ RNonFutu`: no later one). The boundedness analysis (`bst`, `letrec_bounded`, below). A `LetRec` is safe if the body refers to `p` positively at the current time point and not in the future, has the parameters of `p` as its free variables, passes the analysis, and body and rest are safe |
| `MFODL_Logic/Safe_Finite` | Soundness of the analysis (`bst_sound`): on a trace with finite databases and finite relations for the other predicates, the fixpoint is finite at every time point (`letrec_bounded_finite`), so safe formulas keep finite sets of satisfying valuations (`safe_formula_finite`) |
| `MFODL_Logic/Letrec_Linear` | The linearity check (`letrec_linear`, below) and its soundness: the body of a linear definition distributes over unions of the predicate's table at the current time point (`letrec_linear_union`) |
| `MFODL_Logic/Multiway`, `Typing` | The multiway conversion, the typing rule, type inference (sound and complete) and type soundness |
| `Monitor_Algorithm/Monitor` | `MLetRec`: the tables of `p` at a time point are computed from the empty table by evaluating the body on the tuples found so far, until nothing is added (`letrec_iter`, `letrec_meval0`); each round starts from the state the body had before, and an iteration that does not stop has no result (`letrec_iter` is a partial function in the option monad). For a linear body, each round evaluates it on the tuples added by the previous one only (`letrec_iter_lin`, `letrec_fix`) |
| `Monitor_Algorithm_Proof/Progress` | The tables of `p` are known up to the first time point at which the body's is not, given `p` up to that time point (`letrec_progress`); bounds, monotonicity, eventual progress and independence of the trace's unread part |
| `Monitor_Algorithm_Proof/Monitor_Correctness` | The invariant of `MLetRec` (rule `LetRec` of `wf_mformula`): the body's state is valid for every relation below the fixpoint (`letrec_below`). The loop (`letrec_meval0_correct`) terminates because the tuples found so far lie in the finite fixpoint; for a linear body, the tables found from the added tuples only cover what the whole table gives; the case of `meval_correct`. The loop is proved once for any step that answers the body's function on the subsets of the fixpoint (`letrec_fix_eq`), and a step of `MLetRec` also for another evaluator of the body that gives the same tables on the loop's calls (`letrec_meval1_correct_rel`) |
| `Monitor_Exec/Exec_Formula`, `Exec_Compiler` | The executable monitor runs a `LetRec` by the algorithm's loop (`letrec_meval1`) with its own evaluator on the body and the rest (node `ELetRec`). The compiler covers every monitorable formula (`nofail_minit0`, `eminit_verimon_nofail` in `Monitor_Exec_Proof/Exec_Compiler_Total`) |
| `Monitor_Exec/Indexed_Eval` | The executable evaluator over indexed tables (`ieval`) runs a `LetRec`'s body itself: the first call on the indexed database, the rounds through the algorithm's `letrec_meval0` on a wrapper (`iwrap`) whose size is that of the body without indices (`isize`). In the body, a join operand that does not read the predicate gets its join's index once, when its table enters the join's buffer (`itune`, `emen`). The rounds of a `LetPast` and the replays of a freeze run in the same way, through `letpast_meval0` and `frz_step` |
| `Monitor_Exec_Proof/Indexed_Eval_Simulation` | Forgetting the indices and views gives the run of `eeval` (`Monitor_Exec_Proof/Set_Eval`), the same evaluator over sets, which is part of the proofs only (`ieval_eeval`, without premises); for `LetRec`, two runs of the loop whose steps agree up to a map of the body's state agree up to that map, also where an iteration does not stop (`letrec_iter_map`, `letrec_meval0_map`) |
| `Monitor_Exec_Proof/Exec_Eval_Simulation` | The case of `ELetRec` (rule `EsLetRec` of the simulation): the executable body gives the algorithm's tables on each of the loop's calls (`kgood_MLetRec` in `Good_Kernel_Calls`), so the step simulates the algorithm's |
| `Monitor_Exec/Closure_Linearization` | `sq_opt`, applied first in `eprep` (not with `-no_rw`): a body `c OR (EXISTS z. p(x, z) AND p(z, y))` (either order of the disjuncts and of the atoms, binary or multiway conjunction), where `c` refers to `p` at earlier time points only, becomes `LET __base(x, y) = c IN __base(x, y) OR (EXISTS z. p(x, z) AND __base(z, y))`, which is linear; applied only if the result is monitorable |
| `Monitor_Exec_Proof/Closure_Linearization_Correctness` | The least relation closed under `c` and composition with itself is the least one closed under `c` and composition with `c` (`lfp_square_linear`); hence the two definitions agree at every time point (`letrec_sat_sq_lin`), and `sq_opt` keeps the free variables, satisfaction, progress, typing and monitorability (`sat_sq_opt`, `progress_sq_opt`, `wty_sq_opt`, `mmonitorable_sq_opt`); its result is linear (`letrec_linear_sq_lin`) |

The analysis classifies, for each parameter `x` of `p`, where the values of `x` in the body's
satisfying valuations come from (`bst G φ x`): from a finite set that does not depend on the
current relation of `p` (`GGen`), from that set or the components of the tuples of `p` found so
far (`GCopy`), or from nowhere known (`GNone`). It keeps an environment `G` of the predicates that
depend on the current relation of `p`: `p` itself, whose parameters copy values, and the
predicates that `LET`, `LETPAST`, `FRZ` and nested `LETREC` define from it, with the
classification of their parameters computed from their definitions (a nested `LETREC`'s body is
analysed with its own parameters copying values; if one of them is then `GNone`, so are all that are not `GGen`). A
definition that refers to no predicate of the environment (for `FRZ`: only at earlier time points)
removes the defined predicate from it. An entry also records whether the predicate may depend on
the current relation of `p` at earlier time points (a frozen predicate does, and so does one whose
definition refers to such a predicate or to a predicate of the environment at a later time
point). A subformula other than a conjunction or negation that refers to the predicates of the
environment only at earlier time points, and not at all to those flagged so, is a source of values
(it is safe, so its satisfying valuations are finite); a predicate of the environment passes on
the classification of its parameters; disjunction takes the worse of its sides and conjunction the
better; an equation `x = t` in a conjunction passes on the classification of `t`'s variables;
existential quantifiers, `SINCE`, `TRIGGER` and `RELEASE` with an interval containing 0 are
followed; arithmetic on copied values, negation, and aggregations, `UNTIL` and regular expressions
that refer to the environment at the current time point give `GNone`. The body passes if no
parameter of `p` is `GNone`. Then every tuple of the fixpoint is built from a finite set of
values, so the fixpoint is finite (`letrec_bounded_finite`). Without the analysis, the least
fixpoint need not be finite (`p(x) = a(x) OR (EXISTS y. p(y) AND x = y + 1)` fails it: `x` is
computed from `p`'s values, also when the computation is hidden in a `LET`). The analysis is not
complete: a body whose fixpoint is finite for a reason the analysis does not see, for example a
bound on the computed values, is rejected (`tests/letrec.t`). Recursion at the current time point
through `FRZ` is rejected already by the check of how the body refers to `p`: `FRZ` makes the
current relation the frozen predicate's value at every time point. A frozen definition that refers
to `p` at earlier time points is accepted.

A nested `LETREC` may refer to the predicates defined around it, also recursively: the predicate
it defines refers to them at a time point as its body does at that and the earlier time points
(the clause of `safe_letrec` for `LetRec` is the one for `LetPast`), so recursion through it is
positive and does not reach the future if the body's reference is. The time points alone are a
bound on the mode (`safe_letrec p φ ≤ RPast` for `LETPAST`, `≤ RNonFutu` for no future reference),
so that the semantics depends on the predicate only at the time points it allows
(`V_subst_letpast_gen` in `Safety`) is an instance of `safe_letrec_rel`. The progress follows the
same clauses (`safe_letrec_progress_upd'` in `Progress`): updating the outer predicate's progress
lowers the nested predicate's progress (`letrec_progress`) at most to it.

The finiteness needs finite databases, so the correctness of the monitoring algorithm is now
stated for traces with finite databases: the invariants `wf_envs` and `wf_mstate` carry it, and
the monitor's interface (`mstep`) receives finite databases anyway.

For a body that is linear in `p`, each round evaluates the body only on the tuples the previous
round added (semi-naive evaluation). Linearity (`letrec_linear` in `Letrec_Linear`) is checked
syntactically: a part of the body is constant if it refers to `p` only at earlier time points,
and linear if it reaches `p` at the current time point through atoms `p(…)`, disjunctions,
conjunctions whose other parts are constant, `EXISTS`, `SINCE` and `LET` (definitions are
followed); any other operator that refers to `p` at the current time point makes the body
non-linear. `tc` above is linear; `tc(x, z) AND tc(z, y)` in place of `tc(x, z) AND e(z, y)` is
not. A non-linear body is evaluated naively, every round on all tuples found so far, with one
exception: the closure by squaring, `c(x, y) OR (EXISTS z. p(x, z) AND p(z, y))` (either order of
the disjuncts and of the atoms) where `c` refers to `p` at earlier time points only, is evaluated
as the linear closure `LET __base(x, y) = c(x, y) IN __base(x, y) OR (EXISTS z. p(x, z) AND
__base(z, y))` (`sq_opt` in `Monitor_Exec/Closure_Linearization`, applied in `eprep`; its
correctness, `sat_sq_opt` and `progress_sq_opt`, rests on `lfp_square_linear`). The rewrite
looks for such a LETREC everywhere except under `FRZ`, `LETPAST`, `TRIGGER`, `RELEASE` and in
regular expressions, and only for a body that is a single disjunction of `c` and the squaring;
with `-no_rw`, not at all.
Bodies such as
`p(x, z) AND p(y, z)` or three factors `p(x, z) AND p(z, w) AND p(w, y)` stay naive. The soundness of the
check (`letrec_linear_union`) is that a linear body evaluated on a union of tables of `p` gives
at most the union of its results on each.

The loop is the algorithm's (`letrec_meval0`), and the executable monitor runs it with its own
evaluator on the body and on the formula after `IN` (node `ELetRec` in `Monitor_Exec/Exec_Formula`),
over indexed tables (`ieval` in `Monitor_Exec/Indexed_Eval`): a window in the body keeps its index
across the rounds and the time points, and a join operand of the body that does not refer to `p`
gets the index its join probes once per time point, so that each round probes it with the new
tuples only (`-index none` switches this off). The transitive
closure of a chain of edges at one time point takes 0.02 s for 100 edges (about 5 000
pairs), 0.08 s for 200 and 0.36 s for 400; before the semi-naive iteration, 200 edges took 7
seconds. The closure by squaring now takes the time of the linear one (0.02 s for 100 edges,
0.37 s for 400); evaluated naively, as with `-no_rw`, it takes 0.37 s for 100 edges, 3.3 s for
200 and more than 20 s for 400. Where the base relation is large and the paths are long, each round of the linear
form probes the base relation's index: on a chain of 100 edges beside 100 000 disjoint edges it
takes 0.97 s, against 1.8 s by squaring (2.7 s without the index). Reachability from one node,
`LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)`, takes 0.035 s on a chain of 4000
edges (0.66 s before), and the same over `ONCE e` on a chain that grows by an edge per
time point, for 400 time points, 0.29 s (0.91 s).


Performance
-----------

`evaluation/perf` is a suite of 415 formulas in 39 groups on synthetic logs, each chosen to
exercise one operator or one shape of formula. It times VeriMon, and, for comparison, an
installed MonPoly (`--monpoly`) or another build of VeriMon (`--bins`), and compares their
verdicts; see `evaluation/perf/README.md`. On its latest recorded run against VeriMon 2.0, VeriMon
takes 0.58 of the CPU time (geometric mean over the 379 formulas both finish, 0.69
without the `state` and `aggstate` groups; none is more than 1.11x slower; 0.10 on `andrelease`,
0.15 on `state`, 0.18 on `restrict`, 0.28 on `ceq`, 0.35 on `aggstate`, 0.40 on `cyclic`) and a
median of 18 MB more memory, and finishes the 36 formulas VeriMon 2.0 does not (LETREC, twelve
timeouts, two then unmonitorable), with the same verdicts except at the last time point of three
releases, which only the current version outputs. Against MonPoly's own algorithm, VeriMon
takes 0.47 of the CPU time (geometric mean over the 351 formulas both finish, 0.55 without the
`state` and `aggstate` groups; faster on 342, more than 1.1x slower on one, 1.18x), with the
same verdicts everywhere. MonPoly does not monitor 56 of the other formulas and times out on eight.
VeriMon 1 (`monpoly -verified`) finishes 225 formulas, on which VeriMon takes 0.16 of its time.

Since the first VeriMon 2.0, VeriMon evaluates the time points of a chunk of the log in one step of the
monitor (`mstepn` in `Monitor_Algorithm/Monitor`, one step per time point with `-verbose`);
moves a comparison conjoined to ONCE, SINCE or UNTIL into their right operand when it binds the
comparison's variables (`and_cstr` in `Monitor_Exec/Exec_Preparation`); drops the outdated
entries of a negated UNTIL's left operand (`prune_a1_dq` in
`Monitor_Impl/Optimized_Until_Deque`); matches the events of a predicate with a program
compiled once for its arguments (`umatch_table_rbt_staged` in `Monitor_Exec/Monomorphic_Exec`);
and computes the set of new tuples once per round of a LETREC. Measured against the version
before these changes (CPU time, best of three, the two interleaved), the suite's geometric mean
is 0.99: the `cstr` group, which conjoins comparisons to windows, takes 0.74 of the time (0.45
for `(ONCE[0,50] A(x,y)) AND x < y`), and every other group between 0.97 and 1.02. All of the
suite's logs but `grow` have 244 bytes or more per time point, so that a 512-byte chunk holds
two or three of them on `long` and `rate10` and mostly one on the others; on a log of one event
per time point, about 34 per chunk, the single step takes 0.88 to 1.05 of the time.

Since then, a LETREC's body is evaluated by the executable monitor instead of the algorithm
(above). On the suite's `letrec` group, against the version before (CPU time, best of two runs
of three), the formulas take 0.57 to 0.73 of the time, with the same verdicts; the control
`lr-tc-grow`, whose closures have a few tuples each, takes 0.90, and the geometric mean is 0.67.

A LETREC's body is now evaluated over indexed tables (above). On the `letrec` group, with four
entries of single-source reachability added (`lr-reach1-*`), against the version before (CPU
time, best of three, interleaved), the geometric mean is 0.64: the single-source entries take
0.05 (plain edges) and 0.32 (a window, also LET-bound), `lr-tc2-iso` 0.35, the reachability over
`ONCE e` on `grow` 0.88 to 0.90, and the others 0.89 to 1.09 (the naive `lr-cosucc-c100` 1.03;
`lr-tc2-rand`, 0.04 s, 1.09, and 1.01 when measured again with nine runs).
With `-index none` the geometric mean is 1.02.

The preparation also moves an equality conjoined to a predicate, a window or a multiway
conjunction into the predicates whose variable it constrains, where a constant instantiates the
argument (`cstr_into` and `ands_push` in `Monitor_Exec/Exec_Preparation`; not with `-no_rw`). On the 310 formulas of
the suite before the `ceq` group was added, the geometric mean is 1.00 against the version before;
`(ONCE[0,50] A(x,y)) AND x = 5` takes 0.15 of the time (1.39 s before, 0.21 s after) and
`(ONCE[0,50] A(x,y)) AND x = y` 0.12, with the same verdicts.

A conjunction is joined in an order planned from its operands' columns, not in that of the formula
(`Monitor_Exec/Multiway_Join`, proved equal to the algorithm's join in
`Monitor_Exec_Proof/Multiway_Join_Correctness`). Operands connected by shared columns are joined
first, each connected component on its own; the results are combined by cross products last. The
smallest table of a component at the time point starts, and every next operand shares columns with
the ones joined before. Operands that add the same columns are joined in one step, which extends
each tuple by the shortest of their lists of matching tuples and tests the others. Cycles such as
`A(x,y) AND B(y,z) AND C(z,x)` are thus joined without the intermediate results of pairwise joins,
which can be much larger than the result. This holds for tables of similar sizes: an operand with
more than 16 times the tuples joined so far is only tested, and where all operands of a step are
that large or the first has at most 64 tuples, the first of them is joined pairwise. With one time
point of 4000 tuples per predicate that all share a hub the triangle takes 0.03 s against 9.8 s in
the order of the formula, with 30 000 tuples of Zipf-distributed values 0.5 against 7.2 s, and with
10 000 uniform tuples over 1000 values 0.11 against 0.16 s; `A(x,y) AND B(z,w) AND D(y,z,x)` with 800 tuples each takes 0.01 s
against 1.0 s. A tiny table next to large ones is joined pairwise, through the index of a window
where there is one: `(ONCE B(y,z)) AND (ONCE C(z,x)) AND A(x,y)` takes 0.8 s for 1000 time points,
and more than 60 s in the order of the formula. A step takes the index of an operand where there is
one, so a window that changes slowly (below) keeps an index for every set of columns by which a
step can probe it, which costs time where another operand is always the smallest: `E(x)
AND (ONCE D(x,y,z)) AND (ONCE A(x,y)) AND (ONCE B(y,z)) AND (ONCE C(z,x))` with one E tuple per time
point takes 0.8 s for 5000 time points, against 0.5 s in the order of the formula. On the suite,
the geometric mean is 0.96 against the version before, with the same verdicts: 0.48 on the
`cyclic` group and 0.98 on the others.

A window that changes slowly keeps indices (`Monitor_Exec/Indexed_Tables`, `Indexed_Windows`,
`Indexed_Views`, `Indexed_Eval`). An index maps the values of some columns to the window's tuples
with these values. It is a case of a clustering, which maps a key to the tuples that have it, where
the key is any partial function of the tuple. An operator that computes its table from the tuples
one by one gives such a key: a comparison, an assignment, an EXISTS, or a use of a LET's predicate
with its parameters permuted, repeated or replaced by constants. The keys that occur are the
operator's result, which the clustering keeps as a derived table with clusterings of its own.

An aggregation over the window is kept in the same way (`Monitor_Exec/Agg_Summary`): its derived
table is its result, and in place of an index there is a summary of each group, from which the
group's value is read. The summary is the number of tuples, for SUM and AVG also the sum, and for
MIN, MAX and MED the sorted list of the values. A tuple that enters or leaves changes the summary of
its group and at most one tuple of the result. A sum of floats depends on the order of the additions,
so it is not updated: the summary of a group of floats has its values, in ascending order, and how
often each occurs, and the group's value is computed anew from them when the group changes.

What a window keeps is decided by the operators above it, when the monitor starts and every 64 time
points (`reqs`, `itune`). A join asks its operands for the columns it probes them by, and the
operators just named and aggregations ask for their clustering and its derived table. OR, PREVIOUS,
NEXT, the left operand of AND NOT, LET and LETPAST pass on what they are asked. A request also says
whether the consumer reads the whole table, as a SINCE or the output does, or only looks tuples up.
A use of a LET's predicate asks for at most 16 clusterings, since nested LETs could otherwise ask
for exponentially many. The window keeps its clusterings from the start and updates them by the
tuples that enter and leave. It forgets them when as many tuples leave as it had in fewer than 64
time points, and builds them again after 64 time points. So a window that only grows, as one of an
unbounded interval, keeps them, and a changing rate, as bursts with empty time points between them,
does not make it build them again and again. An aggregation pays earlier, since without it the whole
window is read at every time point: the window keeps it if its tuples leave in 8 time points or
more. The table that a LETPAST carries to the next time point keeps its clusterings, too, where at
most a sixteenth of it changes; if it has lost them, it gets them again every 64 time points. A join
that has looked no tuples up since the requests were last computed, because one of its operands
stays empty, stops asking until it has looked some up again. A window forgets the clusterings that
are not asked for only when as many tuples have left as it had, so it does not build them again more
often than its content changes. A join uses an index of an operand where there is one; where one
operand only selects tuples of the other, it does so if the first has at most a quarter of the
other's tuples. It returns the same table in every case (`vset_vjoin`).

An OR or AND NOT that is only looked into is not built. It is passed on as a view (`Indexed_Views`):
a term over the operands' tables. A look-up in a view of an OR unites the tuples found on both
sides, and one in a view of an AND NOT drops those that the right operand has. A selection of a view
is again a view, and so is an EXISTS, an assignment or a permutation where the operands have the
derived tables. An OR or AND NOT is built where a consumer reads it as a whole; then it updates the
table of an operand instead of building a new one, where this changes at most a sixteenth of it, and
thus keeps its clusterings. Views share their parts, but look-ups visit them as trees, whose size
can double with every LET. So a view of more than 256 tables is built. So is one that a join would
have to compute itself, as its tables have no indices, for instance because they change fast, and
one whose tables the join would visit more often than it saves copying (`costly`). It is then built
once for all joins that use it. In the first 64 time points, everything is built.

An aggregation over an OR or AND NOT is a view, too, if its result is only looked into by the
columns of its groups. A look-up computes the groups that it finds from their tuples, and a join
asks once per key. If an AND NOT removes at most a sixteenth of a table that has the aggregation,
the aggregation is instead updated by the tuples removed. Where the result is read as a whole, or
looked into by the aggregated value, the OR or AND NOT is built. So it is where a join would look up
more than a quarter of the groups, or test the result for tuples (`costly`): then the aggregation is
computed once for all uses of the result.

`(ONCE[0,1000] A(x,y)) AND B(y,z)`, where 10 of the window's 10 000 tuples change per time point,
takes 0.10 s instead of 0.7 s without indices, and a window of which a fifth changes takes the same
time as without them. With a window of 3000 tuples of which 10 change, `LET r(x,y) = ONCE[0,300]
A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` takes 0.17 s instead of 3.5 s, and a state kept by a
LETPAST and joined with a few events 0.09 s instead of 2.0 s. On the suite, the geometric mean
against the version before, which indexed only the windows of unbounded intervals, is 0.25 on the
formulas of the `state` group and 1.01 on the others, with the same verdicts; no formula takes more
than 1.13 times the time (all with the views below).

With `r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y))`, joined by either column with one
event per time point, 1500 time points take 0.16 s instead of 2.2 s with indices but without views
and 1.7 s without either. The AND NOT of two such windows takes 0.16 s instead of 4.3 s and 3.8 s,
and four nested LETs, each the OR of four large selections of the one before, 0.64 s instead of 10 s
and 6.5 s. The gain is smaller where the join's partner is large, too: `r(x,y) AND r(y,z)` takes
0.38 s instead of 0.49 s and 0.45 s on 300 time points, and there the last of the nested LETs,
joined with itself, takes 0.95 s with and without views and 0.78 s without indices. On
the suite, against the version that builds every OR and AND NOT, the geometric mean is 0.80 on the
formulas of the `state` group (0.04 to 0.07 on the three with an OR or AND NOT of two windows) and
1.02 on the others, with the same verdicts; the largest ratio is 1.12.

With `LET r(x,y) = ONCE[0,1000] A(x,y) IN (c <- CNT y; x r(x,y)) AND B(x,z)`, where 10 of the
window's 10 000 tuples change per time point and two events look up the counts, 1500 time points
take 0.24 s, instead of 17 s if the aggregation is computed from the window at every time point. The
same count over an AND NOT that removes few of the window's tuples takes 0.5 s instead of 10 s, and
over an OR of windows of 1500 and 300 tuples 0.12 s instead of 2.4 s. The summaries of MIN, MAX and
MED cost memory in proportion to the table: for the maximum over a window of 100 000 tuples 262 MB
instead of 168 MB, but 3.4 s instead of more than 100 s. Where nearly all groups are looked up, or
the tables change fast, the time is that of computing the aggregation at every time point. The
largest loss measured is a count of four groups over an AND NOT of two windows of 5000 tuples
that removes few of them, which executes 1.25 times the instructions.

A window whose left operand is closed, such as a ONCE or an EVENTUALLY, counts how often each of its
tuples occurs in it, and changes a count whenever a tuple enters or leaves. The counts are in a hash
trie (`Monitor_Exec/Tuple_Trie`): each level looks at two bits of the tuple's hash code, a machine
word, where a search tree compares tuples, and one descent finds a tuple and inserts, changes or
deletes it. The trie is a plain immutable datatype. Its correctness (`tupdate`) holds for any hash
function and any trie, so it needs no invariant. The sizes of a multi-way join's operands are counted
with machine words, too (`rbt_free_code`).

The indices of tables are such tries, too. As an index is specified by an equation (it is the
clustering of its table), and tries of different shapes can map the same tuples to the same values, the
indices have an abstract type of maps from tuples, whose code representation are the tries
(`Monitor_Exec/Tuple_Map`). There, the tries are well-formed (`twf`), so that their keys can be
listed and counted. A SINCE whose left operand has variables keeps two such maps for its window: from
the tuples to their latest timestamps, and an index by the left operand's columns, from which the
join removes whole buckets.

A table whose tuples are all known at once, such as a predicate's events at a time point or the
projection of another table, is built by sorting the tuples and turning the sorted list into a
balanced tree (`Monitor_Exec/Bulk_Tables`), instead of by inserting them one by one. The sort takes
linear time if the tuples come in ascending order, as they do for a predicate whose arguments are
different variables in the order of the columns.

A join whose operands have no index for it, such as two windows that change fast, builds an index of
one operand at every time point. The index is a balanced tree, too, which is built from the tuples
sorted by their key (`uindex`). They come in ascending order if the key consists of the operand's first
columns. The join thus indexes such an operand, unless it has more than twice as many tuples as the
other one, and otherwise the smaller one (`index_left` in `Monitor_Exec/Exec_Tables`). The index is
not a hash trie: that takes less time to build but more to probe, which counts more where a large
window is joined with few events.

Most of a log consists of the tuples of events. The log lexer scans them, and the predicates' names
between them, in one loop (`fscan_u` in `VeriMon_Parsers/Log_Native`) without building tokens. The
loop stops at anything else, such as a quoted field, a comment or the end of the chunk, which the
general loop then lexes; it is proved to have the same results as the general loop
(`fscan_eloop`).

An aggregation directly over a ONCE or EVENTUALLY is computed together with the window
(`Monitor_Exec/Since_Agg`, `Until_Agg`). This is faster where the window changes fast, but a join
then reads the result as a whole. A large window that changes slowly is better named by a LET:
without it, the first formula above takes 3.5 s.

A slowly changing window whose join partner never has events pays for its indices only until as many
tuples have left as it had: for `ONCE[0,300] D(x,y,z)`, a window of 3000 tuples, joined only with
predicates without events, that is 0.30 s with one index and 0.33 s with six, against 0.30 s and
0.32 s without indices. Where the partner has events at long intervals, the window keeps the indices
although reading it whole at these time points would cost less: `(ONCE[0,1000] A(x,y)) AND B(y,z)`
with an event of `B` at every hundredth time point takes 0.51 s instead of 0.32 s. An OR or AND NOT
of two large tables that is read as a whole is built anew at every time point and drops the
operands' indices. If a join looks into it, too, the indices are kept in vain: a count over `r`
together with a join of `r` with one event takes 27 s instead of 26 s. Tables that wait in a buffer
keep their indices, which costs memory: with six uses of the window above, each joined with an
EVENTUALLY[0,1000], 181 MB instead of 49 MB. A view in a buffer keeps the tables that it is computed
from, as they were at its time point. Where its own table would be small, this costs memory in
proportion to the length of the buffer: for `r(x,y) AND EVENTUALLY[0,20000] C(x)`, where `r` is an
AND NOT of two fast windows with hardly a tuple left, 344 MB instead of 37 MB after 10 000 time
points. With a large result, it saves memory: 134 MB instead of 304 MB for the AND NOT of two
windows of 3000 tuples, of which few tuples are removed, and 1000 waiting time points. Joins of two
large windows still read whole tables at every time point, and so does an aggregation over an OR of
two large windows whose result is read as a whole. `-index none` switches the indices and the views
off; the option's values `unbounded` and `all` are accepted and mean the default.

The functions that build tables, lists of time points and queues are tail-recursive
(`Monitor_Exec/Tail_Recursive_Code`), so tables of several 100 000 tuples need no larger stack.


Repository layout
-----------------

```
README.md                 this file
LICENSE, LGPLv2.1         the license (LGPL 2.1 with a linking exception)
AUTHORS                   the authors
dune-project, dune        the Dune project (package verimon)
src/verimon.ml            the driver: files, log, output
src/verimon_io.ml         reading the log in chunks, positions of errors, run-time settings
src/verimon_code.ml       the code generated from thys/VeriMon_CLI
src/verimon_runtime.ml    the functions the generated code leaves to OCaml
tests/                    the tests (cram tests, run with dune test)
web/                      the web version (js_of_ocaml) with its examples
thys/                     the Isabelle/HOL formalization
evaluation/perf/          the performance suite
```


References
----------

[1] J. Schneider, D. Basin, S. Krstić, D. Traytel:
    "A Formally Verified Monitor for Metric First-Order Temporal Logic".
    In: Runtime Verification (RV 2019).

[2] D. Basin, T. Dardinier, L. Heimes, S. Krstić, M. Raszyk, J. Schneider, D. Traytel:
    "A Formally Verified, Optimized Monitor for Metric First-Order Dynamic Logic".
    In: Automated Reasoning (IJCAR 2020).

[3] S. Zingg, S. Krstić, M. Raszyk, J. Schneider, D. Traytel:
    "Verified First-Order Monitoring with Recursive Rules".
    In: Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2022).

[4] D. Basin, T. Dardinier, N. Hauser, L. Heimes, J. J. Huerta y Munive, N. Kaletsch,
    S. Krstić, E. Marsicano, M. Raszyk, J. Schneider, D. L. Tirore, D. Traytel, S. Zingg:
    "VeriMon: A Formally Verified Monitoring Tool".
    In: Theoretical Aspects of Computing (ICTAC 2022).

[5] D. Basin, F. Klaedtke, E. Zalinescu:
    "The MonPoly Monitoring Tool".
    In: International Workshop on Competitions, Usability, Benchmarks, Evaluation, and
    Standardisation for Runtime Verification Tools (RV-CuBES 2017).

[6] M. Raszyk:
    "Efficient, Expressive, and Verified Temporal Query Evaluation".
    PhD thesis, ETH Zurich, 2022. https://doi.org/10.3929/ethz-b-000553221
