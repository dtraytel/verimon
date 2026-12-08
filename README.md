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
  formula;
- the log is read by a verified parser and monitored by the verified monitor.

The correctness theorem covers this whole pipeline: the verdicts output on a log are exactly
those that the semantics of MFODL prescribes for the formula on the trace prefix the log
denotes (see [Correctness](#correctness)).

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
-nonewlastts           do not add a last maximal timestamp at the end of the log
-nofilterrel           do not skip the events of predicates the formula does not use
-ignore_parse_errors   skip ill-formed entries of the log instead of stopping
-stop_at_first_viol    stop at the first verdict
-no_rw                 do not rewrite a formula that is not monitorable as it stands
-mem                   print the peak memory usage on standard error
-gc_minor_heap <n>     the OCaml GC's minor heap size in words
-gc_space_overhead <n> the OCaml GC's space overhead in percent
```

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

Formulas are written in MonPoly's syntax: predicates over variables and constants, equalities
and comparisons of terms with arithmetic, the Boolean connectives, `EXISTS` and `FORALL`, the
past and future temporal operators with intervals (`PREV`, `NEXT`, `ONCE`, `EVENTUALLY`,
`PAST_ALWAYS`, `ALWAYS`, `SINCE`, `UNTIL`, `TRIGGER`, `RELEASE`; future intervals must be
bounded), the regular expressions of `MATCHF` and `MATCHP`, aggregations (`CNT`, `SUM`, `AVG`,
`MIN`, `MAX`, `MED`), and `LET`, `LETPAST` and `LETREC` definitions (the last is VeriMon's own,
see "Recursive definitions" below). A formula is monitorable if VeriMon
can compute its finite set of satisfying valuations at each time point; otherwise it rewrites
the formula, and reports that it is not monitorable if no rewrite helps.
`thys/MFODL_Parser/README.md` and `thys/VeriMon_CLI/README.md` list where VeriMon's reading of
the inputs differs from MonPoly's.


Correctness
-----------

Theorem `verimon_correct` (theory `CLI_Correctness` in `thys/VeriMon_CLI_Proof`) states that
whenever VeriMon starts monitoring:

- the formula file and the signature file denote the formula and the signature that VeriMon
  monitors (with `-negate`, the formula's negation), and are derived by the grammars of
  MonPoly's formulas and signatures (`monitored_Some_iff`);
- on every log, an error is reported exactly when the log does not denote a trace prefix, and
  otherwise the verdicts output are exactly the time points below the monitor's progress, with
  the tuples of values of the free variables that satisfy the formula there on every trace that
  extends the prefix.

The log is read without the events that VeriMon skips, those of declared predicates that do
not occur in the formula (with `-nofilterrel`, no event is skipped); the verdicts do not depend
on them (`verimon_correct_log`).

`verimon_correct_online` states the same for the log read in chunks: after each chunk, the
outputs so far are those of the prefix read so far, so that each verdict is output as soon as
the bytes that determine it have been read (`verimon_correct_chunk`, `verimon_correct_end`).
The time points of the verdicts output strictly increase (`verimon_increasing`): each is output
at most once, in order.

The unverified parts are small: the OCaml driver (`src/verimon.ml`, `src/verimon_io.ml`),
which reads the files and the log, prints the texts and verdicts the generated code gives it,
and locates errors in the log by line and column; four functions implemented in OCaml
(`src/verimon_runtime.ml`); and the code generator of Isabelle, the OCaml compiler and the
libraries used. `thys/VeriMon_CLI/README.md` describes the theorems in detail.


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
| `thys/VeriMon_Parsers` | `VeriMon_Parsers` | Both parsers and Containers in one heap, the parent of the monitor's sessions |
| `thys/Monitor_Algorithm` | `Monitor_Algorithm` | The monitoring algorithm, in a locale over its auxiliary structures and joins |
| `thys/Monitor_Algorithm_Proof` | `Monitor_Algorithm_Proof` | Progress, the algorithm's invariant and correctness |
| `thys/Monitor_Data_Structures` | `Monitor_Data_Structures` | Generic data structures: queues, deques, order-statistic trees, clusters, facts on mappings, sliding-window aggregation |
| `thys/Generic_Join_Devel` | `Generic_Join_Devel` | Multi-way joins |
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
sessions `MFODL_Syntax`, `Log_Parser`, `MFODL_Frontend`, `Monitor_Data_Structures` and
`Generic_Join_Devel` also build on their own and are checked again where the chain imports them.


Recursive definitions
---------------------

`LETREC p(x̄) = φ IN ψ` defines the predicate `p` for use in `ψ` by recursion through the
current time point: at each time point, taken in order, `p` is the least relation with
`p(x̄) ⟷ φ`, where the body `φ` may refer to `p` itself. `LETPAST` is the case in which the body
refers to `p` at earlier time points only. An example is the transitive closure of the edges `e`
reported at a time point (`tests/letrec.t` has this and other formulas):

    LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)

In the formalization, a recursive definition has a guard, `LetRec p γ φ ψ` (theory `Formula`):
`p` is the least relation with `p(x̄) ⟷ γ ∧ φ`. The guard bounds the relation at each time
point by a table that the monitor computes, which is why the iteration ends. VeriMon infers the
guard from the body (theory `Generators`, below), and proves that the inferred guard does not
change the relation. The guard can also be given, `LETREC p(x̄) = φ GUARD γ IN ψ`; a given
guard is part of the meaning, so a guard that is too small truncates the relation (for the
transitive closure, `GUARD e(x, _) AND e(_, y)` is the guard that VeriMon infers).

The construct and its analysis follow J. Schneider's development for MonPoly (branch
`letrec2`), whose theory of lexicographic least fixpoints is `Lexicographic_Fixpoint`; the
guard, the monitoring algorithm, the proofs below and the syntax are new.

| Where | What |
|---|---|
| `MFODL_Logic/Formula` | `letrec_sat`: the least fixpoint at a time point, given the predicate at the earlier ones; defined for every body |
| `MFODL_Logic/Recursive_Predicates` | The modes in which a formula refers to a predicate (`safe_letrec`: unused, past, positive, negative, non-future, any) and their meaning (`safe_letrec_rel`); for a body that is positive at the current time point, `letrec_sat` is the lexicographic least fixpoint (`letrec_sat_llfp`), satisfies its definition (`letrec_sat_unfold`) and is the least such predicate (`letrec_sat_least`); `sat_LetRec_LetPast` |
| `MFODL_Logic/Safety`, `Monitorable`, `Multiway`, `Safe_Finite`, `Typing` | A `LetRec` is safe if the guard does not refer to `p`, the body refers to `p` positively at the current time point and not in the future, guard and body have the parameters of `p` as their free variables, and guard, body and rest are safe. The executable check, the finiteness of the satisfying valuations, the multiway conversion, the typing rule, type inference (sound and complete) and type soundness cover it |
| `Monitor_Algorithm/Monitor` | `MLetRec`: the tables of `p` at a time point are computed from the empty table by evaluating the body on the tuples found so far, within the guard's table, until nothing is added (`letrec_iter`, `letrec_meval0`); each round starts from the state the body had before |
| `Monitor_Algorithm_Proof/Progress` | The tables of `p` are known up to the first time point at which the guard's or the body's is not, given `p` up to that time point (`letrec_progress`); bounds, monotonicity, eventual progress and independence of the trace's unread part |
| `Monitor_Algorithm_Proof/Monitor_Correctness` | The invariant of `MLetRec` (rule `LetRec` of `wf_mformula`), the loop (`letrec_meval0_correct`) and the case of `meval_correct` |
| `Monitor_Exec/Exec_Eval` | The executable monitor runs a `LetRec` by the algorithm itself (node `EKernel`), converting only its tables |
| `MFODL_Logic/Generators` | The guard inferred from the body (`infer_guard`), its soundness (`gen_sound`) and its redundancy: the definition with the inferred guard is the least fixpoint of the body alone (`inferred_guard_redundant`, `sat_LetRec_inferred`). The inferred guard is safe (`infer_guard_safe`), so a definition without a guard is safe if the guard can be inferred and the body meets the conditions on a body (`safe_LetRec_inferred`, `future_bounded_LetRec_inferred`) |

Without a guard, the least fixpoint need not be finite (`p(x) = a(x) OR (EXISTS y. p(y) AND
x = y + 1)`). The inference looks, for each parameter of `p`, for the subformulas of the body
that generate its values: a value of a parameter either comes from a subformula that does not
refer to `p` (whose projection to the variable is a generator), is the same parameter of `p` at
the current time point (which adds no value), or comes from `p` at an earlier time point (the
projection of `p`'s earlier tuples is a generator, so the guard is itself defined by recursion
on the past, a `LETPAST`). The analysis covers conjunctions, disjunctions, existential
quantifiers, `PREV` and `SINCE` (hence `ONCE`); a value that comes from arithmetic on `p`'s
values, or through `NOT`, an aggregation, a nested definition, `UNTIL` or a regular expression,
has no generator, and VeriMon then asks for a `GUARD`. A variable equated with another
(`x = y`) is not followed either. The inferred guard is safe whenever it exists, so for a
definition without a guard, the safety condition is: the guard can be inferred, and the body
refers to `p` positively at the current time point and not in the future, has the parameters of
`p` as its free variables, and is safe.

The inference completes J. Schneider's analysis for MonPoly (branch `letrec2`), which classifies
each variable of the body as bound externally, in the past, directly by the predicate, or not
at all, and was to show that the variable's values lie in a finite set; its proofs stopped at
conjunction. Here the classification yields formulas that describe that set, the guard, which
the monitor evaluates; the monitoring algorithm and its proofs did not change. That the set is
finite follows from the safety of the guard (`safe_formula_finite`).

A predicate bound by an enclosing `LetPast` or `LetRec` may occur in the rest `ψ` of a nested
`LetRec`, but not in its guard or body.

The iteration is naive: every round evaluates the body on all tuples found so far, and it runs
on the specification-level algorithm, not on the optimized evaluator that runs the other
operators (only the algorithm's general join got an index, `join_code` in
`Monitor_Impl/Monitor_Instance`). The transitive closure of a chain of 200 edges at one time
point (about 20 000 pairs, 200 rounds) takes 8 seconds, that of 100 edges 0.9 seconds.


Performance
-----------

`evaluation/perf` is a suite of 285 formulas on synthetic logs, each chosen to exercise one
operator or one shape of formula. It times VeriMon, and, for comparison, an installed MonPoly
(`--monpoly`), and compares their verdicts; see `evaluation/perf/README.md`. On its latest run,
VeriMon 2.0 took 0.81 times the time of MonPoly's own algorithm (geometric mean over the 264
formulas both finish; faster on 236, none more than 2x slower), with the same verdicts
everywhere; the other 21 formulas are ones MonPoly does not monitor. Against VeriMon 1
(`monpoly -verified`) the geometric mean was 0.98, on an earlier run.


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
