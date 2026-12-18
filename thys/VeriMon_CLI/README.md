# VeriMon: the verified monitor with MonPoly's command line

This session composes the verified parts of VeriMon into one program, VeriMon 2.0
(`verimon`), whose decisions are made in Isabelle/HOL and which reads MonPoly's
command line:

- the formula file is parsed by the verified parser (session `MFODL_Parser`);
- the signature file is read by a verified reader (theory `Signature_Reader`);
- the parsed formula is converted into the monitor's formula as MonPoly's front
  end does (theory `Surface_Conversion`);
- the monitor is started (`vinit`, theory `MFODL_Monitor_Exec.Log_Monitor`)
  and runs on the log in chunks (`vfeed_chunk`, `vfinish`);
- the verdicts and messages are worded as MonPoly words them (theories
  `CLI_Options` and `CLI_Output`).

The OCaml driver (`src/verimon.ml`, `src/verimon_io.ml`) only reads the files that
`cli_main` asks for, prints the texts it is given, runs the loop over the log, and locates
errors in the log by line and column.

## Theories

| Theory | Content |
|---|---|
| `Signature_Reader` (session `Log_Parser`) | Signature files: grammar `G_sig` over the log lexer's tokens, its language `sig_lang`, the reader `read_sig` with MonPoly's messages, and `read_sig_correct` |
| `Surface_Conversion` (session `MFODL_Frontend`) | MonPoly's free-variable order (`MFOTL.free_vars`), its syntactic sugar (`normalize_syntax`, as MonPoly's front end applied it for VeriMon 1), the conversion `conv_formula` into `Formula.formula`, the folding of ground terms, and `sat_fold_ground` |
| `CLI_Options` | MonPoly's options and `Arg.parse`'s messages: `parse_command`, `config` |
| `CLI_Output` | Verdicts (`show_results`), timestamps (`-unix`), MonPoly's tuple order, and the messages for errors in the log |
| `CLI` | `cli_main` |
| `Log_Monitor_Correctness` (session `Monitor_Exec_Proof`) | The prefix that a log denotes (`log_prefix`) and the specification of the verdicts (`verdict_spec`) |
| `CLI_Correctness` (session `VeriMon_CLI_Proof`) | What the input files denote (`monitored`) and the correctness theorems `verimon_correct`, `verimon_correct_online` and `verimon_increasing` |
| `CLI_Export` | The code export (`src/verimon_code.ml`) |

## Correctness

`CLI_Correctness.verimon_correct`: if the program starts the monitor on the contents of the
formula file and the signature file (`cli_start prog args pf ftext stext = Run …`), then

- the two files denote a signature `L` and a formula `φ`
  (`monitored conf pf ftext stext = Some (L, φ)`): the parsed formula (its negation with
  `-negate`), converted, with the types that the type checker infers;
- on every log, given in chunks `ss`, the outputs are those that `φ` prescribes for the prefix
  that the log denotes:

  ```
  vresult (vrun cf fin z ss) = map_option (verdict_spec L φ)
    (log_prefix (keep_spec (c_filter conf) φ L) (sf pf) L fin (concat (map Rep_bytes ss)))
  ```

  `vresult` is `None` if the outputs contain an error and otherwise their verdicts. So the run
  reports an error exactly when the log denotes no prefix, and on a log that denotes a prefix
  `π` the verdicts are exactly `verdict_spec L φ π`: the time points `i` below the progress on
  `π`, with their timestamps, and the tuples `v` of values of the free variables of `φ`, in
  ascending order of the variables (the order in which a verdict lists them), such that
  `Formula.sat σ Map.empty (val … v) i φ` holds on every well-typed trace `σ` that extends `π`.
  The verdicts are compared as the monitor outputs them, without a conversion.

The log is read without the events that the monitor skips (`keep_spec`): those of declared
predicates that do not occur in the formula, and none with `-nofilterrel`. A malformed event of
such a predicate is not an error. The verdicts do not depend on the skipped events
(`verimon_correct_log`): if the whole log denotes a prefix `π`, they are `verdict_spec L φ π`.

`monitored_Some_iff` characterizes `monitored` by the grammars: the formula file is lexed into
tokens that the grammar of MonPoly's formulas derives (`mfodl_Formula`), and the signature file
into tokens that the grammar of signatures derives (`sig_lang`).

`CLI_Correctness.verimon_correct_online` states the same online, as the driver runs the
monitor: after the chunks `ss` read so far,

```
vresult (fst (vfeed_chunks cf ss z)) = map_option (verdict_spec L φ)
  (stream_prefix (keep_spec (c_filter conf) φ L) (sf pf) L (concat (map Rep_bytes ss)))
```

so the outputs so far contain an error exactly when the bytes read so far denote no prefix, and
otherwise their verdicts are exactly those of the prefix `π` that these bytes denote. Since the
outputs of a further chunk are appended, it outputs an error if the bytes then no longer denote
a prefix, and otherwise the verdicts `verdict_spec L φ π' - verdict_spec L φ π` that the longer
prefix `π'` adds (`verimon_correct_chunk`), and so does the end of the log, for the prefix that
the whole log denotes (`verimon_correct_end`). Every verdict is thus output as soon as the
bytes that determine it have been read, and not again by a later chunk.

Within a chunk, the time points read are evaluated in one step of the monitor (`vitemsb`; one
step per time point with `-verbose`, which reports each). The theorems hold for both: the
verdicts are the same, only grouped differently (`vitemsb_ok` in `Log_Monitor_Correctness`,
`egood_vrunb` in `Log_Monitor_Online` for the invariant between chunks).

`CLI_Correctness.verimon_increasing` (`vrun_increasing` in `Log_Monitor_Online`): whatever the
log, the time points of the verdicts output strictly increase, so each time point is output at
most once, in order, also within a chunk.

The types matter for aggregations (an aggregation's type annotation decides,
for example, whether `SUM` is an integer or a floating point sum), so `φ` carries
the inferred types.

Not covered: the driver's printing of the verdicts (`verdict_out`), the
location of errors in the log, what is output after the first error, and the four functions that `CLI_Export` implements in OCaml (strings of
characters as byte strings, decimal representation of integers, and the test
whether a string is quoted).

## Building

```
cd thys && isabelle build -b -e -d . VeriMon_CLI VeriMon_CLI_Proof
cp VeriMon_CLI/verimon_code.ocaml ../src/verimon_code.ml
```

`VeriMon_CLI` holds the definitions and the code export and builds on the code
sessions only (`Monitor_Exec`, whose ancestors contain no correctness proof);
`VeriMon_CLI_Proof` checks the end-to-end theorems on top of the proof sessions.
Exporting the code alone needs only `isabelle build -e -d . VeriMon_CLI`.

The parser's tables are large: under `Code_Target_Nat`, natural number
literals would be exported as calls of `nat_of_integer` that ocamlopt compiles
into code, and it fails with a stack overflow. `CLI_Export` prints them as
constructor applications (`natlit`), which OCaml compiles into static data.

## Performance

Measured on the performance suite (`evaluation/perf`: 285 formulas on synthetic
logs of about 47 MB, best of 3, 5-second timeout); `evaluation/perf/README.md`
has the details. Against MonPoly's own algorithm, on the run of VeriMon 2.0 (8 workers),
and against VeriMon 1 (`monpoly -verified`, as built from the branch
`refine-parser`), on an earlier, noisier run (2 workers on a 4-core machine):

| | `verimon` / `monpoly` | `verimon` / `monpoly -verified` |
|---|---|---|
| formulas both finish | 264 | 282 |
| geometric mean | 0.81 | 0.98 |
| median | 0.83 | 0.98 |
| faster / more than 2x slower | 236 / 0 | 153 / 0 |
| verdict disagreements | none | none |

`verimon` monitors all formulas of the suite, among them `der-equiv`,
`A(x,y) AND (C(x) EQUIV C(y))`, which VeriMon's rewriting distributes into a
disjunction (the equation of `Rewriting.rewrite` for a disjunction one level
down a conjunction, as `EQUIV` produces). The largest ratio against
`monpoly -verified` was `lp-chain` (1.62 on a quiet machine), whose run outputs
100 MB of verdicts. What remains of the
printing's cost is the check that the monitor's order of the tuples is MonPoly's
(`rows_of`), which `monpoly -verified` does as it streams.

Start-up (`-check` on the 285 formulas, best of 5): 4.0 ms median, the same as
`monpoly -verified`; the verified formula parser, signature reader and
conversion cost no measurable time.

The verdicts are printed with `verdict_fold` (theory `CLI_Output`), which
passes each piece of the text and each integer of a tuple to the driver,
which appends them to one buffer; it is proved equal to the fold over the
pieces of `verdict_out` (`verdict_fold_eq`). With `verdict_out`'s lists, the
same suite had a geometric mean of 1.06 against `monpoly -verified` and
`lp-chain` timed out (6.4 s against 1.8 s).

Compiled with flambda (`dune build --release`), `verimon` is about 7% faster
on the suite with OCaml 4.14.1 and about 2% with OCaml 5.5.1, against the
same OCaml 4.14.1 without flambda; under OCaml 5, the minor heap's default is
4M words (`Verimon_io.default_minor_heap`), 768k under OCaml 4.

## Differences from MonPoly and from VeriMon 1

VeriMon 1 was MonPoly's mode `monpoly -verified`: MonPoly's unverified front end
read the inputs and prepared the formula for the verified monitor. Before VeriMon
became a program of its own, a differential test replayed the commands of
MonPoly's tests with `monpoly -verified` and with `verimon` and compared
standard output, standard error and exit code. All 95 commands that ran
`monpoly -verified` gave the same output. Of all 841 `monpoly` commands (run
with `-verified` added, and without the lines in which MonPoly prints the input
or analyzed formula), 631 gave the same output; the others differed as follows:

- 141 used `-debug`, which prints MonPoly's internal state.
- 47 differed in the reason why a formula is not monitorable (MonPoly prints its
  own analysis of the subformula and of safe-range-ness; `verimon` the
  verified monitor's).
- 9 grepped for the analyzed formula, which `verimon` does not print.
- 6 differed in the message of a type error, which is the verified type
  checker's.
- 5 used `-load`, which is refused.
- 1 formula is monitorable only after MonPoly's own rewriting, to which
  `monpoly -verified` fell back when VeriMon's preparation failed;
  `verimon` does not.
- 1 differed in the message for a formula that the parser rejects.

In detail:

- The verified parser rejects some formulas that MonPoly's parser accepts (see
  `thys/MFODL_Parser/README.md`), and reports a rejection with its own message.
- MonPoly's checks of the input formula (`Rewriting.check_wff` and
  `check_syntax`) are done with MonPoly's messages for intervals, unbounded
  future operators and undeclared predicates; the checks of `LET` and of
  aggregations, whose messages print subformulas, and type errors are left to
  the conversion and to the verified type checker.
- `-check` and `-verbose` do not print the input or the analyzed formula.
- `EQUIV` is `(φ IMPLIES ψ) AND (ψ IMPLIES φ)`; MonPoly's conversion without
  rewriting has `(φ IMPLIES ψ) AND (ψ IMPLIES ψ)`.
- `-load` and `-combine` are refused; `-debug`, `-stats` and the options of
  MonPoly's own algorithm are accepted and ignored.
- The usage text names `verimon` and lists its options.
- MonPoly's log commands (`> get_pos <` and the like) are refused.

The messages that the verified front end prints are MonPoly's, word for word,
also where they name MonPoly's modules (for example
`Libmonpoly.Verified_adapter.UnsupportedFragment` for a formula outside the
supported fragment).

`tests/verimon.t` runs `verimon` on examples of verdicts, errors in the log, the
checks of the input, and the command line; the other tests in `tests/` are
MonPoly's and VeriMon 1's tests, run with `verimon`.
