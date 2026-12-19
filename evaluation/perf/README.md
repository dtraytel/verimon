# Performance suite

336 hand-picked formulas in 35 groups, each there for a stated reason (`suite.txt`, one
annotated line per formula), run on synthetic logs under VeriMon (`verimon`) and, for
comparison, under an installed [MonPoly](https://bitbucket.org/jshs/monpoly), with a 5-second
timeout per run and the best of three repetitions.

```
python3 gen_logs.py                          # seventeen synthetic logs (about 49 MB), a few seconds
dune build                                   # in the repository's root: _build/default/src/verimon.exe
python3 run_suite.py --monpoly PATH/monpoly  # results/{results.json,results.csv,report.md}
python3 plot.py                              # results/ratios.svg, the ratios per group
```

## Systems

| system | what runs |
|---|---|
| `verimon` | this repository's program (`--bin`, default `_build/default/src/verimon.exe`) |
| `monpoly` | MonPoly's own algorithm: the external binary without flags |
| `monpoly-verified` | VeriMon 1: the external binary with `-verified` |

MonPoly is not part of this repository. `--monpoly PATH` (default: `$MONPOLY`, else `monpoly` on
the PATH) names its binary; without one, `--systems verimon` runs VeriMon alone. The first system
of `--systems` (default `monpoly,verimon`) is the reference of the report's ratios. The verdicts
of the systems are hashed and compared, and disagreements are listed.

A system `NAME:ARGS` runs `NAME` with the extra arguments `ARGS` (split as by a shell), so that
one binary can be compared under different flags in one interleaved run, e.g. the default index
policy against `-index all`:

```
python3 run_suite.py --systems 'verimon,verimon:-index all'
```

A system `NAME/TAG` (also `NAME/TAG:ARGS`) runs the binary that `--bins TAG=PATH` names instead
of `--bin` (or MonPoly's), so that two builds can be compared in one interleaved run:

```
python3 run_suite.py --systems verimon/old,verimon --bins old=PATH/verimon.exe
```

Each run records the wall time, the child's CPU time (user+sys, from `wait4`; not recorded
where Python has no `os.waitid`, e.g. on macOS) and, for VeriMon, its peak resident set size
(`VmHWM` from `/proc/self/status`, which VeriMon prints with `-mem`, so only on Linux;
`wait4`'s figure would include the Python harness's own, as the child is started by `vfork`).
`report.md` gives the geometric means of the CPU-time and peak-RSS ratios next to that of the
wall times, per system and per family (the peak RSS only between systems that report it, i.e.
VeriMon against VeriMon), and all three values per formula in the full table; `results.json`
and `results.csv` have them too (`cpu`, `rss_kb`). On macOS, only the wall times are recorded.

Each formula is also charged with a floor: the CPU time of a formula that reads the same log
and the events of the same predicates, and outputs nothing (`(EXISTS fv0, ..., fvk. P(fv0, ...,
fvk) AND NOT (fv0 = fv0)) OR ...` over the predicates the formula uses, `(P() AND FALSE)` for a
nullary `P`, `FALSE` for none). The floor is what reading the log costs: lexing, skipping the
events of other predicates, parsing and converting the events and building the tables of each
time point. The net time, the CPU time minus the floor, is what the formula's operators cost.
The floors run as formulas of their own, one per log and set of predicates (`--no-floors` skips
them), and `report.md` lists them, the share of the floor in the CPU times and, between
systems, the ratio of the net times of the formulas whose net time is at least 0.05 s.
`results.json` has the floors under `floors`, each formula's floor by name (`floor`), and each
system's floor CPU time and net CPU time (`floor_cpu`, `net_cpu`); `results.csv` has them as
its last columns (`<system>_floor_cpu_s`, `<system>_net_cpu_s`).

`run_suite.py` also takes `--suite` (`suite.txt`), `--reps` (default 3, at most 3), `--timeout`
(5 s), `--jobs` (2 workers), `--budget` (1800 s of wall time) and `--families`/`--names` to run a
subset. Repetitions are interleaved across the systems. When the projected wall time exceeds the
budget the remaining formulas get one repetition, and if even that would exceed it they are
skipped; the report says which happened.

## The groups

The groups cover the operators VeriMon supports: joins, anti-joins, constraints, assignments and
the arithmetic of terms (`terms`, with `tp` and `ts`), disjunction and the quantifiers, the
derived connectives (`derived`), Prev and Next, the past and future windows, Since and Until with
bounded and unbounded intervals (`past_inf`), the aggregations at one time point, over past and
future windows and over Since and Until (`agg_once`, `agg_fut`, `agg_more`), Let, the temporal
regexes, FRZ (`frz`, and `frz_rw` for the freezes the rewriter introduces), and, in `andtrigger`,
`andrelease` and `vm_only`, the operators MonPoly does not monitor (TRIGGER, RELEASE, LETPAST, an unguarded
HISTORICALLY or ALWAYS, EQUIV), for which the report records VeriMon's times alone. VeriMon's
cost of FRZ grows with the square of the log's length, so the `frz` group runs on the short logs
`tp250`, `tp500` and `tp1000` (base's shape), and MonPoly runs FRZ with `-nofilteremptytp`,
since its filter of empty time points rejects FRZ.
The `probe` group joins a guard with a large past, future or Let-bound window on the log `miss`
(1000 time points of base's shape, with the values of B, C and D shifted out of A's range), so
that the guard matches nothing and the join's cost is that of probing the window; its control
`probe-once-eq` binds all of the window's columns.
The `letrec` group runs LETREC, which MonPoly does not have (it is not run there), on graph
logs over `e(int,int)` with their own signatures (`NAME.sig` next to `NAME.log`; the other logs
use `perf.sig`): chains of 100, 200, 400 and 4000 edges, a random graph of 300 edges over 200
nodes and `iso100k`, a chain of 100 edges beside 100 000 disjoint edges, each at one time point,
`grow`, 3 random edges over 600 nodes per time point for 200 time points, and `gchain400`, the
edge t->t+1 at time point t for 400 time points. It has the linear transitive closure and its
left-recursive mirror (delta iteration), the closure by squaring `tc(x,z) AND tc(z,y)` (which the
preparation evaluates as the linear closure; on `iso100k` each of the linear closure's 100 rounds
probes the 100 000 base edges, whose index is built once), two non-linear bodies that stay naive
(`p(x,z) AND p(y,z)` and three factors), a constant query `tc(1, y)`, on `grow`, reachability over
all edges so far (`ONCE e` in the body), linear and by squaring, and single-source reachability
(`lr-reach1-*`): on `chain4000`, 4000 rounds of one new tuple each against the edge relation
(either operand order), and on `gchain400` over `ONCE e`, also bound by a LET outside the
definition. Their gains come from the indices of the body's join operands (the edges, pinned once
per time point; the window's, kept across the rounds and the time points); `-index none` runs
them without.
The `cstr` group conjoins a comparison to ONCE, SINCE and UNTIL whose right operand binds the
comparison's variables; VeriMon's preparation moves the comparison into the right operand
(`cstr-once50-in` writes it there by hand, as a control).
The `ceq` group conjoins an equality to windows, predicates and multiway conjunctions; the
preparation also moves it into the predicates, where a constant instantiates the argument, so
that the window keeps only the matching tuples (`ceq-once50-in` writes it there by hand).

## Results

`report.md` and `ratios.svg` are a run of the current VeriMon (6a5568e, `verimon`) against the
VeriMon 2.0 of the earlier MonPoly comparison below (`verimon/old`, built from the `src/` of
ce782c1, the commit that recorded that comparison, with its `-mem` changed to print `VmHWM` as
the current one does instead of `VmPeak`), with all 336 formulas, the defaults (3 repetitions,
5-second timeout, 2 workers) and the two interleaved on a 4-core machine
(`--systems verimon/old,verimon --bins old=PATH`). The suite took 617 s of wall time. Since
VeriMon 2.0, the log parser is faster, and VeriMon has LETREC, a native evaluation of a
conjunction with a release (`MAndRelease`), the rewriting of a trigger with 0 in its interval,
LET sharing in the rewriter, the frozen atom in place of the frozen conjunct and the parser fix
for long chains of binary operators.

| | verimon / verimon/old |
|---|---|
| formulas both finish | 308 |
| CPU time: geometric mean | 0.85 |
| CPU time: median | 0.90 |
| CPU time: faster / more than 1.1x slower / more than 1.2x slower | 257 / 11 / 0 |
| wall time: geometric mean | 0.85 |
| floors (reading the log, the 35 floors over 0.05 s) | 0.80 (0.63 to 1.00) |
| net CPU time (208 formulas with at least 0.05 s for both) | 0.95 |
| peak RSS: geometric mean | 1.49 (median +7.8 MB) |
| timeouts (5 s) | 4 of `verimon/old`, none of `verimon` |
| verdict disagreements | 3, at the last time point only (below) |

Per group, the geometric mean of the CPU-time ratio verimon / verimon/old over the formulas both
finish, its extremes, and that of the peak RSS:

| group | both finish | CPU | smallest | largest | RSS |
|---|---|---|---|---|---|
| join | 9 | 0.83 | join-self3 0.73 | join-first 0.90 | 1.60 |
| join_scale | 5 | 0.92 | join-dom1000 0.81 | join-rate80 1.09 | 1.58 |
| andnot | 8 | 0.85 | andnot-swap 0.76 | andnot-chain 0.95 | 1.60 |
| rel | 8 | 0.80 | rel-eq 0.68 | rel-const 0.92 | 1.56 |
| or_exists | 6 | 0.87 | exists-wide 0.79 | exists-guard 0.98 | 1.59 |
| prevnext | 8 | 0.82 | prev-unary 0.70 | prev-first 0.91 | 1.59 |
| once | 16 | 0.93 | once-raw0 0.68 | once-g2000 1.11 | 1.38 |
| once_exists | 5 | 0.77 | onceex-5 0.66 | onceex-20 0.90 | 1.55 |
| once_scale | 4 | 0.91 | once-rate10 0.78 | once-dom50 1.03 | 1.53 |
| since | 13 | 0.95 | since-inf 0.76 | since-u500 1.14 | 1.41 |
| eventually | 8 | 0.97 | ev-raw5 0.80 | ev-n500 1.11 | 1.43 |
| until | 6 | 0.89 | until-bb50 0.85 | until-bb5 0.97 | 1.47 |
| burst | 9 | 0.97 | burst-p3 0.82 | burst-n10 1.15 | 1.36 |
| nested | 11 | 0.98 | nest-oo5 0.91 | nest-oo20 1.13 | 1.52 |
| agg | 8 | 0.86 | agg-nogroup 0.59 | agg-cnt 1.12 | 1.61 |
| agg_once | 22 | 0.90 | aggonce-c500 0.66 | aggonce-med5 1.06 | 1.49 |
| agg_fut | 5 | 0.90 | aggev-cnt5 0.83 | aggguard-sum 1.04 | 1.57 |
| let | 4 | 0.84 | let-neg 0.78 | let-twice 0.90 | 1.60 |
| wide | 8 | 0.86 | wide-until 0.69 | wide-once500 0.94 | 1.55 |
| long | 12 | 0.95 | long-cnt10000 0.80 | long-ev100 1.07 | 1.40 |
| policy | 10 | 0.96 | pol-threshold 0.78 | pol-sumfilter 1.17 | 1.49 |
| match | 11 | 0.82 | match-fseq 0.64 | match-p1 1.02 | 1.55 |
| andtrigger | 5 of 6 | 0.90 | atrig-5 0.85 | atrig-inf 0.98 | 1.46 |
| andrelease | 3 of 8 | 0.10 | arel-b5 0.07 | arel-narrow 0.19 | 1.29 |
| frz | 29 | 0.96 | frz-next 0.67 | frz-len250 1.15 | 1.53 |
| frz_rw | 8 | 0.82 | frzrw-ev 0.74 | frzrw-oncelb 0.89 | 1.45 |
| past_inf | 5 | 0.91 | inf-since 0.84 | inf-negsince 0.99 | 1.19 |
| derived | 6 | 0.84 | der-true 0.70 | der-false 0.94 | 1.59 |
| terms | 10 | 0.81 | term-chain 0.64 | term-f2i 1.02 | 1.56 |
| agg_more | 10 | 0.90 | agg-until 0.76 | agg-avgonce 1.04 | 1.56 |
| vm_only | 16 | 0.84 | der-hist20 0.65 | der-equiv 1.03 | 1.53 |
| probe | 7 | 1.00 | probe-ev50-c 0.93 | probe-once-c 1.11 | 1.28 |
| letrec | 0 of 22 | - | - | - | - |
| cstr | 6 | 0.68 | cstr-once50 0.44 | cstr-once50-in 1.01 | 1.38 |
| ceq | 7 | 0.34 | ceq-varvar50 0.10 | ceq-once50-in 0.85 | 1.44 |

The largest gains are in `andrelease` (`arel-b5` 4.21 s to 0.29 s, `arel-5` 4.38 s to 0.36 s,
`arel-narrow` 2.33 s to 0.43 s), where VeriMon 2.0 evaluated the release by its bounded encoding,
and in `ceq` and `cstr`, whose equalities and comparisons the preparation now moves inward
(`ceq-varvar50` 1.39 s to 0.14 s, `ceq-once50` 1.09 s to 0.16 s, `cstr-once50` 2.49 s to 1.11 s).
Elsewhere most of the gain is the log's reading: the floors take 0.80 of the time, the net times
0.95. No formula is more than 1.2x slower. A few large windows are slightly slower in both of two
full runs (`ev-g500` 1.13 and 1.09, `ev-n500` 1.12 and 1.11, `once-g2000` 1.13 and 1.11,
`since-nb20` 1.16 and 1.11, `pol-sumfilter` 1.13 and 1.17); between the two runs, a formula's
ratio varies by a median of 9%, and the six formulas over 1.2x in the first run (up to 1.29,
`join-rate10`) are at 0.87 to 0.94 in the second.

`verimon/old` does not finish 28 formulas, which `verimon` runs: the 22 of `letrec` (its parser
has no LETREC; 0.01 to 2.2 s, `lr-cosucc-c100` the longest), `arel-always` and `atrig-hist`
(not monitorable then; 0.25 s each), and `arel-20`, `arel-lb`, `arel-neg` and `arel-alpha`
(timeouts; 0.41 to 0.93 s). `arel-5` finished in 4.4 s here and timed out in the first run.

The peak RSS grows by a nearly constant 1.5 to 10 MB (a median of 7.8 MB; 12.6 MB to 19.2 MB for
`FALSE` on `base`), most likely as the binary's code and static data are larger (13.4 MB against
4.5 MB), so the ratio is largest for the formulas that need little memory (1.6) and
about 1.1 for those with windows of 80 MB or more.

The verdicts differ on `arel-5`, `arel-narrow` and `arel-b5` (all on `base`), only at the last
time point, 5999: `verimon` outputs it, `verimon/old` does not, and all other lines are the same.
At the end of the log, the driver adds a time point with a maximal timestamp, after which the
release's interval [1,5] (or [1,10]) after 5999 is known to contain no time point; so the
release holds at 5999 and the verdict is that of the conjunct (`A(x,y)` or `B(x,y)` at 5999).
VeriMon 2.0's bounded encoding of a release (`release_safe_bounded`) contains a NEXT and an
UNTIL that need a time point after the added one, so it does not output 5999. With
`-nonewlastts` the outputs of `verimon/old` are a prefix of those of `verimon` (to 5988 instead
of 5993 on `arel-5`, 5978 instead of 5987 on `arel-narrow`, the same on `arel-b5`).

`report_monpoly.md` and `ratios_monpoly.svg` are the earlier run of VeriMon 2.0 (b4d17739)
against MonPoly's own algorithm, with the 285 formulas the suite had then, 8 workers
(`--monpoly PATH --jobs 8`, the default systems `monpoly,verimon`). The suite took 75 s of wall
time.

| | verimon / monpoly |
|---|---|
| formulas both finish | 264 |
| geometric mean | 0.81 |
| median | 0.83 |
| verimon faster | 236 |
| within 10% | 81 |
| more than 2x slower | 0 |
| timeouts (5 s) | none |
| verdict disagreements | none |

MonPoly does not monitor 21 of those 285 formulas (the `andtrigger` and `vm_only` groups, among them
`der-equiv` and `lp-chain`), which VeriMon runs in 0.2 to 0.8 s. The largest ratios are
`frz-neglag` (1.37), `frz-agg` (1.24), `frz-sincelag` (1.23) and `pol-sincefutb` (1.20); every
other formula is at most 1.13x. The fastest formulas relative to MonPoly are `frz-nested` (0.04),
`onceex-not50` (0.21) and `onceex-50` (0.27).

`ratios_v1.svg` (verimon/monpoly-verified) is from an earlier run of the same code against
VeriMon 1, on a noisier 2-worker machine (the suite took 1561 s there): a geometric mean of 0.98
over the 282 formulas both finish, none more than 2x slower, no verdict disagreements.

`report.md` gives, per system against the reference: the counts of finished, timed-out, refused
and erroneous runs; the geometric mean and median of the runtime ratio over the formulas both
finish; the ratio per family with its extremes; the fifteen formulas where the system is slowest
relative to the reference and the ten where it is fastest; every timeout, refusal and error; and
the full table with each formula's reason.
