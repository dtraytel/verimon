# Performance suite

349 hand-picked formulas in 36 groups, each there for a stated reason (`suite.txt`, one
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
regexes, FRZ (`frz`, and `frz_rw` for the freezes the rewriter introduces), Since and Until whose
right operand the rewriter restricts by the left one (`restrict`), and, in `andtrigger`,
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

`report.md` and `ratios.svg` compare the current VeriMon (the code of 553a4ec, `verimon`) with the
VeriMon 2.0 of the earlier MonPoly comparison below (`verimon/old`, built from the `src/` of
ce782c1, the commit that recorded that comparison, with its `-mem` changed to print `VmHWM` as
the current one does instead of `VmPeak`); `report.md` also has the version before the rewriter's
restriction of Since and Until (d7add86, `verimon/main`). All 349 formulas ran with the defaults
(3 repetitions, 5-second timeout, 2 workers) and the three interleaved on a 4-core machine
(`--systems verimon/old,verimon,verimon/main --bins old=PATH,main=PATH`). The machine was noisy, so
the suite ran three times (1133 s, 894 s and 1083 s of wall time, the first with the last two
systems swapped), and the CPU and wall times are the best of the nine repetitions. In the first two
runs, eleven floors ran once to stay within the budget; the third had `--budget 3600`.

| | verimon / verimon/old | verimon / verimon/main |
|---|---|---|
| formulas both finish | 320 | 349 |
| CPU time: geometric mean | 0.80 | 0.96 |
| the same in each of the three runs | 0.80, 0.80, 0.81 | 0.94, 0.96, 0.95 |
| CPU time: median | 0.88 | 1.01 |
| CPU time: more than 1.1x faster / slower | 201 / 0 | 13 / 0 |
| largest ratio | 1.03 (`nest-oo500`) | 1.06 (`join-rate80`) |
| wall time: geometric mean | 0.80 | 0.96 |
| floors (reading the log, the 36 floors over 0.05 s) | 0.77 (0.64 to 0.93) | 1.01 (0.99 to 1.03) |
| net CPU time (formulas with at least 0.05 s for both) | 0.85 (238) | 0.92 (251) |
| peak RSS: geometric mean | 1.41 (median +7.9 MB) | 0.97 (median +0.2 MB) |
| timeouts (5 s) | 5 of `verimon/old` in every run, none of `verimon` | none |
| verdict disagreements | 3, at the last time point only (below) | none |

Per group, the geometric mean of the CPU-time ratio verimon / verimon/old over the formulas both
finish, its extremes, that of the peak RSS, and that of the CPU-time ratio verimon / verimon/main
(over all of the group's formulas):

| group | both finish | CPU | smallest | largest | RSS | CPU against `verimon/main` |
|---|---|---|---|---|---|---|
| join | 9 | 0.83 | join-self3 0.72 | join-one 0.87 | 1.61 | 1.01 |
| join_scale | 5 | 0.89 | join-dom1000 0.86 | join-rate80 0.93 | 1.59 | 1.03 |
| andnot | 8 | 0.85 | andnot-wide 0.81 | andnot-chain 0.88 | 1.62 | 1.01 |
| rel | 8 | 0.81 | rel-const 0.77 | rel-assign2 0.87 | 1.60 | 1.01 |
| or_exists | 6 | 0.84 | exists-one 0.81 | or-plain 0.85 | 1.61 | 1.01 |
| prevnext | 8 | 0.79 | prev-unary 0.67 | prev-join3 0.86 | 1.60 | 1.01 |
| once | 16 | 0.91 | once-raw0 0.70 | once-first50 0.98 | 1.39 | 1.01 |
| once_exists | 5 | 0.89 | onceex-not50 0.86 | onceex-5 0.90 | 1.56 | 1.02 |
| once_scale | 4 | 0.95 | once-dom1000 0.93 | once-dom50 0.97 | 1.55 | 1.01 |
| since | 13 | 0.92 | since-bb5 0.88 | since-nb20 0.97 | 1.43 | 1.01 |
| eventually | 8 | 0.92 | ev-raw5 0.76 | ev-g500 1.00 | 1.43 | 1.01 |
| until | 6 | 0.91 | until-bb50 0.87 | until-nu20 0.97 | 1.48 | 1.01 |
| burst | 9 | 0.92 | burst-p2 0.84 | burst-n10 1.02 | 1.38 | 1.01 |
| nested | 11 | 0.97 | nest-oo5 0.92 | nest-oo500 1.03 | 1.52 | 1.02 |
| agg | 8 | 0.85 | agg-nogroup 0.78 | agg-med 0.89 | 1.61 | 1.01 |
| agg_once | 22 | 0.88 | aggonce-c5 0.70 | aggonce-dom1000 0.97 | 1.51 | 1.00 |
| agg_fut | 5 | 0.92 | aggguard-sum 0.89 | aggev-cnt5 0.97 | 1.58 | 0.99 |
| let | 4 | 0.86 | let-once 0.84 | let-neg 0.87 | 1.60 | 1.01 |
| wide | 8 | 0.82 | wide-since 0.76 | wide-oncejoin 0.90 | 1.56 | 1.01 |
| long | 12 | 0.90 | long-cnt100 0.74 | long-g10000 1.00 | 1.41 | 1.01 |
| policy | 10 | 0.91 | pol-p2 0.83 | pol-sincefut 0.98 | 1.50 | 1.02 |
| match | 11 | 0.83 | match-pcnt 0.68 | match-falt 0.89 | 1.55 | 1.01 |
| andtrigger | 5 of 6 | 0.89 | atrig-50 0.87 | atrig-lb 0.92 | 1.47 | 1.01 |
| andrelease | 3 of 8 | 0.12 | arel-b5 0.09 | arel-narrow 0.20 | 1.31 | 1.01 |
| frz | 30 | 0.93 | frz-relnest 0.42 | frz-nested 1.03 | 1.50 | 0.98 |
| frz_rw | 10 of 11 | 0.76 | frzrw-ors 0.56 | frzrw-oncelb 0.88 | 1.12 | 0.93 |
| restrict | 9 | 0.19 | rst-since1-o 0.07 | rst-since0-d 0.76 | 0.27 | 0.20 |
| past_inf | 5 | 0.91 | inf-prev 0.85 | inf-negsince 0.96 | 1.21 | 1.01 |
| derived | 6 | 0.85 | der-true 0.79 | der-guardalw 0.89 | 1.60 | 1.01 |
| terms | 10 | 0.83 | term-modfilt 0.78 | term-i2f 0.87 | 1.57 | 1.01 |
| agg_more | 10 | 0.91 | agg-empty 0.77 | agg-avgev 0.96 | 1.57 | 1.01 |
| vm_only | 16 | 0.82 | der-hist20 0.65 | lp-chain 0.96 | 1.53 | 1.00 |
| probe | 7 | 0.97 | probe-once-c 0.94 | probe-ev50-c 1.01 | 1.29 | 1.00 |
| letrec | 0 of 22 | - | - | - | - | 0.99 |
| cstr | 6 | 0.67 | cstr-once50 0.44 | cstr-once50-in 0.96 | 1.39 | 1.01 |
| ceq | 7 | 0.32 | ceq-varvar50 0.12 | ceq-once50-in 0.76 | 1.44 | 1.01 |

### Against VeriMon 2.0

The largest gains are in `andrelease` (`arel-b5` 4.00 s to 0.34 s, `arel-5` 4.03 s to 0.37 s,
`arel-narrow` 2.03 s to 0.41 s), where VeriMon 2.0 evaluated the release by its bounded encoding,
in `restrict` (`rst-since1-o` 2.96 s to 0.20 s), where the left operand of a Since or Until
restricts the right one, and in `ceq` and `cstr`, whose equalities and comparisons the preparation
moves inward (`ceq-varvar50` 1.53 s to 0.18 s, `ceq-once50` 1.31 s to 0.19 s, `cstr-once50` 2.67 s
to 1.18 s). Elsewhere much of the gain is the log's reading: the floors take 0.77 of the time.
No formula is more than 1.03x slower.

`verimon/old` does not finish 29 formulas, which `verimon` runs: the 22 of `letrec` (its parser
has no LETREC; 0.01 to 2.2 s, `lr-cosucc-c100` the longest), `arel-always` and `atrig-hist`
(not monitorable then; 0.25 s each), and `arel-20`, `arel-lb`, `arel-neg`, `arel-alpha` and
`frzrw-large` (timeouts; 0.41 to 0.90 s). `arel-5` and `arel-b5` take it 4.0 s at best and timed
out in two runs and one run of the three.

The peak RSS grows by a nearly constant amount (a median of 7.9 MB), most likely as the binary's
code and static data are larger, so the ratio is largest for the formulas that need little memory
(1.6) and about 1.1 for those with windows of 80 MB or more; in `restrict` it falls to 0.27.

The verdicts differ on `arel-5`, `arel-narrow` and `arel-b5` (all on `base`), only at the last
time point, 5999: `verimon` outputs it, `verimon/old` does not, and all other lines are the same.
At the end of the log, the driver adds a time point with a maximal timestamp, after which the
release's interval [1,5] (or [1,10]) after 5999 is known to contain no time point; so the
release holds at 5999 and the verdict is that of the conjunct (`A(x,y)` or `B(x,y)` at 5999).
VeriMon 2.0's bounded encoding of a release (`release_safe_bounded`) contains a NEXT and an
UNTIL that need a time point after the added one, so it does not output 5999. With
`-nonewlastts` the outputs of `verimon/old` are a prefix of those of `verimon` (to 5988 instead
of 5993 on `arel-5`, 5978 instead of 5987 on `arel-narrow`, the same on `arel-b5`).

### Against the version before

Between d7add86 and the current code, the rewriter restricts the right operand of a Since or
Until by the left one (and, with 0 in the interval, by the outer conjunct only at distance 0) instead
of freezing the outer conjunct into it, freezes only where that is needed, and shares the right
operands of releases below every operator. The formulas with these shapes gain: `restrict` takes 0.20
of the time (`rst-since1-o` 2.89 s to 0.20 s) and 0.29 of the memory (at most 23 MB, up to 170 MB
before), `frz-relnest` 0.47, `frzrw-ors` 0.65 and `frzrw-negs` 0.68 of the time. The other 336
formulas are nearly unchanged, at a geometric mean of 1.01 and at most 1.06. In a single run, noise puts
up to 50 formulas above 1.1x and 71 below 0.9x; three more interleaved runs of the 55 formulas
that were above 1.1x in one of the first two gave at most 1.03x. The peak RSS grows by more than
10% only for `lr-tc3-c100` (182 MB to 211 MB; with `-no_rw` both need the larger amount, so the
rewriter no longer happens to improve it). All verdicts are the same.

### VeriMon 2.0 against MonPoly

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
