# Performance suite

357 hand-picked formulas in 37 groups, each there for a stated reason (`suite.txt`, one
annotated line per formula), run on synthetic logs under VeriMon (`verimon`) and, for
comparison, under an installed [MonPoly](https://bitbucket.org/jshs/monpoly), with a 5-second
timeout per run and the best of three repetitions.

```
python3 gen_logs.py                          # 22 synthetic logs (about 50 MB), a few seconds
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
The `cyclic` group joins operands whose shared columns form a cycle, a triangle and a cycle of
four: over the small tables of `base` and `dom50`, and over a graph of 2000 edges between 400
nodes at each of 20 time points, uniform (`uni2000`) or skewed (`skew2000`, node i with weight
1/(i+1)). The cycle of four over `skew2000` is left out, as it takes more than 5 s (the two older versions end with a stack overflow). Its last two
entries stand in a bad order: a cross product of the first two operands (`order-cross`), and two
windows before the small table that restricts them (`order-window`).
The `cstr` group conjoins a comparison to ONCE, SINCE and UNTIL whose right operand binds the
comparison's variables; VeriMon's preparation moves the comparison into the right operand
(`cstr-once50-in` writes it there by hand, as a control).
The `ceq` group conjoins an equality to windows, predicates and multiway conjunctions; the
preparation also moves it into the predicates, where a constant instantiates the argument, so
that the window keeps only the matching tuples (`ceq-once50-in` writes it there by hand).

## Results

`report.md` and `ratios.svg` compare the current VeriMon (the code of ad62602, `verimon`) with the
VeriMon 2.0 of the earlier MonPoly comparison below (`verimon/old`, built from the `src/` of
ce782c1, the commit that recorded that comparison, with its `-mem` changed to print `VmHWM` as
the current one does instead of `VmPeak`); `report.md` also has the version before the planned
joins (ffd0bce, `verimon/main`). All 357 formulas ran with 3 repetitions, a 5-second timeout and
2 GB of address space, and the three interleaved, on a 4-core machine (`--systems
verimon/old,verimon,verimon/main --bins old=PATH,main=PATH`, with a budget that no run reached).
The suite ran four times: three times with 2 workers and the systems in different orders (1109 s,
1079 s and 1117 s of wall time), where the machine was noisy, and once with one worker (1812 s),
which gives much steadier times. The CPU and wall times are the best of the twelve repetitions.

| | verimon / verimon/old | verimon / verimon/main |
|---|---|---|
| formulas both finish | 328 | 357 |
| CPU time: geometric mean | 0.78 | 0.96 |
| the same in each of the four runs | 0.78, 0.78, 0.79, 0.78 | 0.96, 0.96, 0.97, 0.96 |
| the same without the `cyclic` group | 0.79 | 0.98 |
| CPU time: median | 0.86 | 0.98 |
| CPU time: more than 1.1x faster / slower | 229 / 0 | 20 / 3 |
| largest ratio | 1.08 (`tri-base`) | 1.22 (`tri-base`) |
| wall time: geometric mean | 0.78 | 0.96 |
| floors (reading the log, the 37 floors over 0.05 s) | 0.76 (0.63 to 0.87) | 0.97 (0.92 to 0.99) |
| net CPU time (formulas with at least 0.05 s for both) | 0.82 (246) | 0.97 (261) |
| peak RSS: geometric mean | 1.43 (median +8.3 MB) | 1.02 (median +0.6 MB) |
| timeouts (5 s) | 5 of `verimon/old` in every run, none of `verimon` | none |
| verdict disagreements | 3, at the last time point only (below) | none |

Per group, the geometric mean of the CPU-time ratio verimon / verimon/old over the formulas both
finish, its extremes, that of the peak RSS, and that of the CPU-time ratio verimon / verimon/main
(over all of the group's formulas):

| group | both finish | CPU | smallest | largest | RSS | CPU against `verimon/main` |
|---|---|---|---|---|---|---|
| join | 9 | 0.82 | join-self3 0.73 | join-chain4 0.89 | 1.64 | 0.97 |
| join_scale | 5 | 0.86 | join-dom1000 0.83 | join-rate10 0.91 | 1.62 | 0.98 |
| cyclic | 8 | 0.47 | order-cross 0.10 | tri-base 1.08 | 1.17 | 0.48 |
| andnot | 8 | 0.84 | andnot-one 0.79 | andnot-swap 0.87 | 1.65 | 0.98 |
| rel | 8 | 0.79 | rel-const 0.76 | rel-assign2 0.85 | 1.60 | 0.98 |
| or_exists | 6 | 0.83 | exists-one 0.81 | exists-guard 0.85 | 1.62 | 0.99 |
| prevnext | 8 | 0.79 | next-unary 0.67 | prev-join3 0.84 | 1.63 | 0.99 |
| once | 16 | 0.89 | once-raw0 0.69 | once-first500 0.99 | 1.41 | 0.97 |
| once_exists | 5 | 0.87 | onceex-not50 0.85 | onceex-5 0.88 | 1.57 | 0.99 |
| once_scale | 4 | 0.94 | once-dom1000 0.92 | once-dom50 0.96 | 1.57 | 0.99 |
| since | 13 | 0.91 | since-inf 0.85 | since-nu50 0.96 | 1.45 | 0.98 |
| eventually | 8 | 0.90 | ev-raw5 0.73 | ev-g500 0.98 | 1.45 | 0.97 |
| until | 6 | 0.89 | until-bb50 0.82 | until-nu20 0.99 | 1.50 | 0.98 |
| burst | 9 | 0.91 | burst-p2 0.82 | burst-n10 1.03 | 1.40 | 0.98 |
| nested | 11 | 0.90 | nest-oo500 0.74 | nest-pastfut 0.97 | 1.56 | 0.92 |
| agg | 8 | 0.83 | agg-nogroup 0.75 | agg-med 0.87 | 1.65 | 0.98 |
| agg_once | 22 | 0.88 | aggonce-c5 0.69 | aggonce-min50 1.00 | 1.53 | 0.98 |
| agg_fut | 5 | 0.91 | aggguard-cnt 0.87 | aggev-cnt5 0.93 | 1.61 | 0.97 |
| let | 4 | 0.85 | let-once 0.82 | let-neg 0.87 | 1.63 | 1.00 |
| wide | 8 | 0.81 | wide-until 0.75 | wide-oncejoin 0.89 | 1.59 | 0.99 |
| long | 12 | 0.90 | long-cnt10000 0.73 | long-ev1000 1.01 | 1.42 | 1.00 |
| policy | 10 | 0.88 | pol-p2 0.80 | pol-unmatched 0.98 | 1.53 | 0.97 |
| match | 11 | 0.82 | match-pcnt 0.67 | match-palt 0.87 | 1.58 | 0.98 |
| andtrigger | 5 of 6 | 0.87 | atrig-50 0.83 | atrig-lb 0.94 | 1.48 | 0.98 |
| andrelease | 3 of 8 | 0.11 | arel-b5 0.08 | arel-narrow 0.19 | 1.33 | 0.98 |
| frz | 30 | 0.91 | frz-relnest 0.45 | frz-until 1.07 | 1.53 | 0.96 |
| frz_rw | 10 of 11 | 0.76 | frzrw-ors 0.57 | frzrw-oncelb 0.93 | 1.13 | 0.99 |
| restrict | 9 | 0.19 | rst-since1-o 0.07 | rst-since0-d 0.73 | 0.28 | 1.00 |
| past_inf | 5 | 0.89 | inf-prev 0.83 | inf-agg 0.94 | 1.20 | 0.98 |
| derived | 6 | 0.84 | der-true 0.80 | der-guardhist 0.90 | 1.63 | 1.00 |
| terms | 10 | 0.82 | term-modfilt 0.76 | term-i2f 0.85 | 1.60 | 0.99 |
| agg_more | 10 | 0.88 | agg-empty 0.76 | agg-nested 0.94 | 1.59 | 0.98 |
| vm_only | 16 | 0.80 | der-hist20 0.64 | rel-neg 0.87 | 1.58 | 0.98 |
| probe | 7 | 0.93 | probe-ev50-c 0.86 | probe-once-c 0.97 | 1.30 | 0.95 |
| letrec | 0 of 22 | - | - | - | - | 0.98 |
| cstr | 6 | 0.64 | cstr-once50 0.41 | cstr-once50-in 0.90 | 1.42 | 0.96 |
| ceq | 7 | 0.32 | ceq-varvar50 0.12 | ceq-once50-in 0.75 | 1.47 | 0.99 |

### Against VeriMon 2.0

The largest gains are in `andrelease` (`arel-b5` 4.13 s to 0.34 s, `arel-5` 4.30 s to 0.38 s,
`arel-narrow` 2.14 s to 0.42 s), where VeriMon 2.0 evaluated the release by its bounded encoding,
in `restrict` (`rst-since1-o` 3.01 s to 0.21 s), where the left operand of a Since or Until
restricts the right one, in `ceq` and `cstr`, whose equalities and comparisons the preparation
moves inward (`ceq-varvar50` 1.53 s to 0.18 s, `ceq-once50` 1.34 s to 0.18 s, `cstr-once50` 2.74 s
to 1.12 s), and in `cyclic` (`order-cross` 0.53 s to 0.05 s, `tri-skew` 1.07 s to 0.27 s).
Elsewhere much of the gain is the log's reading: the floors take 0.76 of the time. No formula is
more than 1.08x slower.

`verimon/old` does not finish 29 formulas, which `verimon` runs: the 22 of `letrec` (its parser
has no LETREC; 0.01 to 2.2 s, `lr-cosucc-c100` the longest), `arel-always` and `atrig-hist`
(not monitorable then; 0.26 and 0.25 s), and `arel-20`, `arel-lb`, `arel-neg`, `arel-alpha` and
`frzrw-large` (timeouts; 0.40 to 0.88 s). `arel-5` and `arel-b5` take it more than 4 s at best;
they timed out in the three runs with 2 workers and finished in the one with a single worker.

The peak RSS grows by a nearly constant amount (a median of 8.3 MB), most likely as the binary's
code and static data are larger, so the ratio is largest for the formulas that need little memory
(1.6) and about 1.1 for those with windows of 80 MB or more; in `restrict` it falls to 0.28.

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

Between ffd0bce and the current code, a conjunction is joined in an order planned from its
operands' columns and sizes, operands that close a cycle are joined in one step, the functions
that build tables and queues are tail-recursive, and corner cases of the arithmetic and of LET are
corrected. The `cyclic` group takes 0.48 of the time: a bad order no longer matters (`order-cross`
0.58 s to 0.05 s, `order-window` 0.48 s to 0.09 s), and the cycles over 2000 edges gain more the
larger the pairwise joins are (`tri-uni` 0.74, `cyc4-uni` 0.52, `tri-skew` 0.24; the last two need
0.55 of the memory).

Three formulas are more than 1.1x slower, all of them cycles over small tables: `tri-base` (1.22,
0.35 s to 0.43 s), `tri-dom50` (1.21) and `cyc4-dom50` (1.13). With 40 tuples per operand, a
pairwise join has no more tuples than its operands, so there is nothing to gain; most likely the
extra time is that of the step that closes the cycle, which compares the sizes of its two operands
and indexes both at every time point. Without the floor, the time of the operators grows by a factor of 1.3 to 1.9.

The 349 formulas outside the group are at a geometric mean of 0.98. In a single run with 2 workers, noise puts
up to 55 of the 357 formulas above 1.1x and 74 below 0.9x. The 122 formulas that were above 1.1x
in one of these runs ran three more times with one worker (nine repetitions): the same three
stayed there (1.22, 1.19, 1.13), and the others were at most 1.07x (`lr-reach1-gchain`). The peak
RSS grows by more than 10% only for `lr-reach2-grow` (33 MB to 39 MB). All verdicts are the same.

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
