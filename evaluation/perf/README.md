# Performance suite

395 hand-picked formulas in 38 groups, each there for a stated reason (`suite.txt`, one
annotated line per formula), run on synthetic logs under VeriMon (`verimon`) and, for
comparison, under an installed [MonPoly](https://bitbucket.org/jshs/monpoly), with a 5-second
timeout per run and the best of three repetitions.

```
python3 gen_logs.py                          # 29 synthetic logs (about 63 MB), a few seconds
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
one binary can be compared under different flags in one interleaved run, e.g. the default against
the run without indices:

```
python3 run_suite.py --systems 'verimon,verimon:-index none'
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
The `state` group joins a window with the few events of a time point, as policies do that keep a
state (the open deals, the current members) and check each event against it. The window is large and
changes slowly (log `slow`: 10 of 10 000 tuples per time point), is small and changes fast (`fast`:
300 of 1500) or lies in between (`mid`: 100 of 4000); its values are spread over 10 000, so an event
matches a tuple or two. The window is joined directly, or its tuples reach the join through a LET
with one or two uses (in the order of its parameters or in another one), an OR, a PREVIOUS, a
comparison, an assignment, an EXISTS (also negated, or of a comparison), an anti-join or another
join, or it is a state that a LETPAST keeps. Some formulas join two or three windows with each
other, and in two (`state-alt-idle`, `state-idle-key`) no event probes the window. In the
`state-alt`, `state-jitter` and `state-sat` formulas the number of entering tuples varies: 400 at
every second time point (`alt`, and `altidle` without events that probe the window), 20 or 40 at
random (`jitter`), or 300 that nearly all are in the window already (`satur`).

## Results

`report.md` and `ratios.svg` compare the current VeriMon (the code of c34f496, `verimon`) with the
VeriMon 2.0 of the earlier MonPoly comparison below (`verimon/old`, built from the `src/` of
ce782c1, the commit that recorded that comparison, with its `-mem` changed to print `VmHWM` as
the current one does instead of `VmPeak`). `report.md` also has three versions in between: ffd0bce
(`verimon/main`), before the planned joins; 6754279 (`verimon/prev`), with the planned joins and
before the indices of bounded windows; and 9d6f8b1 (`verimon/ix`), with those indices, but whose
windows forgot them when as many tuples had entered as the window held, also when none left. All 395
formulas ran with 3 repetitions, a 5-second timeout and 2 GB of address space, one worker and nothing
else running, on a 4-core machine, in two runs: `--jobs 1 --systems verimon/old,verimon,verimon/main
--bins old=PATH,main=PATH` (2360 s of wall time) and the same for `verimon/prev,verimon/ix,verimon`
(2092 s). The 10 formulas that were more than 1.05x slower than one of the versions in between, and
four of the `probe` group, then ran another 15 times under all five. The times are the best of all
repetitions, always of the runs that have both systems.

| | verimon / verimon/old | verimon / verimon/main | verimon / verimon/prev | verimon / verimon/ix |
|---|---|---|---|---|
| formulas both finish | 365 | 394 | 394 | 395 |
| CPU time: geometric mean | 0.68 | 0.83 | 0.88 | 0.98 |
| the same without the `state` group | 0.77 | 0.95 | 0.99 | 0.99 |
| the same without `state` and `cyclic` | 0.79 | 0.97 | 0.99 | 0.99 |
| CPU time: median | 0.86 | 0.98 | 0.99 | 1.00 |
| CPU time: more than 1.1x faster / slower | 255 / 0 | 49 / 0 | 33 / 0 | 17 / 0 |
| largest ratio | 1.04 (`state-alt-idle`) | 1.07 (`pol-sincefutb`) | 1.08 (`state-alt-idle`) | 1.04 (`frz-len250`) |
| wall time: geometric mean | 0.68 | 0.83 | 0.88 | 0.99 |
| floors (reading the log, the 50 floors over 0.05 s) | 0.78 (0.64 to 0.91) | 0.97 (0.90 to 1.04) | 0.99 (0.91 to 1.03) | 0.98 (0.94 to 1.02) |
| net CPU time (formulas with at least 0.05 s for both) | 0.68 (285) | 0.79 (302) | 0.84 (298) | 0.99 (300) |
| peak RSS: geometric mean | 1.43 (median +8.4 MB) | 1.02 (median +0.7 MB) | 1.01 (median +0.4 MB) | 1.00 (median 0.0 MB) |
| timeouts (5 s), none of `verimon` | 6 | 1 | 1 | none |
| verdict disagreements | 3, at the last time point only (below) | none | none | none |

Per group, the geometric mean of the CPU-time ratio verimon / verimon/old over the formulas both
finish, its extremes, that of the peak RSS, and those of the CPU-time ratios against the versions in
between (over the formulas both finish, which is all but `state-idle-key` for the first two):

| group | both finish | CPU | smallest | largest | RSS | CPU against `verimon/main` | against `verimon/prev` | against `verimon/ix` |
|---|---|---|---|---|---|---|---|---|
| join | 9 | 0.81 | join-self3 0.72 | join-chain4 0.85 | 1.65 | 0.96 | 0.99 | 0.99 |
| join_scale | 5 | 0.85 | join-dom1000 0.82 | join-rate10 0.87 | 1.63 | 0.97 | 1.00 | 0.99 |
| cyclic | 8 | 0.44 | order-cross 0.10 | cyc4-dom50 0.92 | 1.18 | 0.45 | 0.94 | 1.01 |
| andnot | 8 | 0.84 | andnot-one 0.78 | andnot-dom50 0.86 | 1.66 | 0.98 | 0.99 | 0.99 |
| rel | 8 | 0.79 | rel-two 0.75 | rel-assign2 0.84 | 1.61 | 0.97 | 1.00 | 1.00 |
| or_exists | 6 | 0.84 | exists-one 0.82 | exists-guard 0.86 | 1.64 | 0.98 | 0.99 | 0.99 |
| prevnext | 8 | 0.79 | next-unary 0.67 | next-burst 0.84 | 1.64 | 0.98 | 0.99 | 0.99 |
| once | 16 | 0.89 | once-raw0 0.71 | once-g500 1.00 | 1.42 | 0.97 | 1.00 | 1.00 |
| once_exists | 5 | 0.87 | onceex-not50 0.85 | onceex-5 0.88 | 1.60 | 0.98 | 1.00 | 1.00 |
| once_scale | 4 | 0.94 | once-dom1000 0.92 | once-dom50 0.95 | 1.58 | 0.98 | 0.99 | 1.00 |
| since | 13 | 0.90 | since-inf 0.84 | since-nu50 0.98 | 1.46 | 0.98 | 0.99 | 0.99 |
| eventually | 8 | 0.91 | ev-raw5 0.74 | ev-n500 0.99 | 1.47 | 0.98 | 0.99 | 0.99 |
| until | 6 | 0.89 | until-bb50 0.86 | until-nu20 0.97 | 1.52 | 0.98 | 0.99 | 0.99 |
| burst | 9 | 0.92 | burst-p2 0.82 | burst-n10 1.01 | 1.39 | 0.98 | 1.00 | 1.00 |
| nested | 11 | 0.85 | nest-oo500 0.42 | nest-pastfut 0.98 | 1.57 | 0.87 | 0.94 | 1.00 |
| agg | 8 | 0.83 | agg-nogroup 0.76 | agg-avg 0.87 | 1.65 | 0.98 | 1.00 | 1.00 |
| agg_once | 22 | 0.88 | aggonce-c5 0.70 | aggonce-max50 0.96 | 1.54 | 0.99 | 1.01 | 1.00 |
| agg_fut | 5 | 0.91 | aggguard-sum 0.89 | aggev-cnt5 0.94 | 1.62 | 0.98 | 1.00 | 1.00 |
| let | 4 | 0.84 | let-once 0.82 | let-nested 0.86 | 1.64 | 0.98 | 0.98 | 0.99 |
| wide | 8 | 0.81 | wide-since 0.74 | wide-oncejoin 0.88 | 1.59 | 0.98 | 1.00 | 0.99 |
| long | 12 | 0.90 | long-cnt100 0.75 | long-ev1000 0.96 | 1.43 | 0.99 | 1.00 | 1.00 |
| policy | 10 | 0.90 | pol-let 0.83 | pol-sincefut 0.99 | 1.52 | 0.98 | 1.00 | 1.00 |
| match | 11 | 0.81 | match-pcnt 0.67 | match-falt 0.88 | 1.60 | 0.97 | 0.99 | 0.99 |
| andtrigger | 5 of 6 | 0.87 | atrig-5 0.85 | atrig-lb 0.91 | 1.49 | 0.98 | 1.00 | 0.99 |
| andrelease | 3 of 8 | 0.11 | arel-b5 0.08 | arel-narrow 0.20 | 1.33 | 0.97 | 1.00 | 1.00 |
| frz | 30 | 0.90 | frz-relnest 0.45 | frz-nested 1.00 | 1.53 | 0.95 | 0.99 | 0.99 |
| frz_rw | 10 of 11 | 0.76 | frzrw-ors 0.55 | frzrw-oncelb 0.94 | 1.14 | 0.99 | 0.99 | 0.99 |
| restrict | 9 | 0.19 | rst-since1-o 0.07 | rst-since0-d 0.73 | 0.28 | 0.98 | 0.98 | 1.00 |
| past_inf | 5 | 0.88 | inf-prev 0.82 | inf-agg 0.93 | 1.20 | 0.97 | 0.99 | 0.99 |
| derived | 6 | 0.83 | der-true 0.79 | der-guardhist 0.89 | 1.63 | 0.98 | 0.98 | 0.99 |
| terms | 10 | 0.82 | term-modfilt 0.77 | term-i2f 0.86 | 1.60 | 0.99 | 0.99 | 0.99 |
| agg_more | 10 | 0.89 | agg-empty 0.75 | agg-avgev 0.95 | 1.60 | 0.98 | 1.01 | 1.01 |
| vm_only | 16 | 0.80 | der-hist20 0.65 | lp-once 0.86 | 1.58 | 0.97 | 1.00 | 1.00 |
| probe | 7 | 0.93 | probe-once50-c 0.87 | probe-since-c 0.98 | 1.30 | 0.95 | 1.00 | 0.93 |
| letrec | 0 of 22 | - | - | - | - | 0.92 | 0.92 | 1.00 |
| cstr | 6 | 0.64 | cstr-once50 0.41 | cstr-once50-in 0.89 | 1.43 | 0.95 | 0.99 | 0.99 |
| ceq | 7 | 0.31 | ceq-varvar50 0.12 | ceq-once50-in 0.75 | 1.47 | 0.98 | 0.99 | 0.99 |
| state | 37 of 38 | 0.22 | state-letpast 0.03 | state-alt-idle 1.04 | 1.35 | 0.22 | 0.27 | 0.90 |

### Against VeriMon 2.0

The largest gains are in `state` (`state-letpast` 2.75 s to 0.09 s, `state-fraud` 2.10 s to 0.12 s),
where a window that changes slowly keeps indices, in `andrelease` (`arel-b5` 4.41 s to 0.36 s,
`arel-5` 4.46 s to 0.40 s, `arel-narrow` 2.27 s to 0.45 s), where VeriMon 2.0 evaluated the release
by its bounded encoding, in `restrict` (`rst-since1-o` 3.28 s to 0.22 s), where the left operand of a
Since or Until restricts the right one, in `ceq` and `cstr`, whose equalities and comparisons the
preparation moves inward (`ceq-varvar50` 1.71 s to 0.20 s, `ceq-once50` 1.46 s to 0.20 s,
`cstr-once50` 2.95 s to 1.20 s), and in `cyclic` (`order-cross` 0.62 s to 0.06 s, `tri-skew` 1.28 s
to 0.31 s). Elsewhere much of the gain is the log's reading: the floors take 0.78 of the time. No
formula is more than 1.04x slower.

`verimon/old` does not finish 30 formulas, which `verimon` runs: the 22 of `letrec` (its parser
has no LETREC; 0.01 to 2.4 s, `lr-cosucc-c100` the longest), `arel-always` and `atrig-hist`
(not monitorable then; 0.29 and 0.27 s), and `arel-20`, `arel-lb`, `arel-neg`, `arel-alpha`,
`frzrw-large` and `state-idle-key` (timeouts; 0.14 to 0.95 s).

The peak RSS grows by a nearly constant amount (a median of 8.4 MB, at most 17 MB), most likely as
the binary's code and static data are larger, so the ratio is largest for the formulas that need
little memory (1.6, up to 1.80 for `state-ex-sel`, 18 MB to 33 MB) and small for those with large
windows; in `restrict` it falls to 0.28.

The verdicts differ on `arel-5`, `arel-narrow` and `arel-b5` (all on `base`), only at the last
time point, 5999: `verimon` outputs it, `verimon/old` does not, and all other lines are the same.
At the end of the log, the driver adds a time point with a maximal timestamp, after which the
release's interval [1,5] (or [1,10]) after 5999 is known to contain no time point; so the
release holds at 5999 and the verdict is that of the conjunct (`A(x,y)` or `B(x,y)` at 5999).
VeriMon 2.0's bounded encoding of a release (`release_safe_bounded`) contains a NEXT and an
UNTIL that need a time point after the added one, so it does not output 5999. With
`-nonewlastts` the outputs of `verimon/old` are a prefix of those of `verimon` (to 5988 instead
of 5993 on `arel-5`, 5978 instead of 5987 on `arel-narrow`, the same on `arel-b5`).

### Against the versions in between

Against 9d6f8b1, a window forgets its indices only when as many tuples have left as it held, and has
them from the start. So the windows of unbounded intervals, which that version began to index after
128 time points at the earliest, always have them, and the bounded ones have them while they fill:
`probe-since-c` takes 0.85 of the time, `probe-once-b`, `probe-let-c`, `probe-once-c` and
`frz-onceinf` 0.88 to 0.90, `state-ex`, `state-notex`, `state-ex-sel`, `state-idle-key` and
`state-assign` 0.59 to 0.68. None is more than 1.04x slower. `state-alt-idle` (1.03), whose window
no event probes, pays for the indices of its first time points.

Against 6754279, a window that changes slowly keeps indices whatever its interval, the requests for
them pass through LET, LETPAST, OR, PREVIOUS, comparisons, anti-joins and projections, and a
conjunction of small tables is joined pairwise. The `state` group takes 0.27 of the time: the
formulas on slowly changing windows and `state-letpast-m` 0.04 to 0.68, the others (windows that
change faster, in bursts, or hardly at all but with many events, or that no event probes) 0.91 to
1.08. `state-idle-key` takes 0.15 s; the three older versions need 6 to 7 s of CPU time and time out
(without a timeout, all give no output, as the current one). Other gains are `nest-oo500` (0.56),
`lr-reach1-gchain` and `lr-reach1-let` (0.64), `lr-reach1-c4000` (0.70) and `frz-once100` (0.74). The
cycles over small tables, which the planned joins had made slower, take 0.83 to 0.89 of the time,
1.01 to 1.02 of that of ffd0bce. The groups outside `state`, `cyclic`, `nested` and `letrec` are at
0.98 to 1.01. The largest ratios are 1.08, of `state-alt-idle` (0.04 s) and of `pol-sincefutb`
(0.10 s), which executes 0.1% more instructions than before, so that its difference is probably one of
the code's layout. The four formulas of the `probe` group that 9d6f8b1 had made 1.1x to 1.2x slower
are at 0.99 to 1.01.

The peak RSS grows by more than 10% against `verimon/prev` for `state-three` (27 MB to 34 MB),
`state-tri`, `state-semi` and `state-two`, and falls most for `state-letpast` (45 MB to 29 MB). All
verdicts are the same.

Against ffd0bce, the planned joins also count: the `cyclic` group takes 0.45 of the time
(`order-cross` 0.68 s to 0.06 s, `order-window` 0.57 s to 0.12 s, `tri-skew` 1.36 s to 0.31 s).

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
