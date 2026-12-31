# Performance suite

415 hand-picked formulas in 39 groups, each there for a stated reason (`suite.txt`, one
annotated line per formula), run on synthetic logs under VeriMon (`verimon`) and, for
comparison, under an installed [MonPoly](https://bitbucket.org/jshs/monpoly), with a 5-second
timeout per run and the best of three repetitions.

```
python3 gen_logs.py                          # 30 synthetic logs (about 63 MB), a few seconds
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
other, and in two (`state-alt-idle`, `state-idle-key`) no event probes the window. In
`state-orwins`, `state-negwins` and `state-ornest`, the LET is an OR or AND NOT of two large windows,
or nested ones, and in `state-orwhole` an aggregation reads such an OR as a whole. In the
`state-alt`, `state-jitter` and `state-sat` formulas the number of entering tuples varies: 400 at
every second time point (`alt`, and `altidle` without events that probe the window), 20 or 40 at
random (`jitter`), or 300 that nearly all are in the window already (`satur`).
The `aggstate` group aggregates such a window, or an OR or AND NOT of two, and joins the result with
the few events of a time point, as policies do that check a count or a sum per user. On the log
`slow`, there are thousands of groups; on `fewb`, there are four big ones. The window has a name, so
that the aggregation is over a table (`agg-cntlet`), or none, so that it is computed with the window
(`agg-cntonce`), or it is the left operand of an AND NOT that removes few tuples (`agg-cntand`,
`agg-few`, `agg-few-many`), many (`agg-antimany`), or few by a large right operand (`agg-few-big`).
In others, computing single groups would not pay: a large table looks up nearly all (`agg-big`), six
uses do (`agg-uses`), or they test the result for tuples (`agg-tests`); the values are floats, whose
average is computed anew for each group that changes (`agg-avguses`); or the windows change fast (`agg-fastlet`, `agg-fastor`).

## Results

The comparison with MonPoly (at the end) is of the current version. The others are of the version
before it, which did not yet inline definitions that are used once, replay the window at the top of a
freeze from its tables, join the conjuncts that are known early on their own, nor build the index of a
join from its sorted tuples; `verimon` stands for that version in the tables up to there.

`report.md` and `ratios.svg` compare VeriMon (`verimon`) with the first VeriMon 2.0
(`verimon/old`, built from the `src/` of 445dd17, with its `-mem` changed to print `VmHWM` as the
current one does instead of `VmPeak`). The tables below also have the version before the general
Since kept its state in hash tries and the aggregations of floats were maintained
(`verimon/prev`). All 415 formulas ran with 3 repetitions, a 5-second timeout and 4 GB of address space, one worker and nothing else running, on a
4-core machine: twice against `verimon/prev` and MonPoly (`--jobs 1 --systems
verimon/prev,verimon,monpoly --bins prev=PATH --monpoly PATH`, 2349 s of wall time, and the same with
the systems in the reverse order, 2387 s), and once against `verimon/old` (1677 s). The 24 formulas that
were more than 1.05x slower than `verimon/prev` ran another 12 times, in changing order. The times are
the best of all repetitions, and each comparison only uses runs that contain both systems. The
machine's speed varies by 15% to 25% from minute to minute, so that single ratios within that range
say little about two versions that are close to each other.

| | verimon / verimon/old | verimon / verimon/prev |
|---|---|---|
| formulas both finish | 379 | 415 |
| CPU time: geometric mean | 0.58 | 0.99 |
| the same without the `state` group | 0.68 | 0.99 |
| the same without `state` and `aggstate` | 0.69 | 1.00 |
| CPU time: median | 0.74 | 0.99 |
| CPU time: more than 1.1x faster / slower | 354 / 1 | 6 / 6 |
| largest ratio | 1.11 (`frz-sincelag30`) | 1.21 (`long-since100`) |
| wall time: geometric mean | 0.58 | 0.99 |
| floors over 0.05 s (reading the log; their number last) | 0.69 (0.54 to 0.85; 49) | 0.99 (0.94 to 1.03; 46) |
| net CPU time (formulas with at least 0.05 s for both) | 0.58 (298) | 0.99 (322) |
| peak RSS: geometric mean | 1.99 (median +18.2 MB) | 0.99 (median -0.4 MB) |
| timeouts (5 s), none of `verimon` | 12 | 0 |
| verdict disagreements | 3, at the last time point only (below) | none |

Per group, the geometric mean of the CPU-time ratio over the formulas both finish, its extremes, and
the geometric mean of the ratio of the peak RSS, against `verimon/old` and then against
`verimon/prev`:

| group | both finish | CPU / old | smallest | largest | RSS / old | CPU / prev | smallest | largest | RSS / prev |
|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 0.72 | join-chain3 0.65 | join-chain4 0.76 | 2.39 | 1.00 | join-swap 0.97 | join-star 1.02 | 0.98 |
| join_scale | 5 | 0.77 | join-dom1000 0.74 | join-rate10 0.86 | 2.37 | 0.99 | join-dom50 0.98 | join-rate10 1.03 | 0.98 |
| cyclic | 8 | 0.40 | order-cross 0.09 | cyc4-dom50 0.82 | 1.67 | 0.99 | order-window 0.94 | cyc4-uni 1.00 | 0.99 |
| andnot | 8 | 0.74 | andnot-one 0.69 | andnot-chain 0.78 | 2.40 | 0.98 | andnot-swap 0.96 | andnot-chain 1.00 | 0.99 |
| rel | 8 | 0.71 | rel-eq 0.67 | rel-assign2 0.77 | 2.34 | 1.00 | rel-assign 0.98 | rel-const 1.01 | 0.99 |
| or_exists | 6 | 0.75 | or-filtered 0.73 | exists-guard 0.77 | 2.38 | 0.98 | exists-one 0.96 | exists-join 0.98 | 0.99 |
| prevnext | 8 | 0.70 | next-unary 0.62 | prev-join 0.73 | 2.38 | 1.00 | prev-first 0.97 | prev-burst 1.01 | 0.98 |
| once | 16 | 0.73 | once-raw20 0.66 | once-g2000 0.81 | 1.89 | 1.00 | once-g5 0.97 | once-first500 1.03 | 0.99 |
| once_exists | 5 | 0.68 | onceex-not50 0.67 | onceex-5 0.71 | 2.32 | 0.99 | onceex-20 0.97 | onceex-50 1.00 | 0.99 |
| once_scale | 4 | 0.74 | once-dom50 0.70 | once-rate10 0.81 | 2.27 | 1.00 | once-dom50 1.00 | once-rate10 1.01 | 0.99 |
| since | 13 | 0.85 | since-nu5 0.77 | since-u500 0.93 | 2.01 | 1.02 | since-nu5 0.88 | since-u5 1.12 | 0.99 |
| eventually | 8 | 0.72 | ev-raw5 0.67 | ev-n1 0.79 | 2.03 | 1.00 | ev-g1 0.98 | ev-n500 1.01 | 0.99 |
| until | 6 | 0.79 | until-u5 0.75 | until-nu20 0.83 | 2.16 | 1.00 | until-bb5 0.99 | until-nu20 1.01 | 0.99 |
| burst | 9 | 0.77 | burst-p3 0.72 | burst-uu5 0.83 | 1.96 | 0.99 | burst-n2 0.98 | burst-once5 1.02 | 0.99 |
| nested | 11 | 0.73 | nest-oo500 0.37 | nest-notsince 0.87 | 2.24 | 1.00 | nest-so 0.89 | nest-notsince 1.10 | 0.99 |
| agg | 8 | 0.76 | agg-nogroup 0.69 | agg-avg 0.81 | 2.36 | 1.00 | agg-min 0.97 | agg-med 1.03 | 0.99 |
| agg_once | 22 | 0.81 | aggonce-c50 0.64 | aggonce-avg50 0.92 | 2.17 | 1.00 | aggonce-cnt5 0.97 | aggonce-c50 1.04 | 0.99 |
| agg_fut | 5 | 0.82 | aggguard-cnt 0.74 | aggev-sum20 0.87 | 2.33 | 0.99 | aggguard-not 0.98 | aggguard-cnt 1.01 | 0.98 |
| let | 4 | 0.75 | let-once 0.69 | let-nested 0.78 | 2.40 | 0.98 | let-neg 0.97 | let-nested 0.99 | 0.99 |
| wide | 8 | 0.70 | wide-until 0.66 | wide-oncejoin 0.78 | 2.27 | 1.01 | wide-until 0.94 | wide-since 1.08 | 0.99 |
| long | 12 | 0.77 | long-cnt100 0.71 | long-since100 0.93 | 1.94 | 1.01 | long-ev1000 0.97 | long-since100 1.21 | 0.99 |
| policy | 10 | 0.76 | pol-p3 0.67 | pol-sincefutb 0.81 | 2.17 | 0.97 | pol-sincefutb 0.90 | pol-threshold 1.01 | 0.99 |
| match | 11 | 0.72 | match-pcnt 0.63 | match-palt 0.79 | 2.29 | 1.00 | match-fburst 0.98 | match-p1 1.03 | 0.98 |
| andtrigger | 5 of 6 | 0.75 | atrig-50 0.72 | atrig-inf 0.79 | 2.05 | 1.00 | atrig-hist 0.98 | atrig-inf 1.01 | 0.99 |
| andrelease | 3 of 8 | 0.10 | arel-b5 0.07 | arel-narrow 0.17 | 1.92 | 1.01 | arel-5 0.99 | arel-neg 1.05 | 0.99 |
| frz | 30 | 0.88 | frz-once100 0.46 | frz-sincelag30 1.11 | 2.16 | 1.00 | frz-neglag 0.84 | frz-relnest 1.20 | 0.99 |
| frz_rw | 10 of 11 | 0.69 | frzrw-ors 0.51 | frzrw-oncelb 0.89 | 1.64 | 1.00 | frzrw-large 0.94 | frzrw-oncelb 1.05 | 0.99 |
| restrict | 9 | 0.18 | rst-since1-o 0.07 | rst-since0-d 0.69 | 0.40 | 1.01 | rst-since0-o 0.96 | rst-since0-c 1.10 | 0.99 |
| past_inf | 5 | 0.83 | inf-prev 0.72 | inf-sincelb 0.89 | 1.35 | 1.01 | inf-negsince 0.94 | inf-sincelb 1.10 | 1.00 |
| derived | 6 | 0.75 | der-forall 0.72 | der-guardalw 0.80 | 2.37 | 0.98 | der-guardhist 0.97 | der-implies 0.99 | 0.99 |
| terms | 10 | 0.72 | term-modfilt 0.68 | term-i2f 0.80 | 2.33 | 0.99 | term-mul 0.97 | term-i2f 1.02 | 0.99 |
| agg_more | 10 | 0.80 | agg-float 0.68 | agg-avgonce 0.91 | 2.30 | 0.98 | agg-float 0.84 | agg-empty 1.04 | 0.99 |
| vm_only | 16 | 0.72 | der-hist20 0.59 | lp-once 0.80 | 2.23 | 0.99 | vm-frztrig 0.96 | der-hist20 1.05 | 0.98 |
| probe | 7 | 0.76 | probe-let-c 0.70 | probe-since-c 0.81 | 1.59 | 0.99 | probe-once-c 0.95 | probe-ev50-c 1.01 | 0.99 |
| letrec | 0 of 22 | - | - | - | - | 0.98 | lr-tcl-rand 0.91 | lr-reach1l-c4000 1.04 | 0.99 |
| cstr | 6 | 0.58 | cstr-once50 0.38 | cstr-once50-in 0.81 | 2.07 | 1.01 | cstr-once50 0.97 | cstr-since20 1.10 | 0.99 |
| ceq | 7 | 0.28 | ceq-varvar50 0.10 | ceq-once50-in 0.67 | 2.12 | 1.00 | ceq-since20 0.97 | ceq-twice50 1.03 | 0.99 |
| state | 41 of 42 | 0.15 | state-letpast 0.03 | state-alt-idle 0.86 | 1.73 | 0.99 | state-sel 0.93 | state-negwins 1.05 | 0.99 |
| aggstate | 10 of 16 | 0.35 | agg-cntor 0.04 | agg-few-big 0.96 | 2.02 | 0.85 | agg-avguses 0.08 | agg-three 1.04 | 0.99 |

### Against VeriMon 2.0

The largest gains are in `state` (`state-letpast` 2.87 s to 0.08 s, `state-fraud` 2.12 s to 0.09 s,
`state-negwins` 3.66 s to 0.13 s), where a window that changes slowly keeps indices, in `aggstate`
(`agg-cntor` 2.39 s to 0.11 s, `agg-avguses` 3.47 s to 0.20 s), where a table keeps its aggregations, in `andrelease` (`arel-b5`
4.45 s to 0.31 s), where VeriMon 2.0 evaluated the release by its bounded encoding, in `restrict`,
where the left operand of a Since or Until restricts the right one, in `ceq` and `cstr`, whose
equalities and comparisons the preparation moves inward, and in `cyclic`. Elsewhere much of the gain
is the log's reading: the floors take 0.69 of the time. The largest ratios are 1.11 (`frz-sincelag30`,
0.19 s to 0.21 s) and 1.09 (`frz-now250`, 0.02 s); every other formula is at most 1.08x.

`verimon/old` does not finish 36 formulas, which `verimon` runs: the 22 of `letrec` (its parser has no
LETREC), `arel-always` and `atrig-hist` (not monitorable then), and twelve that time out: `arel-20`,
`arel-lb`, `arel-neg`, `arel-alpha`, `frzrw-large`, `state-idle-key`, `agg-cntlet`, `agg-cntand`,
`agg-antimany`, `agg-medlet`, `agg-three` and `agg-big`.

The peak RSS grows by a nearly constant amount (a median of 18 MB), of which about 10 MB are the
larger nursery (below); so the ratio is largest for the formulas that need little memory and small
for those with large windows; in `restrict` it falls to 0.40.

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

`verimon/prev` kept the state of the general Since in red-black trees, evaluated formulas under a
freeze quantifier without the indices, by an evaluator of its own, and computed the sums and averages
of floats again from all tuples of a group. Both versions finish all 415 formulas, with the same
verdicts and a geometric mean of 0.99. Apart from `agg-avguses` (2.41 s to 0.20 s) and `agg-float`
(0.52 s to 0.43 s), whose floats are now maintained, the two are close to each other: the geometric
means of the groups are 0.97 to 1.02, except for `aggstate` (0.85). Some formulas with a Since whose
left operand is not negated are slower: `long-since100` 1.21 (0.40 s to 0.48 s), `since-u5` 1.12;
those with a negated one are up to 12% faster (`since-nu5` 0.76 s to 0.67 s). Of the others,
`frz-relnest` has the largest ratio, 1.20 (0.60 s to 0.72 s). The peak RSS differs by a median of
-0.4 MB.

What is still read as a whole at every time point is an OR of two large windows whose aggregation is
read as a whole, and the result of an aggregation that is computed with its window: `agg-cntonce`
takes 3.49 s, `agg-cntlet`, the same with a name for the window, 0.18 s.

### Against MonPoly and VeriMon 1

`report_monpoly.md` and `ratios_monpoly.svg` compare the current VeriMon with MonPoly's own
algorithm, and `report_v1.md` and `ratios_v1.svg` an earlier version with VeriMon 1 (`monpoly
-verified`). MonPoly is the `master` branch of its repository (025a1423), built with `dune build
--profile release`; all are compiled by OCaml 4.14.1 without flambda. The times against MonPoly's own
algorithm are from four runs of the suite (1469 s and 1474 s of wall time with the two systems in either
order, 1989 s and 1999 s with the version before it as a third one); the 23 formulas with a ratio above
0.95 after the first two ran another 12 times. The comparison
with VeriMon 1 was not repeated: it is from one run of `verimon/prev` with one worker (2644 s).

| CPU time | verimon / monpoly | verimon/prev / monpoly-verified |
|---|---|---|
| formulas both finish | 351 | 225 |
| geometric mean | 0.47 | 0.16 |
| the same without `state` and `aggstate` | 0.55 | 0.16 |
| median | 0.60 | 0.18 |
| verimon faster | 342 | 225 |
| within 10% | 23 | none |
| more than 1.1x slower | 1 | none |
| more than 2x slower | none | none |
| timeouts (5 s) of the other system | 8 | 160 |
| not monitorable by the other system | 56 | 30 |
| verdict disagreements | none | 1 (below) |

VeriMon is slower on nine formulas: `agg-uses` (1.18), `state-tri` (1.08), `frz-now250` (1.07),
`aggonce-max50` and `frz-agg` (1.05), `aggonce-sum500` (1.04), `state-fraud-f` and `aggonce-med20`
(1.03) and `state-or-f` (1.01). These are close: by the medians of the repetitions instead of the best
ones, the geometric mean is 0.475 and no formula is more than 1.1x slower (`agg-uses` 1.06).

An earlier run gave 0.44, with one formula slower by 2%. The difference is the machine, not VeriMon: the
version of that run, timed next to the current one, takes the same time overall (geometric mean 1.01 of
the current one to it; 0.475 for it and 0.480 for the current one to MonPoly). The current version
differs by building the index of a join from its sorted tuples, which takes 18% off the instructions of
`state-two-f` (now 0.96 of MonPoly's time) and 5% off those of `state-or-f` and `state-neg-f`; on none
of the 24 formulas that were counted, among them those that looked slower in the timings, does it
execute more (to within 0.1%).

Earlier versions were more than 1.1x slower on six formulas, which three rewrites have made faster than
in MonPoly (the ratios vary with the machine, as above). `pol-sincefutb` (1.13 to 0.83) conjoins a Since
and a negated Eventually to a predicate, on the bursty log. All conjuncts were joined at once, when the
Eventually was known, and until then the whole result of the Since was kept; now the predicate is joined
with the Since right away, and only the tuples that are left wait. This also helps `nest-pastfut` (0.70
to 0.62) and `pol-sincefut` (0.84 to 0.78).

`frz-sincelag` (1.34 to 0.53), `frz-sincelag30` (1.34 to 0.74) and `frz-neglag` (1.25 to
0.80) have a window at the top of a freeze, which is run again over its interval for every time point
at which the predicate is frozen; this now reads the tables of the interval instead of maintaining the
window's hash tries, which were read only once. `state-notex-f` (1.32 to 0.77) and `state-perm-f` (1.19
to 0.98) read a window that changes fast by way of a LET, without its last column or with its columns
in another order, which sorted the window's tuples again at every time point; a definition that is
used once is now inlined, so that the projection moves into the window. This also helps where the
window changes slowly: `state-semi` takes 0.09 s instead of 0.54 s.

The gains are largest for `frz-nested` (0.02) and for the slowly changing windows of the `state` and
`aggstate` groups (such as `state-fraud`, 3.35 s to 0.08 s). MonPoly times out on eight formulas:
`state-negwins`, `agg-cntlet`, `agg-cntand`, `agg-antimany`, `agg-medlet` and `agg-three` (0.11 to 0.36
s for VeriMon), and `agg-cntonce` and `agg-big` (3.1 and 3.5 s). It is close to the timeout on
`state-orwins` (finished in one of the four runs, in 4.33 s, against 0.10 s). MonPoly does not monitor
the `letrec` and `vm_only` groups, all but one formula each of `andtrigger` and `andrelease`,
`rst-since1`, `rst-until1`, `frz-relnest`, `frzrw-ors`, `state-letpast` and `state-letpast-m`, which
VeriMon runs in 0.01 to 1.7 s.

VeriMon 1 is slower on every formula. The verdicts differ on `match-pcnt`, where VeriMon 1 also
outputs one for the time point that is added at the end of the log (`@MaxTS`); all other lines are
the same.

Earlier versions of this file gave 0.81 against MonPoly and 0.98 against VeriMon 1, for the first
VeriMon 2.0 and the 285 formulas that the suite had then. The latter compared it with a development
version of `monpoly -verified` (branch `refine-parser`), which had many of VeriMon 2.0's optimizations
already. MonPoly's own algorithm was faster in that branch, too, by a cheaper comparison of
tuples: it takes 0.89 of the time of `master` on the groups `join`, `once`, `since`, `until`, `agg`,
`agg_once`, `policy` and `frz`, where VeriMon took 0.76 of the time of `master` and 0.86 of that of
the branch when the three were compared.

`report.md` gives, per system against the reference: the counts of finished, timed-out, refused
and erroneous runs; the geometric mean and median of the runtime ratio over the formulas both
finish; the ratio per family with its extremes; the fifteen formulas where the system is slowest
relative to the reference and the ten where it is fastest; every timeout, refusal and error; and
the full table with each formula's reason.
