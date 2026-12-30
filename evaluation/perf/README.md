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

`report.md` and `ratios.svg` compare the current VeriMon (`verimon`) with the first VeriMon 2.0
(`verimon/old`, built from the `src/` of 445dd17, with its `-mem` changed to print `VmHWM` as the
current one does instead of `VmPeak`). The tables below also have the version before the log was
read without tokens and indices became hash tries (`verimon/prev`). All 415 formulas ran with 3
repetitions, a 5-second timeout and 4 GB of address space, one worker and nothing else running, on a
4-core machine: twice against `verimon/prev` and MonPoly (`--jobs 1 --systems
verimon/prev,verimon,monpoly --bins prev=PATH --monpoly PATH`, 2103 s of wall time, and the same with
the systems in the reverse order, 2112 s), and once against `verimon/old` (1479 s). The 10 formulas that
were more than 1.05x slower than `verimon/prev` ran another 12 times, in changing order. The times are
the best of all repetitions, and each comparison only uses runs that contain both systems. The
machine's speed varies by 15% to 25% from minute to minute, so that single ratios within that range
say little about two versions that are close to each other.

| | verimon / verimon/old | verimon / verimon/prev |
|---|---|---|
| formulas both finish | 379 | 415 |
| CPU time: geometric mean | 0.59 | 0.88 |
| the same without the `state` group | 0.69 | 0.89 |
| the same without `state` and `aggstate` | 0.70 | 0.89 |
| CPU time: median | 0.75 | 0.88 |
| CPU time: more than 1.1x faster / slower | 335 / 3 | 263 / 0 |
| largest ratio | 1.15 (`frz-now250`) | 1.09 (`lr-tc2-iso`) |
| wall time: geometric mean | 0.59 | 0.88 |
| floors over 0.05 s (reading the log; their number last) | 0.69 (0.48 to 0.97; 42) | 0.85 (0.72 to 1.07; 42) |
| net CPU time (formulas with at least 0.05 s for both) | 0.58 (277) | 0.90 (297) |
| peak RSS: geometric mean | 2.04 (median +19.1 MB) | 1.39 (median +10.2 MB) |
| timeouts (5 s), none of `verimon` | 12 | 0 |
| verdict disagreements | 3, at the last time point only (below) | none |

Per group, the geometric mean of the CPU-time ratio over the formulas both finish, its extremes, and
the geometric mean of the ratio of the peak RSS, against `verimon/old` and then against
`verimon/prev`:

| group | both finish | CPU / old | smallest | largest | RSS / old | CPU / prev | smallest | largest | RSS / prev |
|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 0.74 | join-self3 0.61 | join-one 0.86 | 2.47 | 0.90 | join-ternary 0.79 | join-swap 1.00 | 1.46 |
| join_scale | 5 | 0.78 | join-rate40 0.71 | join-rate10 0.84 | 2.45 | 0.91 | join-rate80 0.86 | join-dom50 0.96 | 1.47 |
| cyclic | 8 | 0.41 | order-cross 0.10 | cyc4-dom50 1.03 | 1.71 | 0.90 | cyc4-dom50 0.81 | order-cross 0.97 | 1.42 |
| andnot | 8 | 0.76 | andnot-wide 0.67 | andnot-exists 0.85 | 2.47 | 0.84 | andnot-wide 0.72 | andnot-chain 0.99 | 1.47 |
| rel | 8 | 0.73 | rel-assign 0.63 | rel-notlt 0.84 | 2.39 | 0.82 | rel-eq 0.70 | rel-two 0.88 | 1.45 |
| or_exists | 6 | 0.77 | exists-wide 0.73 | exists-join 0.81 | 2.45 | 0.86 | or-plain 0.69 | exists-join 1.00 | 1.46 |
| prevnext | 8 | 0.71 | prev-unary 0.60 | prev-first 0.86 | 2.45 | 0.86 | prev-first 0.73 | prev-unary 1.02 | 1.46 |
| once | 16 | 0.71 | once-first50 0.64 | once-g50 0.77 | 1.92 | 0.86 | once-g1 0.74 | once-infnot 1.01 | 1.33 |
| once_exists | 5 | 0.72 | onceex-20 0.67 | onceex-5 0.75 | 2.37 | 0.88 | onceex-not50 0.86 | onceex-5 0.91 | 1.46 |
| once_scale | 4 | 0.76 | once-dom1000 0.72 | once-rate10 0.82 | 2.33 | 0.90 | once-dom1000 0.85 | once-rate10 1.01 | 1.44 |
| since | 13 | 0.84 | since-u5 0.69 | since-nb5 0.99 | 2.05 | 0.87 | since-u5 0.74 | since-u50 1.00 | 1.38 |
| eventually | 8 | 0.74 | ev-g1 0.67 | ev-g20 0.82 | 2.08 | 0.86 | ev-g1 0.70 | ev-raw5 1.02 | 1.39 |
| until | 6 | 0.80 | until-u5 0.72 | until-u50 0.87 | 2.20 | 0.83 | until-bb5 0.76 | until-u50 0.88 | 1.42 |
| burst | 9 | 0.82 | burst-u1 0.66 | burst-uu5 1.10 | 2.00 | 0.89 | burst-n10 0.82 | burst-once5 0.95 | 1.40 |
| nested | 11 | 0.76 | nest-oo500 0.46 | nest-so 0.94 | 2.30 | 0.89 | nest-notuntil 0.81 | nest-eo 0.98 | 1.43 |
| agg | 8 | 0.75 | agg-nogroup 0.67 | agg-med 0.88 | 2.42 | 0.89 | agg-max 0.83 | agg-sum 0.99 | 1.45 |
| agg_once | 22 | 0.82 | aggonce-c50 0.60 | aggonce-med5 1.00 | 2.22 | 0.91 | aggonce-sum5 0.82 | aggonce-min5 1.01 | 1.41 |
| agg_fut | 5 | 0.89 | aggguard-cnt 0.77 | aggguard-not 0.97 | 2.39 | 0.89 | aggev-sum20 0.84 | aggguard-not 0.94 | 1.44 |
| let | 4 | 0.73 | let-once 0.66 | let-neg 0.80 | 2.46 | 0.89 | let-twice 0.86 | let-neg 0.91 | 1.46 |
| wide | 8 | 0.73 | wide-first 0.67 | wide-oncejoin 0.96 | 2.33 | 0.89 | wide-once500 0.80 | wide-since 1.02 | 1.43 |
| long | 12 | 0.79 | long-cnt100 0.64 | long-sum100 1.05 | 1.98 | 0.88 | long-ev1000 0.79 | long-sum100 1.00 | 1.35 |
| policy | 10 | 0.77 | pol-chain 0.69 | pol-sincefut 0.94 | 2.22 | 0.89 | pol-p2 0.74 | pol-threshold 0.99 | 1.42 |
| match | 11 | 0.74 | match-p50 0.66 | match-palt 0.87 | 2.37 | 0.83 | match-pcnt 0.73 | match-fburst 0.97 | 1.46 |
| andtrigger | 5 of 6 | 0.79 | atrig-50 0.73 | atrig-inf 0.85 | 2.10 | 0.86 | atrig-lb 0.83 | atrig-inf 0.92 | 1.40 |
| andrelease | 3 of 8 | 0.08 | arel-b5 0.05 | arel-narrow 0.16 | 1.97 | 0.83 | arel-lb 0.72 | arel-neg 0.99 | 1.37 |
| frz | 30 | 0.90 | frz-relnest 0.42 | frz-now250 1.15 | 2.21 | 0.96 | frz-once100 0.76 | frz-now250 1.06 | 1.41 |
| frz_rw | 10 of 11 | 0.68 | frzrw-ors 0.48 | frzrw-sincelb 0.90 | 1.68 | 0.88 | frzrw-ev 0.73 | frzrw-negs 0.98 | 1.40 |
| restrict | 9 | 0.19 | rst-since1-o 0.07 | rst-since0-d 0.71 | 0.41 | 0.89 | rst-until0-o 0.83 | rst-until1 1.02 | 1.44 |
| past_inf | 5 | 0.86 | inf-sincelb 0.80 | inf-agg 0.91 | 1.39 | 0.90 | inf-prev 0.85 | inf-negsince 0.95 | 1.13 |
| derived | 6 | 0.71 | der-true 0.66 | der-forall 0.75 | 2.43 | 0.89 | der-true 0.81 | der-guardhist 0.95 | 1.46 |
| terms | 10 | 0.72 | term-modfilt 0.65 | term-i2f 0.78 | 2.38 | 0.84 | term-div 0.74 | term-ts 0.93 | 1.45 |
| agg_more | 10 | 0.83 | agg-since 0.76 | agg-minev 1.03 | 2.35 | 0.89 | agg-avgev 0.80 | agg-avgonce 0.96 | 1.44 |
| vm_only | 16 | 0.73 | der-hist20 0.58 | lp-chain 0.86 | 2.29 | 0.90 | lp-reach 0.82 | der-equiv 1.00 | 1.43 |
| probe | 7 | 0.76 | probe-ev50-c 0.66 | probe-since-c 0.87 | 1.62 | 0.88 | probe-let-c 0.84 | probe-ev50-c 0.98 | 1.24 |
| letrec | 0 of 22 | - | - | - | - | 0.93 | lr-const-c400 0.76 | lr-tc2-iso 1.09 | 1.30 |
| cstr | 6 | 0.56 | cstr-once50 0.37 | cstr-once50-in 0.86 | 2.12 | 0.89 | cstr-until20 0.77 | cstr-once50-in 1.00 | 1.45 |
| ceq | 7 | 0.28 | ceq-varvar50 0.11 | ceq-once50-in 0.66 | 2.16 | 0.90 | ceq-varvar50 0.83 | ceq-once50 0.96 | 1.44 |
| state | 41 of 42 | 0.17 | state-negwin 0.03 | state-flat-f 1.06 | 1.76 | 0.82 | state-tri 0.68 | state-jitter 1.01 | 1.29 |
| aggstate | 10 of 16 | 0.45 | agg-cntor 0.05 | agg-few-big 1.10 | 2.07 | 0.90 | agg-cntlet 0.79 | agg-avguses 1.01 | 1.22 |

### Against VeriMon 2.0

The largest gains are in `state` (`state-letpast` 2.25 s to 0.07 s, `state-fraud` 1.86 s to 0.10 s,
`state-negwins` 3.80 s to 0.14 s), where a window that changes slowly keeps indices, in `aggstate`
(`agg-cntor` 2.13 s to 0.10 s), where a table keeps its aggregations, in `andrelease` (`arel-b5`
4.01 s to 0.22 s), where VeriMon 2.0 evaluated the release by its bounded encoding, in `restrict`,
where the left operand of a Since or Until restricts the right one, in `ceq` and `cstr`, whose
equalities and comparisons the preparation moves inward, and in `cyclic`. Elsewhere much of the gain
is the log's reading: the floors take 0.69 of the time. The largest ratios are 1.15 (`frz-now250`,
0.01 s), 1.10 (`burst-uu5`, 0.39 s to 0.43 s) and 1.10 (`agg-few-big`, 1.27 s to 1.40 s).

`verimon/old` does not finish 36 formulas, which `verimon` runs: the 22 of `letrec` (its parser has no
LETREC), `arel-always` and `atrig-hist` (not monitorable then), and twelve that time out: `arel-20`,
`arel-lb`, `arel-neg`, `arel-alpha`, `frzrw-large`, `state-idle-key`, `agg-cntlet`, `agg-cntand`,
`agg-antimany`, `agg-medlet`, `agg-three` and `agg-big`.

The peak RSS grows by a nearly constant amount (a median of 19 MB), of which about 10 MB are the
larger nursery (below); so the ratio is largest for the formulas that need little memory and small
for those with large windows; in `restrict` it falls to 0.41.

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

`verimon/prev` read the log's tuples by way of the tokens of a line, skipped the unused predicates in
a loop of its own, built the tables of projections and matches one insertion at a time, kept its
indices as red-black trees, and had a nursery of 768k words instead of 2M under OCaml 4. Both versions
finish all 415 formulas, with the same verdicts and a geometric mean of 0.88; every group gains, by 4%
(`frz`) to 18% (`state`, `rel`). The gain is largest where most of the time went to reading
the log, such as `or-plain` (0.69), and where an index changes with every time point: `state-tri`
0.68 (0.46 s to 0.31 s). The largest ratios are 1.09 (`lr-tc2-iso`, 0.74 s to
0.80 s), 1.07 (`lr-tc-c100`, 0.02 s) and 1.06 (`frz-now250`, 0.01 s). The larger nursery accounts for
the additional memory (a median of 10 MB).

What is still read as a whole at every time point is an OR of two large windows whose aggregation is
read as a whole, and the result of an aggregation that is computed with its window: `agg-cntonce`
takes 3.25 s, `agg-cntlet`, the same with a name for the window, 0.18 s.

### Against MonPoly and VeriMon 1

`report_monpoly.md` and `ratios_monpoly.svg` compare the current VeriMon with MonPoly's own
algorithm, and `report_v1.md` and `ratios_v1.svg` with VeriMon 1 (`monpoly -verified`). MonPoly is
the `master` branch of its repository (025a1423), built with `dune build --profile release`; all
are compiled by OCaml 4.14.1 without flambda. The times against MonPoly's own algorithm
are from the two runs above, after which the 15 formulas that were more than 1.05x slower ran another
12 times. Against VeriMon 1, the suite ran once with one worker (2644 s).

| CPU time | verimon / monpoly | verimon / monpoly-verified |
|---|---|---|
| formulas both finish | 350 | 225 |
| geometric mean | 0.50 | 0.16 |
| the same without `state` and `aggstate` | 0.56 | 0.16 |
| median | 0.61 | 0.18 |
| verimon faster | 330 | 225 |
| within 10% | 28 | none |
| more than 1.1x slower | 10 | none |
| more than 2x slower | none | none |
| timeouts (5 s) of the other system | 9 | 160 |
| not monitorable by the other system | 56 | 30 |
| verdict disagreements | none | 1 (below) |

MonPoly's own algorithm is faster where a window is small, changes fast or is read as a whole at
every time point. The largest ratios are those of `frz-neglag` (1.86, 0.08 s to 0.15 s),
`agg-avguses` (1.68, 1.16 s to 1.95 s, averages of floats, which VeriMon computes from all tuples),
`state-notex-f` (1.56, 0.38 s to 0.59 s), `state-perm-f` (1.44), `pol-sincefutb` (1.29),
`frz-sincelag30` (1.27) and `frz-sincelag` (1.25); every other formula is at most 1.11x. The gains are
largest for `frz-nested` (0.02) and for the slowly changing windows of the `state` and `aggstate`
groups (0.02 to 0.06 for 14 formulas, such as `state-fraud`, 3.65 s to 0.09 s). MonPoly times out on
nine formulas: `state-orwins`, `state-negwins`, `agg-cntlet`, `agg-cntand`, `agg-antimany`,
`agg-medlet` and `agg-three` (0.12 to 0.40 s for VeriMon), and `agg-cntonce` and `agg-big` (3.3 and
4.2 s). It does not monitor the `letrec` and `vm_only` groups, all but one formula each of
`andtrigger` and `andrelease`, `rst-since1`, `rst-until1`, `frz-relnest`, `frzrw-ors`,
`state-letpast` and `state-letpast-m`, which VeriMon runs in 0.01 to 1.9 s.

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
