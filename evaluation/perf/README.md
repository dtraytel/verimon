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
average is not kept (`agg-avguses`); or the windows change fast (`agg-fastlet`, `agg-fastor`).

The results below are from before this group was added, for the other 399 formulas and a version
that computed the aggregation of a table from all its tuples at every time point. Since then, a
table keeps its aggregations, and an aggregation over an OR or AND NOT is computed only for the
groups that are looked up: `state-orwhole` takes 0.24 s instead of the 3.2 s given below. What is
still read as a whole at every time point is an OR of two large windows whose aggregation is read as
a whole, and the result of an aggregation that is computed with its window.

On the whole suite against that version, the geometric mean of the CPU-time ratio is 0.99 on the
other 399 formulas and 0.59 on eleven of the new group; the other five take 0.2 to 0.7 s, where that
version exceeds the timeout. The verdicts are the same. The largest ratio is 1.26 (`agg-few-big`),
the next one 1.07 (`state-orwins`).

## Results

`report.md` and `ratios.svg` compare the current VeriMon (`verimon`) with the
first VeriMon 2.0 (`verimon/old`, built from the `src/` of 445dd17, with its `-mem` changed to print `VmHWM` as
the current one does instead of `VmPeak`). `report.md` also has three versions in between:
`verimon/main`, before the planned joins; `verimon/prev`, with the planned joins and before the
indices of bounded windows; and `verimon/ix`, with those indices, but which built every OR and AND
NOT and indexed windows also where no operator asks for it. All 399
formulas ran with 3 repetitions, a 5-second timeout and 2 GB of address space, one worker and nothing
else running, on a 4-core machine, in two runs: `--jobs 1 --systems verimon/old,verimon,verimon/main
--bins old=PATH,main=PATH` (2396 s of wall time) and the same for `verimon/prev,verimon/ix,verimon`
(1939 s). Twenty formulas, most of them among the slowest against the versions in between, then ran
another 15 times under all five. The times are the best of all repetitions, always of the runs that
have both systems.

| | verimon / verimon/old | verimon / verimon/main | verimon / verimon/prev | verimon / verimon/ix |
|---|---|---|---|---|
| formulas both finish | 369 | 398 | 398 | 399 |
| CPU time: geometric mean | 0.68 | 0.82 | 0.87 | 0.99 |
| the same without the `state` group | 0.79 | 0.97 | 1.01 | 1.02 |
| the same without `state` and `cyclic` | 0.80 | 0.99 | 1.01 | 1.02 |
| CPU time: median | 0.87 | 0.99 | 1.01 | 1.02 |
| CPU time: more than 1.1x faster / slower | 248 / 0 | 46 / 0 | 34 / 1 | 7 / 3 |
| largest ratio | 1.06 (`state-alt-idle`) | 1.06 (`long-since100`) | 1.13 (`long-since100`) | 1.12 (`prev-join`) |
| wall time: geometric mean | 0.68 | 0.82 | 0.87 | 0.99 |
| floors over 0.05 s (reading the log; their number last) | 0.79 (0.63 to 0.90; 48) | 0.99 (0.93 to 1.03; 48) | 1.01 (0.98 to 1.04; 46) | 1.02 (0.98 to 1.05; 46) |
| net CPU time (formulas with at least 0.05 s for both) | 0.68 (297) | 0.79 (309) | 0.82 (301) | 0.98 (300) |
| peak RSS: geometric mean | 1.44 (median +8.5 MB) | 1.03 (median +1.0 MB) | 1.02 (median +0.6 MB) | 1.02 (median +0.6 MB) |
| timeouts (5 s), none of `verimon` | 6 | 1 | 1 | none |
| verdict disagreements | 3, at the last time point only (below) | none | none | none |

Per group, the geometric mean of the CPU-time ratio verimon / verimon/old over the formulas both
finish, its extremes, that of the peak RSS, and those of the CPU-time ratios against the versions in
between (over the formulas both finish, which is all but `state-idle-key` for the first two):

| group | both finish | CPU | smallest | largest | RSS | CPU against `verimon/main` | against `verimon/prev` | against `verimon/ix` |
|---|---|---|---|---|---|---|---|---|
| join | 9 | 0.84 | join-self3 0.74 | join-chain4 0.89 | 1.67 | 1.00 | 1.02 | 1.03 |
| join_scale | 5 | 0.87 | join-dom1000 0.84 | join-rate10 0.92 | 1.65 | 0.99 | 1.00 | 1.01 |
| cyclic | 8 | 0.44 | order-cross 0.10 | tri-dom50 0.91 | 1.17 | 0.45 | 0.94 | 1.00 |
| andnot | 8 | 0.85 | andnot-wide 0.81 | andnot-swap 0.87 | 1.68 | 1.00 | 1.00 | 1.02 |
| rel | 8 | 0.80 | rel-eq 0.77 | rel-joinlt 0.86 | 1.63 | 0.98 | 1.01 | 1.02 |
| or_exists | 6 | 0.85 | exists-one 0.82 | exists-guard 0.88 | 1.66 | 1.01 | 1.02 | 1.02 |
| prevnext | 8 | 0.81 | next-unary 0.67 | next-burst 0.88 | 1.65 | 1.01 | 1.02 | 1.04 |
| once | 16 | 0.91 | once-raw0 0.71 | once-g50 0.99 | 1.42 | 0.99 | 1.02 | 1.01 |
| once_exists | 5 | 0.88 | onceex-not50 0.86 | onceex-5 0.91 | 1.61 | 0.99 | 1.03 | 1.04 |
| once_scale | 4 | 0.97 | once-dom1000 0.96 | once-rate80 0.99 | 1.60 | 1.01 | 1.02 | 1.03 |
| since | 13 | 0.93 | since-inf 0.86 | since-nu50 0.99 | 1.48 | 1.00 | 1.02 | 1.02 |
| eventually | 8 | 0.93 | ev-raw5 0.76 | ev-g500 1.02 | 1.47 | 1.00 | 1.02 | 1.02 |
| until | 6 | 0.91 | until-bb5 0.88 | until-nu20 0.97 | 1.54 | 1.00 | 1.02 | 1.03 |
| burst | 9 | 0.92 | burst-p2 0.84 | burst-n10 0.99 | 1.43 | 1.00 | 1.02 | 1.01 |
| nested | 11 | 0.87 | nest-oo500 0.41 | nest-pastfut 1.00 | 1.58 | 0.89 | 0.96 | 1.02 |
| agg | 8 | 0.84 | agg-nogroup 0.77 | agg-med 0.88 | 1.67 | 0.98 | 1.01 | 1.01 |
| agg_once | 22 | 0.88 | aggonce-c5 0.70 | aggonce-med20 0.97 | 1.55 | 0.99 | 1.01 | 1.00 |
| agg_fut | 5 | 0.91 | aggguard-cnt 0.89 | aggev-sum20 0.94 | 1.64 | 0.97 | 1.02 | 1.01 |
| let | 4 | 0.88 | let-once 0.85 | let-neg 0.90 | 1.65 | 1.01 | 1.02 | 1.04 |
| wide | 8 | 0.83 | wide-until 0.76 | wide-oncejoin 0.91 | 1.61 | 1.01 | 1.02 | 1.03 |
| long | 12 | 0.91 | long-cnt10000 0.75 | long-g1000 0.99 | 1.44 | 1.02 | 1.03 | 1.02 |
| policy | 10 | 0.91 | pol-p2 0.83 | pol-sincefut 0.99 | 1.54 | 1.00 | 1.01 | 1.01 |
| match | 11 | 0.84 | match-pcnt 0.69 | match-falt 0.91 | 1.61 | 1.00 | 1.02 | 1.02 |
| andtrigger | 5 of 6 | 0.87 | atrig-50 0.85 | atrig-lb 0.90 | 1.50 | 0.98 | 1.01 | 1.01 |
| andrelease | 3 of 8 | 0.11 | arel-b5 0.08 | arel-narrow 0.20 | 1.34 | 0.99 | 1.01 | 1.02 |
| frz | 30 | 0.92 | frz-relnest 0.45 | frz-tbody 1.02 | 1.55 | 0.97 | 1.01 | 1.02 |
| frz_rw | 10 of 11 | 0.77 | frzrw-ors 0.57 | frzrw-oncelb 0.92 | 1.15 | 1.00 | 1.01 | 1.01 |
| restrict | 9 | 0.19 | rst-since1-o 0.07 | rst-since0-d 0.75 | 0.28 | 1.01 | 1.02 | 1.04 |
| past_inf | 5 | 0.89 | inf-prev 0.85 | inf-negsince 0.95 | 1.22 | 0.99 | 1.02 | 1.03 |
| derived | 6 | 0.85 | der-true 0.80 | der-guardhist 0.90 | 1.64 | 1.01 | 1.01 | 1.03 |
| terms | 10 | 0.82 | term-modfilt 0.77 | term-i2f 0.87 | 1.62 | 1.00 | 1.01 | 1.02 |
| agg_more | 10 | 0.90 | agg-empty 0.78 | agg-avgev 0.96 | 1.61 | 0.99 | 1.01 | 1.00 |
| vm_only | 16 | 0.82 | der-hist20 0.66 | lp-once 0.90 | 1.58 | 1.00 | 1.02 | 1.03 |
| probe | 7 | 0.94 | probe-once50-c 0.87 | probe-since-c 1.01 | 1.31 | 0.95 | 1.01 | 1.01 |
| letrec | 0 of 22 | - | - | - | - | 0.93 | 0.94 | 1.00 |
| cstr | 6 | 0.65 | cstr-once50 0.41 | cstr-once50-in 0.91 | 1.44 | 0.98 | 1.00 | 1.01 |
| ceq | 7 | 0.32 | ceq-varvar50 0.12 | ceq-once50-in 0.77 | 1.48 | 1.01 | 1.02 | 1.03 |
| state | 41 of 42 | 0.20 | state-letpast 0.03 | state-alt-idle 1.06 | 1.36 | 0.20 | 0.25 | 0.80 |

### Against VeriMon 2.0

The largest gains are in `state` (`state-letpast` 2.73 s to 0.09 s, `state-fraud` 2.09 s to 0.13 s,
`state-negwins` 3.62 s to 0.17 s), where a window that changes slowly keeps indices, in `andrelease`
(`arel-b5` 4.38 s to 0.37 s, `arel-5` 4.27 s to 0.38 s, `arel-narrow` 2.25 s to 0.46 s), where
VeriMon 2.0 evaluated the release by its bounded encoding, in `restrict` (`rst-since1-o` 3.00 s to
0.21 s), where the left operand of a Since or Until restricts the right one, in `ceq` and `cstr`,
whose equalities and comparisons the preparation moves inward (`ceq-varvar50` 1.69 s to 0.20 s,
`ceq-once50` 1.45 s to 0.20 s, `cstr-once50` 3.01 s to 1.25 s), and in `cyclic` (`order-cross` 0.56 s
to 0.06 s, `tri-skew` 1.12 s to 0.26 s). Elsewhere much of the gain is the log's reading: the floors
take 0.79 of the time. No formula is more than 1.06x slower.

`verimon/old` does not finish 30 formulas, which `verimon` runs: the 22 of `letrec` (its parser
has no LETREC; at most 2.4 s, `lr-cosucc-c100` the longest), `arel-always` and `atrig-hist`
(not monitorable then; 0.29 and 0.28 s), and `arel-20`, `arel-lb`, `arel-neg`, `arel-alpha`,
`frzrw-large` and `state-idle-key` (timeouts; 0.14 to 0.97 s).

The peak RSS grows by a nearly constant amount (a median of 8.5 MB, at most 18.5 MB), most likely as
the binary's code and static data are larger, so the ratio is largest for the formulas that need
little memory (1.6, up to 1.81 for `state-orwhole`, 18 MB to 33 MB) and small for those with large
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

Against `verimon/ix`, an OR or AND NOT that is only looked into is not built. The formulas whose operands
are two large windows gain most: `state-negwins` 3.75 s to 0.15 s, `state-orwins` 2.55 s to 0.15 s
and `state-ornest` 2.07 s to 0.15 s, with 0.78 of the memory. Those with one window gain less, as
`verimon/ix` updated the window's table there: `state-negwin` takes 0.63 of the time, `state-or` and
`state-neg` 0.87. `state-letpast-m` takes 0.70, and `state-orwhole`, whose OR an aggregation reads as
a whole, 0.97. Most other formulas pay a little, 1.02 in the median. The largest ratios are 1.12
(`prev-join` and `lr-reach1-gchain`, 0.03 s and 0.02 s) and 1.10 (`state-semi`, `der-equiv`). These
execute 4% to 9% more instructions, mostly for comparing the sizes of two tables before a join and,
in a LETREC with many small rounds, for the choice of what to build. The floors execute 0.3% more
instructions and take 1.02 of the time, so a part of the median is probably the code's layout.

Against `verimon/prev`, a window that changes slowly keeps indices whatever its interval, the requests for
them pass through LET, LETPAST, OR, PREVIOUS, comparisons, anti-joins and projections, and a
conjunction of small tables is joined pairwise. The `state` group takes 0.25 of the time: the
formulas on slowly changing windows and `state-letpast-m` 0.05 to 0.70, the others (windows that
change faster, in bursts, or hardly at all but with many events, that no event probes, or that are
read as a whole) 0.96 to 1.10. `state-idle-key` takes 0.14 s; the versions before the indices of
bounded windows need 6 to 7 s of CPU time and time out (without a timeout, all give no output, as the
current one). Other gains are `nest-oo500` (0.55), `lr-reach1-gchain` and `lr-reach1-let` (0.70 and
0.68) and `frz-once100` (0.74). The cycles over small tables, which the planned joins had made
slower, take 0.81 to 0.91 of the time. The groups outside `state`, `cyclic`, `nested` and `letrec` are
at 1.00 to 1.03. The largest ratios are 1.13, of `long-since100` (0.05 s), which executes 4% more
instructions than `verimon/ix`, and 1.10, of `state-alt-idle` (0.04 s).

The peak RSS grows by more than 10% against `verimon/prev` for `state-three` (27 MB to 34 MB),
`state-tri`, `state-semi` and `burst-n2`, and falls most for `state-letpast` (45 MB to 30 MB). All
verdicts are the same.

Against `verimon/main`, the planned joins also count: the `cyclic` group takes 0.45 of the time
(`order-cross` 0.62 s to 0.06 s, `order-window` 0.52 s to 0.11 s, `tri-skew` 1.18 s to 0.26 s).

### Against MonPoly and VeriMon 1

`report_monpoly.md` and `ratios_monpoly.svg` compare the current VeriMon with MonPoly's own
algorithm, and `report_v1.md` and `ratios_v1.svg` with VeriMon 1 (`monpoly -verified`). MonPoly is
the `master` branch of its repository (025a1423), built with `dune build --profile release`; all
are compiled by OCaml 4.14.1 without flambda. Against MonPoly's own algorithm, the suite ran with
one worker and nothing else running (1432 s), and the 33 formulas that were more than 1.08x slower
then ran another 12 times. Against VeriMon 1, it ran with 2 workers on 4 cores, where the times vary
more (by up to 1.9x between repetitions), but the ratios are far from 1.

| CPU time | verimon / monpoly | verimon / monpoly-verified |
|---|---|---|
| formulas both finish | 341 | 218 |
| geometric mean | 0.59 | 0.19 |
| the same without the `state` group | 0.65 | 0.19 |
| median | 0.71 | 0.21 |
| verimon faster | 295 | 218 |
| within 10% | 35 | none |
| more than 1.1x slower | 30 | none |
| more than 2x slower | 1 | none |
| timeouts (5 s) of the other system | 2 | 151 |
| not monitorable by the other system | 56 | 30 |
| verdict disagreements | none | 1 (below) |

MonPoly's own algorithm is faster where a window is small, changes fast or is read as a whole at
every time point. The largest ratio is `state-orwhole` (3.48, 3.24 s against 0.93 s), where an
aggregation reads the union of two windows, which VeriMon builds anew at every time point. It is
followed by `state-notex-f` (1.85), `state-tri` (1.80), `state-perm-f` (1.70), `frz-neglag` (1.66, 0.05
s) and `pol-sincefutb` (1.51); every other formula is at most 1.36x. The gains are largest for
`frz-nested` (0.02) and for the slowly changing windows of the `state` group (0.04 to 0.06 for eleven
formulas, such as `state-fraud`, 3.39 s to 0.13 s). MonPoly times out on `state-orwins` and
`state-negwins` (0.17 and 0.18 s for VeriMon) and does not monitor the `letrec` and `vm_only` groups,
all but one formula each of `andtrigger` and `andrelease`, `rst-since1`, `rst-until1`, `frz-relnest`,
`frzrw-ors`, `state-letpast` and `state-letpast-m`, which VeriMon runs in 0.01 to 2.1 s.

VeriMon 1 is slower on every formula. In that run, VeriMon timed out on `state-orwhole` (as
VeriMon 1 did), which takes it 3.2 s when nothing else runs. The verdicts differ on `match-pcnt`, where VeriMon 1 also
outputs one for the time point that is added at the end of the log (`@MaxTS`); all other lines are
the same.

Earlier versions of this file gave 0.81 against MonPoly and 0.98 against VeriMon 1, for the first
VeriMon 2.0 and the 285 formulas that the suite had then. The latter compared it with a development
version of `monpoly -verified` (branch `refine-parser`), which had many of VeriMon 2.0's optimizations
already. MonPoly's own algorithm was faster in that branch, too, by a cheaper comparison of
tuples: it takes 0.89 of the time of `master` on the groups `join`, `once`, `since`, `until`, `agg`,
`agg_once`, `policy` and `frz`, where the current VeriMon takes 0.76 of the time of `master` and 0.86
of that of the branch.

`report.md` gives, per system against the reference: the counts of finished, timed-out, refused
and erroneous runs; the geometric mean and median of the runtime ratio over the formulas both
finish; the ratio per family with its extremes; the fifteen formulas where the system is slowest
relative to the reference and the ten where it is fastest; every timeout, refusal and error; and
the full table with each formula's reason.
