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

## Results

`report.md` and `ratios.svg` compare the current VeriMon (`verimon`) with the first VeriMon 2.0
(`verimon/old`, built from the `src/` of 445dd17, with its `-mem` changed to print `VmHWM` as the
current one does instead of `VmPeak`). `report.md` also has the version before tables kept their
aggregations (`verimon/prev`). All 415 formulas ran twice with 3 repetitions, a 5-second timeout and
2 GB of address space, one worker and nothing else running, on a 4-core machine: `--jobs 1 --systems
verimon/old,verimon,verimon/prev --bins old=PATH,prev=PATH` (2267 s of wall time) and the same with the
systems in the reverse order (2260 s). The 71 formulas that were then more than 1.08x slower than either
version, or took 0.7 to 0.9 of the time of `verimon/prev`, ran another 12 times, in changing order.
The times are the best of all repetitions; the machine's speed varies by 15% to 25% from minute to
minute, so that 3 repetitions are too few to compare two versions that are close to each other.

| | verimon / verimon/old | verimon / verimon/prev |
|---|---|---|
| formulas both finish | 379 | 410 |
| CPU time: geometric mean | 0.69 | 0.98 |
| the same without the `state` group | 0.79 | 0.98 |
| the same without `state` and `aggstate` | 0.81 | 1.00 |
| CPU time: median | 0.89 | 1.00 |
| CPU time: more than 1.1x faster / slower | 211 / 3 | 8 / 1 |
| largest ratio | 1.14 (`state-alt-idle`) | 1.22 (`agg-few-big`) |
| wall time: geometric mean | 0.69 | 0.98 |
| floors over 0.05 s (reading the log; their number last) | 0.81 (0.56 to 1.07; 42) | 0.98 (0.81 to 1.15; 42) |
| net CPU time (formulas with at least 0.05 s for both) | 0.65 (280) | 0.97 (299) |
| peak RSS: geometric mean | 1.49 (median +9.4 MB) | 1.05 (median +1.2 MB) |
| timeouts (5 s), none of `verimon` | 12 | 5 |
| verdict disagreements | 3, at the last time point only (below) | none |

Per group, the geometric mean of the CPU-time ratio over the formulas both finish, its extremes, and
the geometric mean of the ratio of the peak RSS, against `verimon/old` and then against
`verimon/prev`:

| group | both finish | CPU / old | smallest | largest | RSS / old | CPU / prev | smallest | largest | RSS / prev |
|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 0.87 | join-self3 0.77 | join-swap 0.95 | 1.73 | 1.00 | join-one 0.96 | join-swap 1.05 | 1.06 |
| join_scale | 5 | 0.89 | join-dom1000 0.84 | join-rate10 0.95 | 1.71 | 0.97 | join-rate80 0.93 | join-rate40 1.01 | 1.05 |
| cyclic | 8 | 0.43 | order-cross 0.11 | tri-base 0.92 | 1.22 | 0.99 | tri-skew 0.94 | tri-base 1.02 | 1.06 |
| andnot | 8 | 0.86 | andnot-one 0.80 | andnot-dom50 0.89 | 1.73 | 0.99 | andnot-chain 0.97 | andnot-one 1.04 | 1.05 |
| rel | 8 | 0.80 | rel-notlt 0.75 | rel-joinlt 0.87 | 1.68 | 0.99 | rel-joinlt 0.94 | rel-notlt 1.06 | 1.05 |
| or_exists | 6 | 0.87 | exists-one 0.81 | exists-guard 0.91 | 1.72 | 0.99 | or-plain 0.97 | exists-guard 1.01 | 1.06 |
| prevnext | 8 | 0.80 | prev-unary 0.73 | next-burst 0.90 | 1.71 | 0.99 | next-unary 0.93 | prev-unary 1.03 | 1.06 |
| once | 16 | 0.94 | once-raw5 0.68 | once-g50 1.08 | 1.47 | 1.00 | once-raw5 0.93 | once-g500 1.06 | 1.04 |
| once_exists | 5 | 0.93 | onceex-not50 0.87 | onceex-5 0.96 | 1.67 | 1.01 | onceex-20 0.97 | onceex-50 1.06 | 1.06 |
| once_scale | 4 | 1.00 | once-dom1000 0.98 | once-rate80 1.03 | 1.64 | 0.99 | once-rate80 0.97 | once-dom50 1.00 | 1.05 |
| since | 13 | 0.94 | since-inf 0.86 | since-nb5 1.02 | 1.52 | 1.01 | since-bb5 0.95 | since-bb50 1.07 | 1.05 |
| eventually | 8 | 0.96 | ev-raw5 0.76 | ev-g500 1.06 | 1.51 | 1.02 | ev-n20 0.94 | ev-n500 1.09 | 1.04 |
| until | 6 | 0.95 | until-bb50 0.90 | until-nu20 1.01 | 1.59 | 1.00 | until-bb500 0.96 | until-nu20 1.07 | 1.05 |
| burst | 9 | 0.95 | burst-u1 0.85 | burst-n10 1.05 | 1.45 | 1.01 | burst-n2 0.96 | burst-once5 1.05 | 1.03 |
| nested | 11 | 0.93 | nest-oo500 0.56 | nest-pastfut 1.10 | 1.63 | 1.00 | nest-eo 0.92 | nest-pastfut 1.07 | 1.05 |
| agg | 8 | 0.82 | agg-sum 0.77 | agg-join 0.91 | 1.70 | 0.97 | agg-sum 0.90 | agg-min 1.04 | 1.04 |
| agg_once | 22 | 0.91 | aggonce-c5 0.76 | aggonce-cnt500 1.04 | 1.60 | 0.99 | aggonce-med20 0.93 | aggonce-rate10 1.06 | 1.04 |
| agg_fut | 5 | 0.89 | aggguard-cnt 0.84 | aggev-sum20 0.96 | 1.70 | 0.97 | aggev-cnt5 0.97 | aggguard-cnt 0.98 | 1.05 |
| let | 4 | 0.89 | let-once 0.84 | let-nested 0.94 | 1.71 | 1.01 | let-once 0.98 | let-neg 1.04 | 1.06 |
| wide | 8 | 0.83 | wide-until 0.71 | wide-oncejoin 0.95 | 1.68 | 0.98 | wide-since 0.88 | wide-once5 1.03 | 1.06 |
| long | 12 | 0.93 | long-cnt100 0.77 | long-g10000 1.06 | 1.48 | 1.00 | long-ev100 0.91 | long-first10000 1.07 | 1.04 |
| policy | 10 | 0.94 | pol-sincefutb 0.84 | pol-sincefut 1.06 | 1.60 | 1.01 | pol-let 0.94 | pol-sincefut 1.06 | 1.04 |
| match | 11 | 0.86 | match-pcnt 0.71 | match-palt 0.99 | 1.68 | 1.01 | match-pseq 0.95 | match-pstar 1.06 | 1.06 |
| andtrigger | 5 of 6 | 0.88 | atrig-50 0.83 | atrig-lb 0.92 | 1.55 | 0.99 | atrig-narrow 0.94 | atrig-inf 1.03 | 1.05 |
| andrelease | 3 of 8 | 0.10 | arel-b5 0.07 | arel-narrow 0.19 | 1.40 | 1.00 | arel-always 0.96 | arel-neg 1.05 | 1.05 |
| frz | 30 | 0.96 | frz-relnest 0.44 | frz-tbody 1.13 | 1.60 | 0.99 | frz-now250 0.93 | frz-onceinf 1.08 | 1.05 |
| frz_rw | 10 of 11 | 0.79 | frzrw-ors 0.57 | frzrw-oncelb 0.94 | 1.19 | 1.00 | frzrw-once2 0.95 | frzrw-once 1.04 | 1.05 |
| restrict | 9 | 0.19 | rst-since1-o 0.07 | rst-since0-d 0.72 | 0.29 | 1.01 | rst-since1 0.97 | rst-since1-r 1.05 | 1.05 |
| past_inf | 5 | 0.96 | inf-sincelb 0.89 | inf-agg 1.03 | 1.24 | 1.03 | inf-sincelb 0.96 | inf-agg 1.06 | 1.03 |
| derived | 6 | 0.87 | der-true 0.84 | der-guardhist 0.92 | 1.72 | 1.00 | der-implies 0.95 | der-guardalw 1.03 | 1.06 |
| terms | 10 | 0.84 | term-chain 0.79 | term-i2f 0.91 | 1.68 | 1.01 | term-modfilt 0.98 | term-neg 1.03 | 1.05 |
| agg_more | 10 | 0.91 | agg-empty 0.80 | agg-medonce 1.00 | 1.67 | 0.98 | agg-since 0.92 | agg-avgev 1.03 | 1.05 |
| vm_only | 16 | 0.85 | der-hist20 0.66 | lp-chain 0.92 | 1.65 | 0.99 | lp-reach5 0.91 | trig-neg 1.08 | 1.06 |
| probe | 7 | 0.97 | probe-ev50-c 0.90 | probe-since-c 1.03 | 1.34 | 1.02 | probe-since-c 1.00 | probe-once-b 1.07 | 1.04 |
| letrec | 0 of 22 | - | - | - | - | 1.01 | lr-tc-rand 0.93 | lr-reach1-c4000 1.07 | 1.04 |
| cstr | 6 | 0.64 | cstr-once50 0.38 | cstr-once50-in 1.03 | 1.48 | 0.96 | cstr-since20 0.92 | cstr-once50-in 1.07 | 1.04 |
| ceq | 7 | 0.32 | ceq-varvar50 0.11 | ceq-once50-in 0.80 | 1.54 | 0.99 | ceq-twice50 0.91 | ceq-ev5 1.06 | 1.06 |
| state | 41 of 42 | 0.21 | state-letpast 0.04 | state-alt-idle 1.14 | 1.38 | 0.95 | state-orwhole 0.07 | state-alt-idle 1.09 | 1.03 |
| aggstate | 10 of 16 | 0.49 | agg-cntor 0.05 | agg-tests 1.08 | 1.58 | 0.56 (11 of 16) | agg-cntor 0.05 | agg-few-big 1.22 | 1.02 |

### Against VeriMon 2.0

The largest gains are in `state` (`state-letpast` 2.06 s to 0.09 s, `state-fraud` 1.67 s to 0.11 s,
`state-negwins` 3.45 s to 0.17 s), where a window that changes slowly keeps indices, in `aggstate`
(`agg-cntor` 1.99 s to 0.10 s, `agg-few` 1.77 s to 0.29 s), where a table keeps its aggregations, in
`andrelease` (`arel-b5` 3.67 s to 0.27 s, `arel-5` 3.66 s to 0.29 s), where VeriMon 2.0 evaluated the
release by its bounded encoding, in `restrict` (`rst-since1-o` 2.54 s to 0.17 s), where the left
operand of a Since or Until restricts the right one, in `ceq` and `cstr`, whose equalities and
comparisons the preparation moves inward, and in `cyclic`. Elsewhere much of the gain is the log's
reading: the floors take 0.81 of the time. The largest ratios are 1.14 (`state-alt-idle`, 0.48 s to
0.55 s, whose windows no event probes), 1.13 (`frz-tbody`, 0.04 s) and 1.10 (`nest-pastfut`, 1.08 s
to 1.19 s).

`verimon/old` does not finish 36 formulas, which `verimon` runs: the 22 of `letrec` (its parser has no
LETREC; at most 1.95 s, `lr-cosucc-c100` the longest), `arel-always` and `atrig-hist` (not monitorable
then; 0.21 and 0.20 s), and twelve that time out: `arel-20`, `arel-lb`, `arel-neg`, `arel-alpha`,
`frzrw-large`, `state-idle-key`, `agg-cntlet`, `agg-cntand`, `agg-antimany`, `agg-medlet` and
`agg-three` (0.13 to 0.77 s), and `agg-big` (4.16 s).

The peak RSS grows by a nearly constant amount (a median of 9.4 MB, at most 19.3 MB), most likely as
the binary's code and static data are larger, so the ratio is largest for the formulas that need
little memory (up to 1.81 for `state-ex-sel`, 18 MB to 33 MB) and small for those with large windows;
in `restrict` it falls to 0.29.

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

Since `verimon/prev`, a table keeps its aggregations, and an aggregation over an OR or AND NOT is
computed only for the groups that are looked up. Five formulas of `aggstate` take 0.24 to 0.67 s,
where `verimon/prev` exceeds the timeout (`agg-cntlet`, `agg-cntand`, `agg-antimany`, `agg-medlet`,
`agg-three`), and four others gain by much: `agg-cntor` 2.15 s to 0.10 s, `agg-few` 1.73 s to 0.29 s,
`agg-few-many` 1.02 s to 0.23 s, and `state-orwhole` 3.49 s to 0.23 s. On the 410 formulas both
finish, the median ratio is 1.00; no group but `state` and `aggstate` is outside 0.96 to 1.03. The largest ratio is 1.22 (`agg-few-big`, 0.96 s to 1.18 s): four big groups over an AND
NOT whose right operand is as large as the left one, so that keeping the counts costs more than it
saves. Every other formula is at most 1.09x slower (`agg-fastor`, 3.38 s to 3.69 s, whose tables
change fast and which also needs 47 MB instead of 39 MB; `ev-n500`; `state-alt-idle`). The verdicts are
all the same.

What is still read as a whole at every time point is an OR of two large windows whose aggregation is
read as a whole, and the result of an aggregation that is computed with its window: `agg-cntonce`
takes 3.63 s, `agg-cntlet`, the same with a name for the window, 0.26 s.

### Against MonPoly and VeriMon 1

`report_monpoly.md` and `ratios_monpoly.svg` compare the current VeriMon with MonPoly's own
algorithm, and `report_v1.md` and `ratios_v1.svg` with VeriMon 1 (`monpoly -verified`). MonPoly is
the `master` branch of its repository (025a1423), built with `dune build --profile release`; all
are compiled by OCaml 4.14.1 without flambda. Against MonPoly's own algorithm, the suite ran twice
with one worker and nothing else running (1560 s and 1611 s), the second time with the systems in the other
order, and the 41 formulas that were then more than 1.08x slower ran another 12 times. Against
VeriMon 1, it ran once with one worker (2757 s).

| CPU time | verimon / monpoly | verimon / monpoly-verified |
|---|---|---|
| formulas both finish | 350 | 222 |
| geometric mean | 0.58 | 0.19 |
| the same without `state` and `aggstate` | 0.65 | 0.19 |
| median | 0.69 | 0.21 |
| verimon faster | 300 | 222 |
| within 10% | 39 | none |
| more than 1.1x slower | 33 | none |
| more than 2x slower | 1 | none |
| timeouts (5 s) of the other system | 9 | 163 |
| not monitorable by the other system | 56 | 30 |
| verdict disagreements | none | 1 (below) |

MonPoly's own algorithm is faster where a window is small, changes fast or is read as a whole at
every time point. The largest ratios are those of `state-tri` (2.05, 0.29 s to 0.59 s), `frz-neglag`
(1.77, 0.08 s to 0.14 s), `state-notex-f` (1.71), `agg-avguses` (1.70, 1.24 s to 2.10 s, averages of
floats, which VeriMon computes from all tuples), `state-perm-f` (1.62) and `frz-sincelag` (1.50); every
other formula is at most 1.37x. The gains are largest for `frz-nested` (0.02) and for the slowly
changing windows of the `state` and `aggstate` groups (0.04 to 0.06 for eleven formulas, such as
`state-fraud`, 3.58 s to 0.13 s). MonPoly times out on nine formulas: `state-orwins` and
`state-negwins` (0.16 s for VeriMon), `agg-cntlet`, `agg-cntand`, `agg-antimany`, `agg-medlet` and
`agg-three` (0.22 to 0.66 s), and `agg-cntonce` and `agg-big` (3.7 and 3.9 s). It does not monitor the
`letrec` and `vm_only` groups, all but one formula each of `andtrigger` and `andrelease`, `rst-since1`,
`rst-until1`, `frz-relnest`, `frzrw-ors`, `state-letpast` and `state-letpast-m`, which VeriMon runs in
0.01 to 2.0 s.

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
