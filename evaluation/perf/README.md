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

`report.md` and `ratios.svg` compare the current VeriMon (the code of 0e2a76b, `verimon`) with the
VeriMon 2.0 of the earlier MonPoly comparison below (`verimon/old`, built from the `src/` of
ce782c1, the commit that recorded that comparison, with its `-mem` changed to print `VmHWM` as
the current one does instead of `VmPeak`). `report.md` also has two versions in between: ffd0bce
(`verimon/main`), before the planned joins, and 6754279 (`verimon/prev`), with the planned joins and
before the indices of bounded windows. All 395 formulas ran with 3 repetitions, a 5-second timeout and
2 GB of address space, one worker and nothing else running, on a 4-core machine. The first three
systems ran interleaved, twice in different orders (`--jobs 1 --systems
verimon/old,verimon,verimon/main --bins old=PATH,main=PATH`, 2158 s and 2160 s of wall time), and
the current one ran interleaved with `verimon/prev`, also twice (1204 s and 1263 s). The 12 formulas
that were more than 1.05x slower in one of these runs then ran another 15 times under all four. The
times are the best of all repetitions, always of the runs that have both systems.

| | verimon / verimon/old | verimon / verimon/main | verimon / verimon/prev |
|---|---|---|---|
| formulas both finish | 365 | 394 | 394 |
| CPU time: geometric mean | 0.69 | 0.84 | 0.89 |
| the same in each of the two runs | 0.69, 0.69 | 0.84, 0.84 | 0.89, 0.89 |
| the same without the `state` group | 0.78 | 0.96 | 0.99 |
| the same without `state` and `cyclic` | 0.79 | 0.97 | 0.99 |
| CPU time: median | 0.86 | 0.98 | 1.00 |
| CPU time: more than 1.1x faster / slower | 264 / 1 | 49 / 2 | 32 / 3 |
| largest ratio | 1.14 (`probe-since-c`) | 1.22 (`probe-since-c`) | 1.20 (`probe-since-c`) |
| wall time: geometric mean | 0.69 | 0.84 | 0.89 |
| floors (reading the log, the 46 floors over 0.05 s) | 0.78 (0.64 to 0.91) | 0.99 (0.94 to 1.01) | 1.01 (0.98 to 1.03) |
| net CPU time (formulas with at least 0.05 s for both) | 0.69 (286) | 0.80 (303) | 0.84 (293) |
| peak RSS: geometric mean | 1.43 (median +8.4 MB) | 1.02 (median +0.7 MB) | 1.02 (median +0.4 MB) |
| timeouts (5 s), none of `verimon` | 6 | 1 | 1 |
| verdict disagreements | 3, at the last time point only (below) | none | none |

Per group, the geometric mean of the CPU-time ratio verimon / verimon/old over the formulas both
finish, its extremes, that of the peak RSS, and those of the CPU-time ratios against the two
versions in between (over the formulas both finish, which is all but `state-idle-key`):

| group | both finish | CPU | smallest | largest | RSS | CPU against `verimon/main` | CPU against `verimon/prev` |
|---|---|---|---|---|---|---|---|
| join | 9 | 0.81 | join-self3 0.73 | join-chain4 0.86 | 1.65 | 0.97 | 0.99 |
| join_scale | 5 | 0.86 | join-dom1000 0.83 | join-rate10 0.90 | 1.63 | 0.98 | 1.00 |
| cyclic | 8 | 0.44 | order-cross 0.10 | cyc4-dom50 0.91 | 1.17 | 0.45 | 0.94 |
| andnot | 8 | 0.84 | andnot-one 0.80 | andnot-dom50 0.86 | 1.66 | 0.98 | 1.00 |
| rel | 8 | 0.80 | rel-eq 0.77 | rel-assign2 0.85 | 1.60 | 0.98 | 1.00 |
| or_exists | 6 | 0.83 | exists-one 0.81 | exists-guard 0.85 | 1.64 | 0.99 | 1.00 |
| prevnext | 8 | 0.79 | next-unary 0.68 | prev-join3 0.84 | 1.63 | 0.99 | 1.00 |
| once | 16 | 0.88 | once-raw0 0.70 | once-g50 0.96 | 1.42 | 0.97 | 1.00 |
| once_exists | 5 | 0.87 | onceex-not50 0.85 | onceex-5 0.89 | 1.60 | 0.98 | 1.00 |
| once_scale | 4 | 0.93 | once-dom1000 0.91 | once-rate80 0.95 | 1.58 | 0.98 | 0.99 |
| since | 13 | 0.91 | since-inf 0.84 | since-nb5 0.97 | 1.46 | 0.98 | 1.00 |
| eventually | 8 | 0.90 | ev-raw5 0.75 | ev-g500 0.98 | 1.47 | 0.98 | 1.00 |
| until | 6 | 0.89 | until-bb50 0.86 | until-nu20 0.96 | 1.52 | 0.98 | 1.00 |
| burst | 9 | 0.91 | burst-p2 0.82 | burst-n10 1.02 | 1.39 | 0.98 | 1.00 |
| nested | 11 | 0.84 | nest-oo500 0.40 | nest-pastfut 0.97 | 1.56 | 0.87 | 0.94 |
| agg | 8 | 0.84 | agg-nogroup 0.77 | agg-avg 0.87 | 1.65 | 0.98 | 1.00 |
| agg_once | 22 | 0.88 | aggonce-c2000 0.71 | aggonce-max50 0.96 | 1.54 | 0.99 | 1.00 |
| agg_fut | 5 | 0.91 | aggguard-cnt 0.87 | aggev-sum20 0.94 | 1.62 | 0.97 | 1.00 |
| let | 4 | 0.84 | let-once 0.82 | let-neg 0.86 | 1.64 | 0.98 | 0.99 |
| wide | 8 | 0.80 | wide-until 0.74 | wide-oncejoin 0.89 | 1.59 | 0.99 | 1.00 |
| long | 12 | 0.90 | long-cnt100 0.75 | long-g10000 0.99 | 1.43 | 0.99 | 1.00 |
| policy | 10 | 0.90 | pol-p2 0.82 | pol-sincefut 0.98 | 1.52 | 0.99 | 1.01 |
| match | 11 | 0.82 | match-pcnt 0.69 | match-falt 0.89 | 1.59 | 0.98 | 1.00 |
| andtrigger | 5 of 6 | 0.87 | atrig-narrow 0.85 | atrig-lb 0.91 | 1.49 | 0.98 | 1.00 |
| andrelease | 3 of 8 | 0.11 | arel-b5 0.08 | arel-narrow 0.20 | 1.33 | 0.97 | 1.00 |
| frz | 30 | 0.90 | frz-relnest 0.44 | frz-now250 1.00 | 1.54 | 0.95 | 0.99 |
| frz_rw | 10 of 11 | 0.76 | frzrw-ors 0.56 | frzrw-oncelb 0.92 | 1.14 | 1.00 | 1.00 |
| restrict | 9 | 0.19 | rst-since1-o 0.07 | rst-since0-d 0.73 | 0.28 | 0.98 | 0.99 |
| past_inf | 5 | 0.88 | inf-prev 0.83 | inf-negsince 0.92 | 1.21 | 0.97 | 0.99 |
| derived | 6 | 0.84 | der-true 0.79 | der-guardhist 0.88 | 1.64 | 0.99 | 0.99 |
| terms | 10 | 0.82 | term-modfilt 0.77 | term-i2f 0.85 | 1.60 | 0.99 | 1.00 |
| agg_more | 10 | 0.89 | agg-empty 0.76 | agg-avgev 0.95 | 1.60 | 0.98 | 1.01 |
| vm_only | 16 | 0.81 | der-hist20 0.66 | lp-chain 0.86 | 1.57 | 0.98 | 1.00 |
| probe | 7 | 1.00 | probe-ev50-c 0.88 | probe-since-c 1.14 | 1.31 | 1.03 | 1.08 |
| letrec | 0 of 22 | - | - | - | - | 0.93 | 0.94 |
| cstr | 6 | 0.64 | cstr-once50 0.41 | cstr-once50-in 0.88 | 1.43 | 0.96 | 0.99 |
| ceq | 7 | 0.32 | ceq-varvar50 0.12 | ceq-once50-in 0.76 | 1.48 | 0.99 | 1.00 |
| state | 37 of 38 | 0.24 | state-letpast 0.03 | state-alt-idle 1.01 | 1.38 | 0.24 | 0.30 |

### Against VeriMon 2.0

The largest gains are in `state` (`state-letpast` 2.45 s to 0.08 s, `state-fraud` 1.89 s to 0.12 s),
where a window that changes slowly keeps indices, in `andrelease` (`arel-b5` 4.01 s to 0.33 s,
`arel-5` 4.08 s to 0.36 s, `arel-narrow` 2.07 s to 0.41 s), where VeriMon 2.0 evaluated the release
by its bounded encoding, in `restrict` (`rst-since1-o` 2.95 s to 0.20 s), where the left operand of a
Since or Until restricts the right one, in `ceq` and `cstr`, whose equalities and comparisons the
preparation moves inward (`ceq-varvar50` 1.56 s to 0.18 s, `ceq-once50` 1.32 s to 0.18 s,
`cstr-once50` 2.70 s to 1.10 s), and in `cyclic` (`order-cross` 0.53 s to 0.05 s, `tri-skew` 1.04 s
to 0.26 s). Elsewhere much of the gain is the log's reading: the floors take 0.78 of the time. One
formula is more than 1.1x slower, `probe-since-c` (1.14, see below).

`verimon/old` does not finish 30 formulas, which `verimon` runs: the 22 of `letrec` (its parser
has no LETREC; 0.01 to 2.2 s, `lr-cosucc-c100` the longest), `arel-always` and `atrig-hist`
(not monitorable then; 0.26 and 0.25 s), and `arel-20`, `arel-lb`, `arel-neg`, `arel-alpha`,
`frzrw-large` and `state-idle-key` (timeouts; 0.19 to 0.86 s).

The peak RSS grows by a nearly constant amount (a median of 8.4 MB, at most 15 MB), most likely as
the binary's code and static data are larger, so the ratio is largest for the formulas that need
little memory (1.6, up to 1.87 for `state-tri`, 17 MB to 32 MB) and small for those with large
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

Against 6754279, a window that changes slowly keeps indices whatever its interval, the requests for
them pass through LET, LETPAST, OR, PREVIOUS, comparisons, anti-joins and projections, and a
conjunction of small tables is joined pairwise. The `state` group takes 0.30 of the time: the
formulas on slowly changing windows and `state-letpast-m` 0.04 to 0.71, the others (windows that
change faster, in bursts, or hardly at all but with many events, or that no event probes) 0.96 to
1.03. `state-idle-key` takes 0.18 s; the three older versions need 6 to 7 s of CPU time and time out
(without a timeout, all four output nothing). Other gains are `nest-oo500` (0.54),
`lr-reach1-gchain` and `lr-reach1-let` (0.67), and `frz-once100` (0.79). The cycles over small
tables, which the planned joins had made slower, take 0.83 to 0.89 of the time, 1.00 to 1.01 of that
of ffd0bce. The groups outside `state`, `cyclic`, `nested`, `letrec` and `probe` are at 0.99 to
1.01.

Four formulas of the `probe` group stay about 1.1x slower or more in the 15 further repetitions, all
of them an unbounded window that is probed by events without a partner. The table has the ratios of
all repetitions and, in parentheses, those of the further ones alone:

| formula | CPU time | against `verimon/prev` | against `verimon/main` | against `verimon/old` |
|---|---|---|---|---|
| `probe-since-c` | 0.20 s | 1.20 (1.16) | 1.22 (1.18) | 1.14 (1.14) |
| `probe-once-b` | 0.18 s | 1.12 (1.12) | 1.13 (1.12) | 1.09 (1.10) |
| `probe-let-c` | 0.15 s | 1.12 (1.11) | 1.09 (1.09) | 1.06 (1.06) |
| `probe-once-c` | 0.15 s | 1.10 (1.10) | 1.10 (1.10) | 1.03 (1.03) |

That is 0.01 to 0.03 s each. The next ones against `verimon/prev` are `frz-onceinf` and `since-nb5`
(1.07), and `since-nb20` and `pol-sincefutb` (1.06; 1.09 for the latter in the further ones alone).
The peak RSS grows by more than 10% against `verimon/prev` for `state-three` (27 MB to 34 MB),
`state-tri`, `state-fraud` and `state-semi`, and falls most for `state-letpast` (45 MB to 29 MB).
All verdicts are the same.

Against ffd0bce, the planned joins also count: the `cyclic` group takes 0.45 of the time
(`order-cross` 0.58 s to 0.05 s, `order-window` 0.48 s to 0.09 s, `tri-skew` 1.11 s to 0.26 s).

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
