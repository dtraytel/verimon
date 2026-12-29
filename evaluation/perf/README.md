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
current one does instead of `VmPeak`). `report.md` also has the version before windows counted their
tuples in a hash trie and tables were counted with machine integers (`verimon/prev`). All 415 formulas
ran twice with 3 repetitions, a 5-second timeout and 4 GB of address space, one worker and nothing
else running, on a 4-core machine: `--jobs 1 --systems verimon/old,verimon,verimon/prev,monpoly --bins
old=PATH,prev=PATH --monpoly PATH` (3170 s of wall time) and the same with the systems in the reverse
order (3168 s). The 125 formulas that were then more than 1.08x slower than either version, or took 0.7
to 0.9 of the time of `verimon/prev`, ran another 12 times, in changing order. The times are the best
of all repetitions; the machine's speed varies by 15% to 25% from minute to minute, so that single
ratios within that range say little about two versions that are close to each other.

| | verimon / verimon/old | verimon / verimon/prev |
|---|---|---|
| formulas both finish | 379 | 415 |
| CPU time: geometric mean | 0.67 | 0.97 |
| the same without the `state` group | 0.78 | 0.97 |
| the same without `state` and `aggstate` | 0.79 | 0.98 |
| CPU time: median | 0.87 | 0.98 |
| CPU time: more than 1.1x faster / slower | 254 / 1 | 58 / 12 |
| largest ratio | 1.18 (`frz-now250`) | 1.16 (`until-nu20`) |
| wall time: geometric mean | 0.67 | 0.97 |
| floors over 0.05 s (reading the log; their number last) | 0.81 (0.58 to 1.09; 43) | 1.00 (0.90 to 1.15; 43) |
| net CPU time (formulas with at least 0.05 s for both) | 0.62 (280) | 0.94 (307) |
| peak RSS: geometric mean | 1.47 (median +9.1 MB) | 1.02 (median +0.5 MB) |
| timeouts (5 s), none of `verimon` | 12 | 0 |
| verdict disagreements | 3, at the last time point only (below) | none |

Per group, the geometric mean of the CPU-time ratio over the formulas both finish, its extremes, and
the geometric mean of the ratio of the peak RSS, against `verimon/old` and then against
`verimon/prev`:

| group | both finish | CPU / old | smallest | largest | RSS / old | CPU / prev | smallest | largest | RSS / prev |
|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 0.87 | join-star 0.79 | join-swap 0.96 | 1.70 | 1.03 | join-first 0.98 | join-chain3 1.11 | 1.03 |
| join_scale | 5 | 0.85 | join-dom1000 0.79 | join-rate10 1.00 | 1.69 | 0.98 | join-dom50 0.91 | join-rate40 1.02 | 1.02 |
| cyclic | 8 | 0.45 | order-cross 0.09 | cyc4-dom50 1.07 | 1.21 | 0.99 | tri-uni 0.95 | cyc4-uni 1.03 | 1.04 |
| andnot | 8 | 0.88 | andnot-swap 0.82 | andnot-chain 0.99 | 1.70 | 1.05 | andnot-dom1000 0.91 | andnot-chain 1.14 | 1.02 |
| rel | 8 | 0.83 | rel-two 0.75 | rel-joinlt 1.01 | 1.66 | 0.97 | rel-lt 0.89 | rel-assign 1.07 | 1.02 |
| or_exists | 6 | 0.87 | exists-join 0.82 | exists-one 0.99 | 1.69 | 0.96 | or-filtered 0.90 | exists-one 1.01 | 1.03 |
| prevnext | 8 | 0.82 | next-unary 0.70 | prev-join3 0.87 | 1.69 | 0.97 | next-join 0.90 | next-unary 1.02 | 1.02 |
| once | 16 | 0.85 | once-raw20 0.68 | once-g5 0.96 | 1.45 | 0.94 | once-first5 0.81 | once-raw0 1.13 | 1.01 |
| once_exists | 5 | 0.78 | onceex-not5 0.74 | onceex-5 0.83 | 1.64 | 0.88 | onceex-not5 0.82 | onceex-not50 0.92 | 1.02 |
| once_scale | 4 | 0.89 | once-rate80 0.80 | once-rate10 0.94 | 1.63 | 0.93 | once-rate80 0.84 | once-dom1000 1.01 | 1.03 |
| since | 13 | 0.95 | since-u5 0.87 | since-u500 1.04 | 1.50 | 1.02 | since-u5 0.95 | since-bb5 1.10 | 1.02 |
| eventually | 8 | 0.89 | ev-raw5 0.76 | ev-g20 1.01 | 1.51 | 0.93 | ev-n500 0.85 | ev-raw5 1.04 | 1.03 |
| until | 6 | 0.93 | until-u5 0.83 | until-nu20 1.04 | 1.57 | 1.03 | until-bb5 0.99 | until-nu20 1.16 | 1.02 |
| burst | 9 | 0.88 | burst-p3 0.78 | burst-n2 0.96 | 1.43 | 0.93 | burst-p3 0.87 | burst-u1 1.02 | 1.01 |
| nested | 11 | 0.85 | nest-oo500 0.49 | nest-oo20 1.01 | 1.62 | 0.96 | nest-oo50 0.87 | nest-oo20 1.07 | 1.02 |
| agg | 8 | 0.85 | agg-nogroup 0.80 | agg-med 0.89 | 1.67 | 0.98 | agg-sum 0.90 | agg-min 1.04 | 1.02 |
| agg_once | 22 | 0.91 | aggonce-c2000 0.71 | aggonce-rate10 1.10 | 1.58 | 1.00 | aggonce-c5 0.91 | aggonce-rate10 1.13 | 1.01 |
| agg_fut | 5 | 0.92 | aggev-sum20 0.84 | aggev-cnt5 1.02 | 1.67 | 0.96 | aggev-sum20 0.92 | aggguard-cnt 1.00 | 1.02 |
| let | 4 | 0.88 | let-once 0.84 | let-nested 0.91 | 1.70 | 0.96 | let-neg 0.93 | let-nested 0.99 | 1.03 |
| wide | 8 | 0.82 | wide-once5 0.78 | wide-oncejoin 0.91 | 1.65 | 0.96 | wide-once50 0.87 | wide-oncejoin 1.02 | 1.02 |
| long | 12 | 0.87 | long-cnt10000 0.81 | long-g1000 0.96 | 1.47 | 0.92 | long-g10000 0.78 | long-cnt10000 1.03 | 1.02 |
| policy | 10 | 0.92 | pol-let 0.83 | pol-sincefut 1.06 | 1.58 | 0.95 | pol-chain 0.83 | pol-sincefutb 1.09 | 1.02 |
| match | 11 | 0.86 | match-pcnt 0.72 | match-pseq 0.97 | 1.65 | 0.99 | match-p50 0.93 | match-fburst 1.07 | 1.03 |
| andtrigger | 5 of 6 | 0.92 | atrig-narrow 0.88 | atrig-50 1.00 | 1.54 | 0.99 | atrig-narrow 0.90 | atrig-inf 1.04 | 1.02 |
| andrelease | 3 of 8 | 0.11 | arel-5 0.08 | arel-narrow 0.19 | 1.37 | 0.98 | arel-neg 0.92 | arel-b5 1.03 | 1.02 |
| frz | 30 | 0.93 | frz-relnest 0.49 | frz-now250 1.18 | 1.59 | 0.98 | frz-oncelb 0.87 | frz-until 1.07 | 1.02 |
| frz_rw | 10 of 11 | 0.79 | frzrw-ors 0.58 | frzrw-oncelb 1.08 | 1.18 | 0.99 | frzrw-large 0.91 | frzrw-once 1.07 | 1.02 |
| restrict | 9 | 0.20 | rst-since1-o 0.07 | rst-since0-d 0.79 | 0.29 | 0.98 | rst-until1 0.90 | rst-since0-o 1.08 | 1.02 |
| past_inf | 5 | 0.92 | inf-prev 0.85 | inf-agg 0.97 | 1.24 | 0.99 | inf-negsince 0.91 | inf-agg 1.06 | 1.01 |
| derived | 6 | 0.87 | der-true 0.79 | der-implies 0.92 | 1.69 | 0.95 | der-implies 0.88 | der-guardhist 1.00 | 1.02 |
| terms | 10 | 0.84 | term-mod 0.76 | term-mul 0.99 | 1.65 | 1.00 | term-mod 0.88 | term-neg 1.13 | 1.02 |
| agg_more | 10 | 0.91 | agg-empty 0.77 | agg-medonce 1.04 | 1.65 | 1.00 | agg-minev 0.90 | agg-avgonce 1.08 | 1.02 |
| vm_only | 16 | 0.86 | der-hist20 0.65 | lp-count 1.01 | 1.62 | 0.99 | lp-once 0.82 | lp-count 1.10 | 1.02 |
| probe | 7 | 0.89 | probe-once-b 0.85 | probe-since-c 1.03 | 1.32 | 0.94 | probe-let-c 0.87 | probe-ev50-c 1.07 | 1.00 |
| letrec | 0 of 22 | - | - | - | - | 0.98 | lr-reach1-let 0.89 | lr-cosucc-c100 1.08 | 1.01 |
| cstr | 6 | 0.64 | cstr-once50 0.36 | cstr-once50-in 0.93 | 1.47 | 0.95 | cstr-gonce50 0.86 | cstr-burst-u5 0.99 | 1.02 |
| ceq | 7 | 0.34 | ceq-varvar50 0.11 | ceq-once50-in 0.85 | 1.53 | 1.04 | ceq-ev5 0.95 | ceq-once50-in 1.12 | 1.03 |
| state | 41 of 42 | 0.20 | state-letpast 0.04 | state-two-f 1.06 | 1.37 | 0.95 | state-sat 0.82 | state-fraud-m 1.06 | 1.01 |
| aggstate | 10 of 16 | 0.48 | agg-cntor 0.05 | agg-cntonce 1.03 | 1.58 | 0.95 | agg-antimany 0.70 | agg-uses 1.08 | 1.00 |

### Against VeriMon 2.0

The largest gains are in `state` (`state-letpast` 2.20 s to 0.08 s, `state-fraud` 1.78 s to 0.12 s,
`state-negwins` 3.50 s to 0.14 s), where a window that changes slowly keeps indices, in `aggstate`
(`agg-cntor` 1.94 s to 0.10 s, `agg-few` 1.77 s to 0.25 s), where a table keeps its aggregations, in
`andrelease` (`arel-b5` 3.66 s to 0.31 s, `arel-5` 4.01 s to 0.31 s), where VeriMon 2.0 evaluated the
release by its bounded encoding, in `restrict` (`rst-since1-o` 2.54 s to 0.18 s), where the left
operand of a Since or Until restricts the right one, in `ceq` and `cstr`, whose equalities and
comparisons the preparation moves inward, and in `cyclic`. Elsewhere much of the gain is the log's
reading: the floors take 0.81 of the time. The largest ratios are 1.18 (`frz-now250`, 0.01 s), 1.10
(`aggonce-rate10`, 0.26 s to 0.29 s) and 1.09 (`frz-untillb` and `frz-until`, 0.03 and 0.02 s).

`verimon/old` does not finish 36 formulas, which `verimon` runs: the 22 of `letrec` (its parser has no
LETREC; at most 2.06 s, `lr-cosucc-c100` the longest), `arel-always` and `atrig-hist` (not monitorable
then; 0.21 and 0.22 s), and twelve that time out: `arel-20`, `arel-lb`, `arel-neg`, `arel-alpha`,
`frzrw-large`, `state-idle-key`, `agg-cntlet`, `agg-cntand`, `agg-antimany`, `agg-medlet` and
`agg-three` (0.13 to 0.76 s), and `agg-big` (4.41 s).

The peak RSS grows by a nearly constant amount (a median of 9.1 MB, at most 19.6 MB), most likely as
the binary's code and static data are larger, so the ratio is largest for the formulas that need
little memory (up to 1.80 for `state-ex-sel`, 18 MB to 33 MB) and small for those with large windows;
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

`verimon/prev` counted the tuples of a window in a red-black tree, and the tuples of tables with
arbitrary-precision integers. The change is small on most formulas: both versions finish all 415, with
a geometric mean of 0.97. It is largest where a window without a left operand is the main work, that
is in `once_exists` (0.88), `long` (0.92), `once_scale` (0.93), `eventually` (0.93) and `once` (0.94).
Single formulas that gain are `agg-antimany` (0.70), `long-g10000` (0.78, 1.54 s to 1.20 s),
`agg-cntand` (0.78), `agg-few` (0.81), `state-tri` (0.85) and `once-g500` (0.86, 1.62 s to 1.39 s).

Twelve formulas are 1.10x to 1.16x slower in these runs, such as `until-nu20` (0.67 s to 0.78 s) and
`andnot-chain` (0.27 s to 0.31 s), and the groups `andnot` and `ceq` have means of 1.05 and 1.04. We take this
for the machine's variation: when twelve of the formulas that looked slower ran again, 25 times and
alternating the versions, their mean was 1.005 (`until-nu20` 0.93, `andnot-chain` 0.97). In that run
`pol-sincefutb` (1.13), `once-raw0` (1.11), `aggonce-rate10` (1.07), `lp-count` (1.07) and `term-neg`
(1.03) were still slower, but Valgrind counts at most as many executed instructions for each of them
as before. The verdicts are all the same.

What is still read as a whole at every time point is an OR of two large windows whose aggregation is
read as a whole, and the result of an aggregation that is computed with its window: `agg-cntonce`
takes 3.71 s, `agg-cntlet`, the same with a name for the window, 0.21 s.

### Against MonPoly and VeriMon 1

`report_monpoly.md` and `ratios_monpoly.svg` compare the current VeriMon with MonPoly's own
algorithm, and `report_v1.md` and `ratios_v1.svg` with VeriMon 1 (`monpoly -verified`). MonPoly is
the `master` branch of its repository (025a1423), built with `dune build --profile release`; all are
compiled by OCaml 4.14.1 without flambda. The times against MonPoly's own algorithm are from the two
runs above, after which the 23 formulas that were more than 1.08x slower ran another 12 times.
Against VeriMon 1, the suite ran once with one worker (2711 s).

| CPU time | verimon / monpoly | verimon / monpoly-verified |
|---|---|---|
| formulas both finish | 350 | 221 |
| geometric mean | 0.56 | 0.19 |
| the same without `state` and `aggstate` | 0.63 | 0.19 |
| median | 0.70 | 0.20 |
| verimon faster | 312 | 221 |
| within 10% | 41 | none |
| more than 1.1x slower | 20 | none |
| more than 2x slower | none | none |
| timeouts (5 s) of the other system | 9 | 164 |
| not monitorable by the other system | 56 | 30 |
| verdict disagreements | none | 1 (below) |

MonPoly's own algorithm is faster where a window is small, changes fast or is read as a whole at
every time point. The largest ratios are those of `agg-avguses` (1.82, 1.17 s to 2.13 s, averages of
floats, which VeriMon computes from all tuples), `frz-neglag` (1.78, 0.08 s to 0.15 s), `state-tri`
(1.73, 0.29 s to 0.50 s), `pol-sincefutb` (1.62, 0.82 s to 1.32 s), `state-notex-f` (1.59) and
`state-perm-f` (1.57); every other formula is at most 1.33x. The gains are largest for `frz-nested`
(0.02) and for the slowly changing windows of the `state` and `aggstate` groups (0.03 to 0.06 for 12
formulas, such as `state-fraud`, 3.50 s to 0.12 s). MonPoly times out on nine formulas:
`state-orwins` and `state-negwins` (0.16 and 0.14 s for VeriMon), `agg-cntlet`, `agg-cntand`,
`agg-antimany`, `agg-medlet` and `agg-three` (0.21 to 0.50 s), and `agg-cntonce` and `agg-big` (3.7
and 4.4 s). It does not monitor the `letrec` and `vm_only` groups, all but one formula each of
`andtrigger` and `andrelease`, `rst-since1`, `rst-until1`, `frz-relnest`, `frzrw-ors`,
`state-letpast` and `state-letpast-m`, which VeriMon runs in 0.01 to 2.2 s.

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
