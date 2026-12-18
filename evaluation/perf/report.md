# Performance suite: verimon/old vs verimon

336 formulas, 35 families; 3 repetitions (best of), timeout 5 s per run, 2 workers; wall time 617 s (budget 1800 s).

## Floors and net times

A formula's floor is the CPU time of a formula that reads the same log and the events of the same predicates and outputs nothing; net = CPU time - floor is what its operators cost (net times below 0.05 s are mostly noise).

| floor | formula | verimon/old CPU s | verimon CPU s | formulas |
|---|---|---|---|---|
| floor~base~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.223 | 0.160 | 60 |
| floor~base~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.273 | 0.228 | 76 |
| floor~base~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.270 | 0.206 | 35 |
| floor~base~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.315 | 0.251 | 1 |
| floor~base~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.207 | 0.177 | 26 |
| floor~base~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.207 | 0.178 | 3 |
| floor~base~B | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.205 | 0.162 | 1 |
| floor~base~B+C | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.217 | 0.162 | 10 |
| floor~base~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.139 | 0.102 | 11 |
| floor~base~D | `(EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.130 | 0.101 | 10 |
| floor~base~none | `FALSE` | 0.113 | 0.082 | 0 |
| floor~burst~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.272 | 0.213 | 11 |
| floor~burst~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.286 | 0.250 | 2 |
| floor~burst~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.219 | 0.183 | 1 |
| floor~burst~none | `FALSE` | 0.126 | 0.089 | 0 |
| floor~chain100~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 5 |
| floor~chain100~none | `FALSE` | 0.003 | 0.005 | 0 |
| floor~chain200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.005 | 1 |
| floor~chain200~none | `FALSE` | 0.004 | 0.006 | 0 |
| floor~chain4000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.008 | 0.011 | 2 |
| floor~chain4000~none | `FALSE` | 0.004 | 0.005 | 0 |
| floor~chain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 4 |
| floor~chain400~none | `FALSE` | 0.004 | 0.005 | 0 |
| floor~dom1000~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.196 | 0.147 | 1 |
| floor~dom1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.262 | 0.211 | 3 |
| floor~dom1000~none | `FALSE` | 0.109 | 0.077 | 0 |
| floor~dom50~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.181 | 0.154 | 3 |
| floor~dom50~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.266 | 0.211 | 3 |
| floor~dom50~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.133 | 0.084 | 1 |
| floor~dom50~none | `FALSE` | 0.114 | 0.076 | 0 |
| floor~gchain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.005 | 0.008 | 2 |
| floor~gchain400~none | `FALSE` | 0.004 | 0.005 | 0 |
| floor~grow~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.005 | 0.007 | 3 |
| floor~grow~none | `FALSE` | 0.004 | 0.006 | 0 |
| floor~iso100k~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.135 | 0.126 | 1 |
| floor~iso100k~none | `FALSE` | 0.021 | 0.020 | 0 |
| floor~long~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.224 | 0.181 | 3 |
| floor~long~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.318 | 0.290 | 6 |
| floor~long~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.262 | 0.230 | 1 |
| floor~long~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.162 | 0.121 | 2 |
| floor~long~none | `FALSE` | 0.167 | 0.108 | 0 |
| floor~miss~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.033 | 0.032 | 1 |
| floor~miss~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.042 | 0.043 | 1 |
| floor~miss~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.058 | 0.051 | 1 |
| floor~miss~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.042 | 0.037 | 4 |
| floor~miss~none | `FALSE` | 0.025 | 0.019 | 0 |
| floor~rand200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 4 |
| floor~rand200~none | `FALSE` | 0.003 | 0.005 | 0 |
| floor~rate10~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.057 | 0.048 | 1 |
| floor~rate10~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.073 | 0.070 | 2 |
| floor~rate10~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.082 | 0.081 | 1 |
| floor~rate10~none | `FALSE` | 0.039 | 0.025 | 0 |
| floor~rate80~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.384 | 0.318 | 1 |
| floor~rate80~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.509 | 0.466 | 2 |
| floor~rate80~none | `FALSE` | 0.211 | 0.149 | 0 |
| floor~tp1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.048 | 0.047 | 1 |
| floor~tp1000~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.039 | 0.035 | 2 |
| floor~tp1000~none | `FALSE` | 0.024 | 0.020 | 0 |
| floor~tp250~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.017 | 0.021 | 1 |
| floor~tp250~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.014 | 0.014 | 4 |
| floor~tp250~none | `FALSE` | 0.010 | 0.009 | 0 |
| floor~tp500~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.026 | 0.025 | 1 |
| floor~tp500~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.027 | 0.028 | 3 |
| floor~tp500~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.025 | 0.022 | 18 |
| floor~tp500~none | `FALSE` | 0.016 | 0.014 | 0 |

verimon/old: the floor is a median 57% of a formula's CPU time; more than half on 171 of 308 formulas, more than 80% on 82; the net time is at least 0.05 s on 222.

verimon: the floor is a median 50% of a formula's CPU time; more than half on 167 of 336 formulas, more than 80% on 72; the net time is at least 0.05 s on 236.

verimon/verimon/old: geometric mean of the net CPU times 0.95 over the 208 formulas with a net time of at least 0.05 s for both (median 1.01); of the floors, 0.94.

## verimon against verimon/old

| | verimon/old | verimon |
|---|---|---|
| ok | 308 | 336 |
| timeout | 4 | 0 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 308 formulas both finish: geometric mean of verimon/verimon/old = **0.85**, median 0.90, 251 where verimon is faster, 139 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/old = **0.85**, median 0.90.
Peak RSS: geometric mean of verimon/verimon/old = **1.49**, median 1.55, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.83 | 0.75 | 0.90 | 0.83 | 1.60 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.92 | 0.79 | 1.11 | 0.92 | 1.58 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.83 | 0.75 | 0.91 | 0.85 | 1.60 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.80 | 0.63 | 0.94 | 0.80 | 1.56 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.86 | 0.71 | 0.95 | 0.87 | 1.59 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.79 | 0.64 | 0.89 | 0.82 | 1.59 | 0 | 0 | 0 |
| once | 16 | 16 | 0.93 | 0.66 | 1.19 | 0.93 | 1.38 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.76 | 0.64 | 0.87 | 0.77 | 1.55 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.90 | 0.75 | 1.04 | 0.91 | 1.53 | 0 | 0 | 0 |
| since | 13 | 13 | 0.96 | 0.77 | 1.13 | 0.95 | 1.41 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.96 | 0.79 | 1.12 | 0.97 | 1.43 | 0 | 0 | 0 |
| until | 6 | 6 | 0.90 | 0.80 | 0.98 | 0.89 | 1.47 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.97 | 0.75 | 1.16 | 0.97 | 1.36 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.99 | 0.92 | 1.13 | 0.98 | 1.52 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.85 | 0.59 | 1.15 | 0.86 | 1.61 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.90 | 0.63 | 1.10 | 0.90 | 1.49 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.91 | 0.80 | 1.06 | 0.90 | 1.57 | 0 | 0 | 0 |
| let | 4 | 4 | 0.82 | 0.73 | 0.90 | 0.84 | 1.60 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.87 | 0.66 | 0.96 | 0.86 | 1.55 | 0 | 0 | 0 |
| long | 12 | 12 | 0.96 | 0.75 | 1.09 | 0.95 | 1.40 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.95 | 0.79 | 1.17 | 0.96 | 1.49 | 0 | 0 | 0 |
| match | 11 | 11 | 0.83 | 0.65 | 1.12 | 0.82 | 1.55 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.94 | 0.84 | 1.02 | 0.90 | 1.46 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.10 | 0.07 | 0.19 | 0.10 | 1.29 | 4 | 0 | 0 |
| frz | 29 | 29 | 0.94 | 0.56 | 1.15 | 0.96 | 1.53 | 0 | 0 | 0 |
| frz_rw | 8 | 8 | 0.82 | 0.70 | 0.90 | 0.82 | 1.45 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.88 | 0.77 | 0.99 | 0.91 | 1.19 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.84 | 0.67 | 0.95 | 0.84 | 1.59 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.80 | 0.60 | 1.02 | 0.81 | 1.56 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.89 | 0.75 | 1.05 | 0.90 | 1.56 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.83 | 0.66 | 1.04 | 0.84 | 1.53 | 0 | 0 | 0 |
| probe | 7 | 7 | 1.01 | 0.88 | 1.11 | 1.00 | 1.28 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.68 | 0.46 | 1.01 | 0.68 | 1.38 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.33 | 0.10 | 0.84 | 0.34 | 1.44 | 0 | 0 | 0 |

### Where verimon is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | 1.40 | 1.66 | 1.19 |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 0.29 | 0.33 | 1.17 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.75 | 2.02 | 1.16 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.01 | 0.02 | 1.15 |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 0.34 | 0.39 | 1.15 |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.63 | 0.72 | 1.15 |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.47 | 0.54 | 1.14 |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 0.49 | 0.55 | 1.13 |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 0.49 | 0.56 | 1.13 |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.26 | 0.29 | 1.12 |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | 1.92 | 2.14 | 1.12 |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 0.19 | 0.21 | 1.11 |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 0.57 | 0.64 | 1.11 |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | 1.14 | 1.27 | 1.11 |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | 0.97 | 1.07 | 1.11 |

### Where verimon is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.48 | 0.31 | 0.07 |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.53 | 0.38 | 0.08 |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.43 | 0.15 | 0.10 |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.09 | 0.16 | 0.15 |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.41 | 0.45 | 0.19 |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 0.35 | 0.11 | 0.32 |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 0.47 | 0.17 | 0.37 |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 0.42 | 0.18 | 0.42 |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | 2.55 | 1.18 | 0.46 |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.04 | 0.02 | 0.56 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.29 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.45 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.62 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.79 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.97 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.25 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.08 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.36 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.27 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.37 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.95 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 2.35 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.59 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.33 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.66 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.64 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.24 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.28 s |

## All formulas

Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.

| name | log | formula | verimon/old s | verimon/old CPU s | verimon/old net s | verimon/old MB | verimon s | verimon CPU s | verimon net s | verimon MB | ratio | agree | why |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| join-both | base | `A(x,y) AND B(x,y)` | 0.31 | 0.28 | 0.01 | 13 | 0.24 | 0.23 | 0.00 | 21 | 0.78 | yes | equi-join on both columns: a set intersection |
| join-one | base | `A(x,y) AND B(y,z)` | 0.36 | 0.34 | 0.07 | 13 | 0.29 | 0.28 | 0.05 | 21 | 0.80 | yes | one shared column, the common case |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.31 | 0.29 | 0.02 | 13 | 0.26 | 0.26 | 0.03 | 21 | 0.84 | yes | both columns shared, permuted: the index must reorder |
| join-first | base | `A(x,y) AND B(z,x)` | 0.34 | 0.34 | 0.07 | 13 | 0.31 | 0.30 | 0.08 | 21 | 0.90 | yes | shared column in different positions |
| join-chain3 | base | `A(x,y) AND B(y,z) AND C(z)` | 0.34 | 0.34 | 0.07 | 13 | 0.30 | 0.29 | 0.09 | 21 | 0.89 | yes | a chain closed by a unary filter |
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | 0.33 | 0.33 | 0.05 | 13 | 0.29 | 0.29 | 0.06 | 21 | 0.87 | yes | four-way chain: the multi-way join |
| join-ternary | base | `A(x,y) AND D(y,z,w)` | 0.25 | 0.24 | 0.03 | 13 | 0.21 | 0.20 | 0.02 | 21 | 0.84 | yes | binary with ternary |
| join-self3 | base | `D(x,y,z) AND D(z,y,x)` | 0.15 | 0.14 | 0.01 | 13 | 0.11 | 0.11 | 0.00 | 20 | 0.75 | yes | ternary self-join, all columns permuted |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.27 | 0.26 | -0.01 | 13 | 0.21 | 0.21 | 0.00 | 21 | 0.78 | yes | intersection with unary filters on both columns |
| join-rate10 | rate10 | `A(x,y) AND B(y,z)` | 0.08 | 0.08 | 0.01 | 13 | 0.07 | 0.07 | 0.00 | 20 | 0.87 | yes | 10 events per predicate per time point |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 0.34 | 0.34 | 0.07 | 13 | 0.28 | 0.28 | 0.05 | 21 | 0.83 | yes | 40 (the base log) |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 0.57 | 0.57 | 0.06 | 14 | 0.64 | 0.62 | 0.16 | 21 | 1.11 | yes | 80: result size grows with the square of the rate |
| join-dom50 | dom50 | `A(x,y) AND B(y,z)` | 0.33 | 0.33 | 0.06 | 13 | 0.35 | 0.33 | 0.12 | 21 | 1.06 | yes | small domain: many matches per key |
| join-dom1000 | dom1000 | `A(x,y) AND B(y,z)` | 0.32 | 0.31 | 0.04 | 13 | 0.25 | 0.25 | 0.04 | 21 | 0.79 | yes | large domain: few matches, more distinct keys |
| andnot-both | base | `A(x,y) AND NOT B(x,y)` | 0.30 | 0.29 | 0.02 | 13 | 0.25 | 0.25 | 0.02 | 21 | 0.83 | yes | difference on both columns |
| andnot-one | base | `A(x,y) AND NOT C(x)` | 0.24 | 0.23 | 0.02 | 13 | 0.22 | 0.21 | 0.03 | 21 | 0.91 | yes | anti-join on one column |
| andnot-swap | base | `A(x,y) AND NOT B(y,x)` | 0.34 | 0.34 | 0.06 | 13 | 0.26 | 0.26 | 0.03 | 21 | 0.75 | yes | permuted |
| andnot-exists | base | `A(x,y) AND NOT (EXISTS z. B(x,z))` | 0.31 | 0.31 | 0.03 | 13 | 0.27 | 0.27 | 0.04 | 21 | 0.88 | yes | projection, then anti-join |
| andnot-wide | base | `D(x,y,z) AND NOT A(x,y)` | 0.23 | 0.22 | 0.01 | 13 | 0.18 | 0.17 | -0.01 | 21 | 0.78 | yes | ternary minus binary |
| andnot-chain | base | `A(x,y) AND B(y,z) AND NOT A(z,x)` | 0.37 | 0.34 | 0.07 | 13 | 0.33 | 0.33 | 0.10 | 21 | 0.90 | yes | anti-join after a join |
| andnot-dom50 | dom50 | `A(x,y) AND NOT B(x,y)` | 0.32 | 0.30 | 0.03 | 13 | 0.25 | 0.24 | 0.03 | 21 | 0.77 | yes | small domain: most tuples are removed |
| andnot-dom1000 | dom1000 | `A(x,y) AND NOT B(x,y)` | 0.31 | 0.30 | 0.04 | 13 | 0.26 | 0.25 | 0.04 | 21 | 0.85 | yes | large domain: almost nothing is removed |
| rel-lt | base | `A(x,y) AND x < y` | 0.24 | 0.22 | 0.00 | 13 | 0.19 | 0.18 | 0.02 | 20 | 0.81 | yes | a filter that keeps half |
| rel-eq | base | `A(x,y) AND x = y` | 0.21 | 0.19 | -0.03 | 13 | 0.13 | 0.13 | -0.03 | 20 | 0.63 | yes | a filter that keeps almost nothing |
| rel-const | base | `A(x,y) AND x < 20` | 0.18 | 0.17 | -0.05 | 13 | 0.17 | 0.16 | -0.00 | 20 | 0.94 | yes | constant bound |
| rel-notlt | base | `A(x,y) AND NOT x < y` | 0.23 | 0.22 | -0.01 | 13 | 0.18 | 0.17 | 0.01 | 20 | 0.78 | yes | negated constraint |
| rel-assign | base | `A(x,y) AND z = x + y` | 0.23 | 0.23 | 0.01 | 13 | 0.18 | 0.18 | 0.02 | 20 | 0.76 | yes | an assignment adds a column |
| rel-assign2 | base | `A(x,y) AND B(y,z) AND w = x + z` | 0.36 | 0.34 | 0.07 | 13 | 0.30 | 0.29 | 0.06 | 21 | 0.83 | yes | assignment after a join |
| rel-joinlt | base | `A(x,y) AND B(y,z) AND x < z` | 0.36 | 0.35 | 0.07 | 13 | 0.31 | 0.30 | 0.07 | 21 | 0.87 | yes | constraint across a join |
| rel-two | base | `A(x,y) AND x < y AND y < 100` | 0.22 | 0.21 | -0.01 | 13 | 0.18 | 0.17 | 0.01 | 20 | 0.83 | yes | two constraints |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.35 | 0.34 | 0.07 | 13 | 0.31 | 0.29 | 0.06 | 21 | 0.88 | yes | union |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.36 | 0.34 | 0.07 | 13 | 0.31 | 0.30 | 0.07 | 21 | 0.87 | yes | union of filtered operands |
| exists-one | base | `EXISTS y. A(x,y)` | 0.27 | 0.26 | 0.04 | 13 | 0.24 | 0.23 | 0.07 | 20 | 0.88 | yes | projection |
| exists-join | base | `(EXISTS x. A(x,y)) AND B(y,z)` | 0.33 | 0.33 | 0.05 | 13 | 0.29 | 0.29 | 0.06 | 21 | 0.87 | yes | projection feeding a join |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.33 | 0.31 | 0.04 | 13 | 0.32 | 0.31 | 0.10 | 21 | 0.95 | yes | quantifier over a join, guarded |
| exists-wide | base | `(EXISTS z. D(x,y,z)) AND NOT A(x,y)` | 0.26 | 0.24 | 0.03 | 13 | 0.19 | 0.18 | 0.01 | 21 | 0.71 | yes | projection of a ternary, then anti-join |
| prev-unary | base | `PREV[0,1] C(x)` | 0.17 | 0.15 | 0.01 | 13 | 0.11 | 0.11 | 0.00 | 19 | 0.64 | yes | one time point back |
| next-unary | base | `NEXT[0,1] C(x)` | 0.15 | 0.14 | 0.01 | 13 | 0.12 | 0.11 | 0.01 | 19 | 0.76 | yes | one time point ahead: a one-step buffer |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.35 | 0.32 | 0.04 | 13 | 0.29 | 0.29 | 0.06 | 21 | 0.85 | yes | joined with the previous table |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.33 | 0.32 | 0.05 | 13 | 0.29 | 0.27 | 0.04 | 21 | 0.88 | yes | joined with the next table |
| prev-first | base | `A(x,y) AND NOT PREV[0,1] A(x,y)` | 0.26 | 0.24 | 0.02 | 13 | 0.23 | 0.22 | 0.06 | 21 | 0.89 | yes | tuples new since the previous time point |
| prev-join3 | base | `A(x,y) AND PREV[0,1] (B(x,z) AND C(z))` | 0.34 | 0.31 | 0.04 | 13 | 0.26 | 0.25 | 0.04 | 21 | 0.75 | yes | Prev of a join |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.30 | 0.28 | 0.00 | 13 | 0.25 | 0.24 | 0.02 | 21 | 0.82 | yes | previous time point with the same timestamp |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.31 | 0.29 | 0.02 | 13 | 0.23 | 0.23 | 0.02 | 21 | 0.75 | yes | next time point with the same timestamp |
| once-raw0 | base | `ONCE[0,0] C(x)` | 0.16 | 0.16 | 0.02 | 13 | 0.11 | 0.11 | 0.00 | 20 | 0.66 | yes | the current time point only |
| once-raw5 | base | `ONCE[0,5] C(x)` | 0.22 | 0.21 | 0.07 | 13 | 0.15 | 0.14 | 0.04 | 21 | 0.66 | yes | unguarded, small predicate: the verdict is the window |
| once-raw20 | base | `ONCE[0,20] C(x)` | 0.20 | 0.19 | 0.05 | 13 | 0.22 | 0.19 | 0.09 | 21 | 1.11 | yes | window of 200 tuples, at most 200 distinct |
| once-g1 | base | `A(x,y) AND ONCE[0,1] B(x,y)` | 0.46 | 0.45 | 0.17 | 14 | 0.42 | 0.39 | 0.16 | 21 | 0.90 | yes | guarded: the window is probed, not printed |
| once-g5 | base | `A(x,y) AND ONCE[0,5] B(x,y)` | 0.52 | 0.51 | 0.24 | 14 | 0.54 | 0.51 | 0.28 | 22 | 1.03 | yes | 240 tuples in the window |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.84 | 0.80 | 0.53 | 16 | 0.90 | 0.87 | 0.65 | 24 | 1.07 | yes | 2000 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.74 | 1.69 | 1.42 | 35 | 1.65 | 1.62 | 1.39 | 43 | 0.95 | yes | 20000: half of the 40000 possible tuples |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | 1.40 | 1.39 | 1.12 | 85 | 1.66 | 1.55 | 1.32 | 92 | 1.19 | yes | the window saturates: every tuple has been seen |
| once-first5 | base | `A(x,y) AND NOT ONCE[1,5] A(x,y)` | 0.67 | 0.64 | 0.42 | 14 | 0.59 | 0.55 | 0.39 | 22 | 0.89 | yes | first occurrence within the window |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | 0.91 | 0.88 | 0.66 | 16 | 0.87 | 0.81 | 0.65 | 24 | 0.95 | yes |  |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | 1.76 | 1.68 | 1.45 | 36 | 1.52 | 1.51 | 1.35 | 44 | 0.87 | yes |  |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | 0.91 | 0.88 | 0.68 | 15 | 0.87 | 0.86 | 0.68 | 23 | 0.95 | yes | positive lower bound: entries wait before they count |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | 0.85 | 0.83 | 0.62 | 26 | 0.80 | 0.80 | 0.62 | 34 | 0.94 | yes | a long wait, a short window |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | 1.21 | 1.18 | 0.90 | 88 | 1.18 | 1.13 | 0.90 | 92 | 0.97 | yes | unbounded: the window only grows |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | 0.97 | 0.92 | 0.70 | 79 | 1.07 | 1.01 | 0.85 | 89 | 1.11 | yes | first occurrence ever |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | 1.04 | 0.98 | 0.70 | 16 | 0.93 | 0.86 | 0.63 | 24 | 0.89 | yes | half-open interval |
| onceex-5 | base | `C(x) AND (EXISTS y. ONCE[0,5] A(x,y))` | 0.52 | 0.50 | 0.29 | 13 | 0.34 | 0.33 | 0.15 | 21 | 0.64 | yes | the window is projected before the guard applies |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | 0.48 | 0.45 | 0.24 | 14 | 0.41 | 0.40 | 0.22 | 22 | 0.87 | yes |  |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | 0.52 | 0.46 | 0.25 | 15 | 0.34 | 0.33 | 0.15 | 22 | 0.65 | yes |  |
| onceex-not5 | base | `C(x) AND NOT (EXISTS y. ONCE[1,5] A(x,y))` | 0.46 | 0.46 | 0.25 | 14 | 0.40 | 0.37 | 0.19 | 21 | 0.87 | yes | negated |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | 0.44 | 0.42 | 0.22 | 15 | 0.36 | 0.33 | 0.15 | 22 | 0.81 | yes |  |
| once-rate10 | rate10 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.17 | 0.16 | 0.08 | 14 | 0.13 | 0.12 | 0.05 | 21 | 0.75 | yes | 200 tuples in the window |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | 1.78 | 1.70 | 1.19 | 16 | 1.66 | 1.59 | 1.13 | 24 | 0.93 | yes | 1600 |
| once-dom50 | dom50 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.67 | 0.65 | 0.39 | 15 | 0.70 | 0.67 | 0.46 | 23 | 1.04 | yes | 2500 possible tuples: the window nearly saturates |
| once-dom1000 | dom1000 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.71 | 0.68 | 0.41 | 15 | 0.65 | 0.62 | 0.41 | 23 | 0.91 | yes | a million possible: every tuple new |
| since-bb5 | base | `A(x,y) SINCE[0,5] B(x,y)` | 0.45 | 0.42 | 0.14 | 14 | 0.40 | 0.38 | 0.15 | 21 | 0.89 | yes | both binary: the left operand must hold at every time point |
| since-bb50 | base | `A(x,y) SINCE[0,50] B(x,y)` | 0.53 | 0.47 | 0.19 | 15 | 0.49 | 0.42 | 0.20 | 23 | 0.94 | yes |  |
| since-bb500 | base | `A(x,y) SINCE[0,500] B(x,y)` | 0.50 | 0.47 | 0.20 | 26 | 0.47 | 0.43 | 0.20 | 33 | 0.94 | yes |  |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 0.50 | 0.49 | 0.22 | 14 | 0.49 | 0.42 | 0.21 | 22 | 0.97 | yes | unary left operand |
| since-u50 | base | `B(x,y) AND (C(x) SINCE[0,50] A(x,y))` | 0.55 | 0.51 | 0.24 | 15 | 0.50 | 0.47 | 0.27 | 23 | 0.91 | yes |  |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 0.49 | 0.46 | 0.19 | 26 | 0.55 | 0.53 | 0.32 | 33 | 1.13 | yes |  |
| since-nu5 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,5] A(x,y))` | 0.71 | 0.71 | 0.44 | 14 | 0.70 | 0.70 | 0.49 | 22 | 0.99 | yes | negated unary left operand |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 0.94 | 0.89 | 0.62 | 16 | 0.88 | 0.86 | 0.65 | 23 | 0.94 | yes |  |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | 1.01 | 0.99 | 0.72 | 26 | 0.97 | 0.92 | 0.72 | 34 | 0.96 | yes |  |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | 0.74 | 0.71 | 0.44 | 14 | 0.70 | 0.69 | 0.48 | 22 | 0.95 | yes | negated binary left operand |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | 1.17 | 1.10 | 0.83 | 15 | 1.27 | 1.22 | 1.02 | 23 | 1.08 | yes |  |
| since-lb | base | `A(x,y) SINCE[2,500] B(x,y)` | 0.56 | 0.55 | 0.28 | 26 | 0.57 | 0.54 | 0.31 | 33 | 1.02 | yes | positive lower bound |
| since-inf | base | `C(x) SINCE[5,*) A(x,y)` | 0.48 | 0.47 | 0.27 | 46 | 0.37 | 0.36 | 0.18 | 54 | 0.77 | yes | unbounded |
| ev-g1 | base | `A(x,y) AND EVENTUALLY[0,1] B(x,y)` | 0.49 | 0.47 | 0.19 | 14 | 0.50 | 0.48 | 0.26 | 21 | 1.01 | yes | one time point of delay |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 0.83 | 0.80 | 0.53 | 16 | 0.84 | 0.79 | 0.56 | 24 | 1.02 | yes | verdicts delayed by 20 time points |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 2.20 | 2.09 | 1.82 | 47 | 2.39 | 2.29 | 2.06 | 55 | 1.09 | yes | 500 time points buffered |
| ev-n1 | base | `A(x,y) AND NOT EVENTUALLY[0,1] B(x,y)` | 0.57 | 0.54 | 0.27 | 14 | 0.55 | 0.53 | 0.31 | 21 | 0.97 | yes | negated (the P2 shape) |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 0.89 | 0.85 | 0.58 | 16 | 0.81 | 0.80 | 0.57 | 24 | 0.91 | yes |  |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | 1.92 | 1.90 | 1.63 | 48 | 2.14 | 2.11 | 1.88 | 56 | 1.12 | yes |  |
| ev-raw5 | base | `EVENTUALLY[0,5] C(x)` | 0.20 | 0.20 | 0.06 | 13 | 0.17 | 0.16 | 0.06 | 21 | 0.82 | yes | unguarded, small predicate |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | 0.48 | 0.45 | 0.24 | 14 | 0.38 | 0.38 | 0.20 | 22 | 0.79 | yes | quantifier over the future window |
| until-bb5 | base | `A(x,y) UNTIL[0,5] B(x,y)` | 0.45 | 0.42 | 0.15 | 14 | 0.44 | 0.41 | 0.18 | 22 | 0.98 | yes | both binary |
| until-bb50 | base | `A(x,y) UNTIL[0,50] B(x,y)` | 0.50 | 0.47 | 0.20 | 16 | 0.44 | 0.40 | 0.17 | 23 | 0.89 | yes |  |
| until-bb500 | base | `A(x,y) UNTIL[0,500] B(x,y)` | 0.58 | 0.53 | 0.26 | 30 | 0.47 | 0.46 | 0.23 | 37 | 0.80 | yes |  |
| until-u5 | base | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.49 | 0.45 | 0.18 | 14 | 0.43 | 0.39 | 0.19 | 22 | 0.88 | yes | unary left operand |
| until-u50 | base | `B(x,y) AND (C(x) UNTIL[0,50] A(x,y))` | 0.53 | 0.52 | 0.25 | 16 | 0.52 | 0.47 | 0.27 | 24 | 0.97 | yes |  |
| until-nu20 | base | `B(x,y) AND ((NOT C(x)) UNTIL[0,20] A(x,y))` | 1.10 | 1.04 | 0.77 | 16 | 0.96 | 0.91 | 0.71 | 24 | 0.87 | yes | negated unary left operand |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 0.82 | 0.80 | 0.53 | 17 | 0.73 | 0.73 | 0.51 | 26 | 0.89 | yes | the same timestamp only: 60 time points |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | 1.10 | 1.09 | 0.82 | 23 | 1.05 | 1.03 | 0.81 | 31 | 0.96 | yes | 180 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.75 | 1.69 | 1.42 | 43 | 2.02 | 1.95 | 1.73 | 46 | 1.16 | yes | 660 time points buffered under the conjunction |
| burst-p2 | burst | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,5] C(y)` | 0.30 | 0.29 | 0.07 | 17 | 0.32 | 0.28 | 0.10 | 25 | 1.07 | yes | the P2 policy shape |
| burst-u1 | burst | `A(x,y) UNTIL[0,1] B(x,y)` | 0.44 | 0.42 | 0.15 | 16 | 0.41 | 0.39 | 0.18 | 23 | 0.93 | yes | Until over 120 time points |
| burst-u5 | burst | `A(x,y) UNTIL[0,5] B(x,y)` | 0.48 | 0.44 | 0.17 | 20 | 0.47 | 0.45 | 0.24 | 28 | 0.97 | yes |  |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.47 | 0.47 | 0.18 | 24 | 0.54 | 0.51 | 0.26 | 33 | 1.14 | yes | unary left operand |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | 1.47 | 1.42 | 1.15 | 22 | 1.44 | 1.37 | 1.16 | 32 | 0.98 | yes | the past on the same log, for comparison |
| burst-p3 | burst | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.50 | 0.46 | 0.19 | 24 | 0.38 | 0.37 | 0.16 | 31 | 0.75 | yes | the P3 policy shape |
| nest-oo5 | base | `A(x,y) AND ONCE[0,5] (B(y,z) AND ONCE[0,5] C(z))` | 0.47 | 0.47 | 0.20 | 14 | 0.45 | 0.43 | 0.22 | 21 | 0.94 | yes | a window over a window |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | 1.14 | 1.08 | 0.81 | 15 | 1.27 | 1.21 | 1.01 | 23 | 1.11 | yes |  |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | 2.54 | 2.41 | 2.14 | 16 | 2.34 | 2.24 | 2.03 | 24 | 0.92 | yes |  |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | 0.72 | 0.69 | 0.61 | 15 | 0.70 | 0.70 | 0.62 | 23 | 0.97 | yes | a long outer window, on the thin log |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | 1.21 | 1.15 | 0.88 | 15 | 1.18 | 1.15 | 0.94 | 23 | 0.97 | yes | future over past |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | 1.25 | 1.17 | 0.90 | 16 | 1.18 | 1.14 | 0.93 | 24 | 0.95 | yes | past over future |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | 1.04 | 1.03 | 0.76 | 16 | 0.95 | 0.95 | 0.74 | 24 | 0.92 | yes | a window as the left operand of Since |
| nest-notso | base | `A(x,y) AND NOT ((B(x,y) SINCE[0,20] A(x,y)) AND ONCE[0,20] C(y))` | 0.57 | 0.56 | 0.29 | 14 | 0.60 | 0.54 | 0.34 | 22 | 1.04 | yes | negated Since |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 0.49 | 0.48 | 0.21 | 14 | 0.56 | 0.51 | 0.31 | 22 | 1.13 | yes | anti-join with a Since |
| nest-notuntil | base | `A(x,y) AND NOT (C(x) UNTIL[0,20] B(x,y))` | 0.57 | 0.54 | 0.27 | 15 | 0.55 | 0.53 | 0.32 | 23 | 0.97 | yes | anti-join with an Until |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | 1.44 | 1.43 | 1.15 | 19 | 1.38 | 1.35 | 1.12 | 28 | 0.96 | yes | last occurrence: past and future together |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 0.34 | 0.33 | 0.11 | 13 | 0.39 | 0.37 | 0.22 | 21 | 1.15 | yes | grouped count, about 200 groups |
| agg-sum | base | `r <- SUM y; x A(x,y)` | 0.34 | 0.33 | 0.10 | 13 | 0.24 | 0.23 | 0.07 | 21 | 0.69 | yes |  |
| agg-min | base | `r <- MIN y; x A(x,y)` | 0.30 | 0.28 | 0.06 | 13 | 0.30 | 0.28 | 0.12 | 21 | 1.00 | yes |  |
| agg-max | base | `r <- MAX y; x A(x,y)` | 0.33 | 0.31 | 0.09 | 13 | 0.26 | 0.26 | 0.10 | 21 | 0.80 | yes |  |
| agg-avg | base | `r <- AVG y; x A(x,y)` | 0.57 | 0.55 | 0.32 | 14 | 0.50 | 0.50 | 0.34 | 22 | 0.87 | yes |  |
| agg-med | base | `r <- MED y; x A(x,y)` | 0.53 | 0.52 | 0.29 | 14 | 0.52 | 0.51 | 0.35 | 22 | 0.98 | yes | the median needs the whole group |
| agg-nogroup | base | `r <- CNT y A(x,y)` | 0.29 | 0.28 | 0.06 | 13 | 0.17 | 0.17 | 0.01 | 21 | 0.59 | yes | one group |
| agg-join | base | `r <- CNT z; x (A(x,y) AND B(y,z))` | 0.42 | 0.39 | 0.12 | 13 | 0.37 | 0.35 | 0.12 | 21 | 0.88 | yes | aggregation of a join |
| aggonce-cnt5 | base | `r <- CNT y; x ONCE[0,5] A(x,y)` | 0.68 | 0.66 | 0.44 | 14 | 0.65 | 0.63 | 0.47 | 22 | 0.95 | yes | grouped count of the window |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | 1.06 | 1.01 | 0.79 | 16 | 1.00 | 0.95 | 0.79 | 23 | 0.95 | yes |  |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | 1.54 | 1.52 | 1.30 | 31 | 1.50 | 1.47 | 1.31 | 39 | 0.98 | yes |  |
| aggonce-sum5 | base | `r <- SUM y; x ONCE[0,5] A(x,y)` | 0.67 | 0.64 | 0.42 | 14 | 0.63 | 0.58 | 0.42 | 22 | 0.94 | yes |  |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | 0.98 | 0.93 | 0.71 | 16 | 0.95 | 0.90 | 0.74 | 24 | 0.96 | yes |  |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | 1.52 | 1.49 | 1.27 | 31 | 1.52 | 1.52 | 1.36 | 39 | 1.00 | yes |  |
| aggonce-min5 | base | `r <- MIN y; x ONCE[0,5] A(x,y)` | 0.83 | 0.78 | 0.55 | 14 | 0.82 | 0.77 | 0.61 | 22 | 1.00 | yes | the extremum leaves with its tuple: an order per group |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | 1.19 | 1.17 | 0.94 | 17 | 1.17 | 1.12 | 0.96 | 25 | 0.98 | yes |  |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | 1.24 | 1.19 | 0.97 | 17 | 1.22 | 1.15 | 0.99 | 25 | 0.99 | yes |  |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | 1.08 | 1.04 | 0.82 | 14 | 1.04 | 0.99 | 0.83 | 22 | 0.95 | yes |  |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | 1.67 | 1.59 | 1.36 | 16 | 1.60 | 1.52 | 1.36 | 24 | 0.96 | yes |  |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | 1.16 | 1.13 | 0.91 | 15 | 1.23 | 1.20 | 1.04 | 22 | 1.07 | yes |  |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | 1.96 | 1.89 | 1.66 | 16 | 1.81 | 1.71 | 1.55 | 24 | 0.92 | yes |  |
| aggonce-c5 | base | `r <- CNT x ONCE[0,5] C(x)` | 0.20 | 0.18 | 0.04 | 13 | 0.13 | 0.13 | 0.03 | 21 | 0.65 | yes | closed left operand, no group: the fused window |
| aggonce-c50 | base | `r <- CNT x ONCE[0,50] C(x)` | 0.23 | 0.21 | 0.07 | 14 | 0.17 | 0.17 | 0.07 | 21 | 0.74 | yes |  |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.22 | 0.22 | 0.08 | 16 | 0.16 | 0.15 | 0.04 | 23 | 0.70 | yes |  |
| aggonce-c2000 | base | `r <- CNT x ONCE[0,2000] C(x)` | 0.23 | 0.21 | 0.07 | 19 | 0.15 | 0.14 | 0.04 | 26 | 0.63 | yes |  |
| aggonce-wide | base | `r <- CNT z; x,y ONCE[0,5] D(x,y,z)` | 0.32 | 0.30 | 0.17 | 13 | 0.26 | 0.26 | 0.15 | 22 | 0.82 | yes | two group columns over a ternary window |
| aggonce-rate10 | rate10 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.33 | 0.33 | 0.27 | 14 | 0.30 | 0.30 | 0.25 | 21 | 0.91 | yes | the same sum as the rate and the domain grow |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.58 | 1.53 | 1.14 | 16 | 1.48 | 1.42 | 1.10 | 24 | 0.94 | yes |  |
| aggonce-dom50 | dom50 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.57 | 0.55 | 0.37 | 15 | 0.53 | 0.51 | 0.36 | 23 | 0.94 | yes | 50 groups, many tuples each |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.63 | 1.62 | 1.42 | 15 | 1.79 | 1.70 | 1.55 | 23 | 1.10 | yes | up to 840 groups of one or two tuples |
| aggev-cnt5 | base | `r <- CNT y; x EVENTUALLY[0,5] A(x,y)` | 0.76 | 0.73 | 0.51 | 14 | 0.61 | 0.61 | 0.45 | 22 | 0.80 | yes | the window completes late |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | 1.11 | 1.09 | 0.87 | 15 | 0.92 | 0.92 | 0.76 | 23 | 0.83 | yes |  |
| aggguard-cnt | base | `A(x,y) AND (r <- CNT z; y B(y,z)) AND r < 3` | 0.55 | 0.50 | 0.23 | 13 | 0.46 | 0.42 | 0.19 | 21 | 0.85 | yes | aggregate joined and filtered |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | 0.83 | 0.80 | 0.59 | 15 | 0.87 | 0.83 | 0.65 | 23 | 1.05 | yes | aggregate of a window, guarded |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | 1.00 | 0.98 | 0.78 | 15 | 1.06 | 0.97 | 0.79 | 23 | 1.06 | yes | aggregate of a window, anti-joined |
| let-once | base | `LET P(x) = ONCE[0,50] C(x) IN A(x,y) AND P(x)` | 0.35 | 0.34 | 0.14 | 14 | 0.28 | 0.28 | 0.10 | 21 | 0.81 | yes | a window bound once, used as a predicate |
| let-twice | base | `LET Q(x,y) = A(x,y) AND B(y,x) IN Q(x,y) AND ONCE[0,50] Q(y,x)` | 0.34 | 0.32 | 0.04 | 13 | 0.29 | 0.29 | 0.06 | 21 | 0.84 | yes | one definition used twice, permuted |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.38 | 0.35 | 0.08 | 13 | 0.28 | 0.27 | 0.06 | 21 | 0.73 | yes | a negated definition |
| let-nested | base | `LET P(x,y) = A(x,y) AND NOT B(x,y) IN LET Q(x) = EXISTS y. P(x,y) IN C(x) AND Q(x)` | 0.38 | 0.37 | 0.10 | 13 | 0.34 | 0.32 | 0.12 | 21 | 0.90 | yes | two levels |
| wide-once5 | base | `D(x,y,z) AND ONCE[0,5] D(x,y,z)` | 0.21 | 0.20 | 0.07 | 13 | 0.18 | 0.17 | 0.07 | 21 | 0.84 | yes | three-column tuples in the window |
| wide-once50 | base | `D(x,y,z) AND ONCE[0,50] D(x,y,z)` | 0.30 | 0.29 | 0.16 | 14 | 0.27 | 0.25 | 0.15 | 22 | 0.90 | yes |  |
| wide-once500 | base | `D(x,y,z) AND ONCE[0,500] D(x,y,z)` | 0.46 | 0.43 | 0.30 | 20 | 0.40 | 0.40 | 0.30 | 28 | 0.88 | yes |  |
| wide-first | base | `D(x,y,z) AND NOT ONCE[1,50] D(x,y,z)` | 0.28 | 0.27 | 0.14 | 14 | 0.26 | 0.23 | 0.13 | 22 | 0.95 | yes | first occurrence of a ternary tuple |
| wide-ev | base | `D(x,y,z) AND EVENTUALLY[0,20] D(x,y,z)` | 0.24 | 0.24 | 0.11 | 14 | 0.21 | 0.20 | 0.10 | 21 | 0.85 | yes |  |
| wide-since | base | `D(x,y,z) SINCE[0,20] D(z,y,x)` | 0.18 | 0.18 | 0.05 | 13 | 0.17 | 0.16 | 0.06 | 21 | 0.95 | yes | Since with permuted ternary operands |
| wide-until | base | `D(x,y,z) UNTIL[0,20] D(z,y,x)` | 0.21 | 0.19 | 0.06 | 13 | 0.14 | 0.13 | 0.03 | 21 | 0.66 | yes |  |
| wide-oncejoin | base | `D(x,y,z) AND ONCE[0,50] (A(x,y) AND B(y,z))` | 0.48 | 0.46 | 0.15 | 14 | 0.46 | 0.42 | 0.17 | 22 | 0.96 | yes | a join inside the window |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 0.51 | 0.51 | 0.19 | 13 | 0.47 | 0.46 | 0.17 | 21 | 0.92 | yes | 88 tuples in the window |
| long-g100 | long | `A(x,y) AND ONCE[0,100] B(x,y)` | 0.84 | 0.79 | 0.47 | 15 | 0.81 | 0.76 | 0.47 | 23 | 0.97 | yes | 808 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | 1.60 | 1.57 | 1.25 | 23 | 1.52 | 1.50 | 1.21 | 31 | 0.95 | yes | 8008 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.63 | 1.59 | 1.27 | 88 | 1.75 | 1.65 | 1.36 | 96 | 1.07 | yes | 80008: twice the 40000 possible tuples |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | 0.69 | 0.67 | 0.45 | 15 | 0.65 | 0.65 | 0.47 | 23 | 0.95 | yes |  |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | 1.46 | 1.42 | 1.19 | 86 | 1.47 | 1.41 | 1.23 | 96 | 1.00 | yes |  |
| long-ev100 | long | `A(x,y) AND NOT EVENTUALLY[0,100] B(x,y)` | 0.87 | 0.83 | 0.51 | 15 | 0.96 | 0.89 | 0.60 | 23 | 1.09 | yes | 100 time points buffered |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | 1.87 | 1.78 | 1.46 | 28 | 1.85 | 1.80 | 1.51 | 37 | 0.99 | yes | 1000 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 0.45 | 0.43 | 0.17 | 14 | 0.40 | 0.38 | 0.15 | 22 | 0.90 | yes |  |
| long-cnt100 | long | `r <- CNT x ONCE[0,100] C(x)` | 0.27 | 0.26 | 0.10 | 14 | 0.25 | 0.23 | 0.11 | 21 | 0.93 | yes | the fused count over 400 tuples |
| long-cnt10000 | long | `r <- CNT x ONCE[0,10000] C(x)` | 0.35 | 0.32 | 0.15 | 28 | 0.26 | 0.25 | 0.13 | 33 | 0.75 | yes | over 40000 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | 2.27 | 2.16 | 1.93 | 15 | 2.31 | 2.19 | 2.01 | 23 | 1.01 | yes | grouped sum over 800 tuples |
| pol-p2 | base | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,6] C(y)` | 0.29 | 0.27 | 0.06 | 14 | 0.25 | 0.24 | 0.06 | 21 | 0.85 | yes | P2: no report within six seconds |
| pol-p3 | base | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.47 | 0.45 | 0.18 | 14 | 0.43 | 0.42 | 0.20 | 22 | 0.91 | yes | P3: no earlier authorisation |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | 1.13 | 1.05 | 0.78 | 16 | 1.13 | 1.07 | 0.86 | 24 | 1.00 | yes | an A without a matching B in the window |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | 0.62 | 0.60 | 0.33 | 14 | 0.63 | 0.63 | 0.42 | 22 | 1.02 | yes | a nested chain of conditions |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | 0.71 | 0.66 | 0.44 | 16 | 0.56 | 0.52 | 0.36 | 25 | 0.79 | yes | a count over a window against a threshold |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.63 | 0.61 | 0.40 | 16 | 0.72 | 0.72 | 0.54 | 24 | 1.15 | yes | a sum over a window, anti-joined and thresholded |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | 0.56 | 0.54 | 0.27 | 15 | 0.50 | 0.47 | 0.25 | 22 | 0.88 | yes | first occurrence of a joined pair |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 1.13 | 1.08 | 0.81 | 19 | 0.98 | 0.97 | 0.77 | 27 | 0.86 | yes | past and future conditions together |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 1.43 | 1.38 | 1.09 | 34 | 1.29 | 1.28 | 1.03 | 45 | 0.90 | yes | the same on the bursty log |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 0.29 | 0.27 | 0.07 | 14 | 0.33 | 0.31 | 0.13 | 21 | 1.17 | yes | a Let-bound condition used positively and negatively |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.26 | 0.25 | -0.02 | 13 | 0.29 | 0.26 | 0.03 | 21 | 1.12 | yes | a one-test past regex, guarded |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.35 | 0.32 | 0.04 | 14 | 0.29 | 0.28 | 0.05 | 21 | 0.83 | yes | the same over a longer window |
| match-palt | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? + B(x,y)?)` | 0.38 | 0.36 | 0.08 | 14 | 0.32 | 0.31 | 0.08 | 21 | 0.84 | yes | a choice: two tables per step |
| match-pseq | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? . B(x,y)?)` | 0.37 | 0.34 | 0.07 | 13 | 0.30 | 0.28 | 0.05 | 21 | 0.81 | yes | a concatenation: the derivative walks two states |
| match-pstar | base | `A(x,y) AND MATCHP[0,10] (B(x,y)? . (A(x,y)? . B(x,y)?)*)` | 0.45 | 0.43 | 0.16 | 13 | 0.41 | 0.40 | 0.17 | 21 | 0.92 | yes | a star: the derivative set grows |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.31 | 0.31 | 0.03 | 14 | 0.28 | 0.27 | 0.05 | 22 | 0.91 | yes | the future twin, which buffers the window |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 0.54 | 0.53 | 0.26 | 15 | 0.48 | 0.46 | 0.23 | 22 | 0.88 | yes | a choice in the future |
| match-fseq | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? . B(x,y)?)` | 0.46 | 0.45 | 0.18 | 14 | 0.32 | 0.29 | 0.06 | 22 | 0.69 | yes | a concatenation in the future |
| match-fburst | burst | `A(x,y) AND MATCHF[0,3] B(x,y)?` | 0.70 | 0.68 | 0.41 | 20 | 0.54 | 0.53 | 0.31 | 28 | 0.77 | yes | the future regex on the bursty log |
| match-pnarrow | base | `C(x) AND MATCHP[0,20] (EXISTS y. A(x,y))?` | 0.36 | 0.32 | 0.12 | 13 | 0.28 | 0.25 | 0.08 | 21 | 0.78 | yes | the operand is narrower than the node's frame |
| match-pcnt | base | `r <- CNT x MATCHP[0,20] C(x)?` | 0.20 | 0.18 | 0.04 | 13 | 0.13 | 0.11 | 0.01 | 20 | 0.65 | yes | an aggregate over a past regex |
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | 0.46 | 0.45 | 0.18 | 14 | 0.38 | 0.38 | 0.16 | 21 | 0.84 | yes | a short window, the trigger at the conjunct's frame |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | 0.48 | 0.46 | 0.18 | 15 | 0.44 | 0.39 | 0.16 | 23 | 0.92 | yes | a longer window |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | 0.73 | 0.73 | 0.46 | 14 | 0.72 | 0.65 | 0.43 | 23 | 0.99 | yes | a positive lower bound: the window starts empty |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | 0.50 | 0.46 | 0.19 | 47 | 0.48 | 0.45 | 0.22 | 55 | 0.96 | yes | unbounded |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | 0.42 | 0.42 | 0.15 | 14 | 0.43 | 0.38 | 0.18 | 22 | 1.02 | yes | the trigger narrower than the conjunct |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.29 | 0.26 | 0.03 | 22 | - | yes | PAST_ALWAYS as a conjunct: the left operand B(x,y) AND FALSE |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.53 | 4.38 | 4.11 | 17 | 0.38 | 0.36 | 0.13 | 22 | 0.08 | NO | the release twin of atrig-5 |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | - | - | - | 0.45 | 0.41 | 0.18 | 23 | - | yes | a longer window |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | - | - | - | 0.62 | 0.58 | 0.35 | 23 | - | yes | a positive lower bound |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.41 | 2.33 | 2.06 | 17 | 0.45 | 0.43 | 0.23 | 22 | 0.19 | NO | the release narrower than the conjunct |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.48 | 4.21 | 3.94 | 17 | 0.31 | 0.29 | 0.07 | 22 | 0.07 | NO | releases that decide the verdict |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | - | - | - | 0.79 | 0.79 | 0.56 | 99 | - | yes | a negated left operand through the freeze rewrite |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.97 | 0.93 | 0.70 | 24 | - | yes | a temporal conjunct |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.25 | 0.25 | 0.02 | 22 | - | yes | ALWAYS as a conjunct: the left operand B(x,y) AND FALSE (Rewriting.thy) |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | -0.00 | 13 | 0.03 | 0.02 | 0.00 | 20 | 1.03 | yes | no temporal operator under the freeze: the cost of FRZ itself |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.06 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 21 | 0.90 | yes | a past window over the frozen predicate |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.08 | 0.07 | 0.05 | 14 | 0.08 | 0.08 | 0.06 | 22 | 1.04 | yes | a wider one |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | 0.25 | 0.25 | 0.22 | 18 | 0.23 | 0.22 | 0.20 | 27 | 0.90 | yes | wider still |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 0.18 | 0.17 | 0.15 | 24 | 0.15 | 0.14 | 0.12 | 32 | 0.86 | yes | the unbounded past |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.06 | 0.05 | 0.03 | 22 | 0.99 | yes | a window that misses the current time point |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 0.03 | 0.02 | -0.00 | 13 | 0.03 | 0.02 | 0.00 | 20 | 1.00 | yes | the previous time point |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.02 | 14 | 0.05 | 0.04 | 0.02 | 21 | 0.89 | yes | a Since whose interval misses the current time point |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 21 | 0.90 | yes | the future dual of frz-oncelb |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | 0.04 | 0.03 | 0.01 | 13 | 0.03 | 0.03 | 0.01 | 21 | 0.92 | yes | and of frz-sincelb |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.09 | 0.08 | 0.06 | 16 | 0.09 | 0.08 | 0.06 | 24 | 1.00 | yes | a frozen formula that lags: the window is replayed |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.19 | 0.18 | 0.15 | 19 | 0.19 | 0.18 | 0.16 | 27 | 1.01 | yes | it lags, and the frozen predicate is negated: nothing to hoist |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.15 | 0.14 | 0.12 | 18 | 0.15 | 0.15 | 0.13 | 26 | 1.02 | yes | it lags, and the frozen predicate is the left operand of a Since |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.09 | 0.09 | 0.06 | 18 | 0.09 | 0.08 | 0.06 | 25 | 0.94 | yes | frz-neglag with a lag of 30 time points: many pending verdicts |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.18 | 0.17 | 0.15 | 19 | 0.19 | 0.18 | 0.16 | 27 | 1.02 | yes | and frz-sincelag |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.04 | 0.03 | 0.01 | 13 | 0.02 | 0.02 | -0.00 | 20 | 0.56 | yes | the next time point |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | 0.06 | 0.05 | 0.03 | 14 | 0.05 | 0.04 | 0.02 | 21 | 0.79 | yes | a future window |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.01 | 14 | 0.04 | 0.04 | 0.01 | 21 | 1.02 | yes | the frozen predicate in Since's right operand |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.03 | 0.03 | 0.01 | 13 | 0.03 | 0.03 | 0.01 | 21 | 1.00 | yes | and in Until's |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 21 | 1.02 | yes | a temporal formula frozen |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.04 | 0.04 | 0.02 | 13 | 0.03 | 0.03 | 0.01 | 21 | 0.74 | yes | two freezes, nested |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 0.06 | 0.06 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.97 | yes | a binary frozen predicate |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | 0.07 | 0.07 | 0.04 | 14 | 0.07 | 0.07 | 0.05 | 22 | 0.97 | yes | an aggregation over the frozen window |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 21 | 0.96 | yes | a projection over it |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 0.05 | 0.04 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 21 | 0.90 | yes | the freeze under a conjunction |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.02 | 14 | 0.04 | 0.04 | 0.03 | 22 | 1.10 | yes | frz-once20 on 250 time points |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.16 | 0.14 | 0.11 | 15 | 0.15 | 0.14 | 0.11 | 23 | 0.93 | yes | and on 1000 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.01 | 0.01 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 20 | 1.15 | yes | frz-now on 250 time points |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.05 | 0.04 | 0.00 | 13 | 0.04 | 0.04 | 0.00 | 20 | 0.92 | yes | and on 1000 |
| frzrw-once | base | `C(x) AND ONCE[0,5] NOT B(x,x)` | 0.24 | 0.23 | 0.02 | 13 | 0.20 | 0.19 | 0.03 | 21 | 0.83 | yes | the guard frozen into a past window |
| frzrw-once20 | base | `C(x) AND ONCE[0,20] NOT B(x,x)` | 0.22 | 0.20 | -0.02 | 13 | 0.16 | 0.15 | -0.01 | 21 | 0.72 | yes | a wider one |
| frzrw-oncelb | base | `C(x) AND ONCE[2,10] NOT B(x,x)` | 0.39 | 0.37 | 0.16 | 23 | 0.35 | 0.33 | 0.17 | 24 | 0.90 | yes | a window that misses the current time point |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | 0.32 | 0.30 | 0.03 | 14 | 0.28 | 0.27 | 0.04 | 21 | 0.87 | yes | a binary guard |
| frzrw-sincer | base | `C(x) AND (C(x) SINCE[0,5] NOT B(x,x))` | 0.23 | 0.22 | 0.01 | 13 | 0.20 | 0.18 | 0.02 | 21 | 0.87 | yes | into Since's right operand |
| frzrw-sincelb | base | `C(x) AND ((EXISTS y. A(x,y)) SINCE[1,5] NOT B(x,x))` | 0.71 | 0.71 | 0.44 | 52 | 0.61 | 0.61 | 0.40 | 59 | 0.87 | yes | and with an interval that misses the current time point |
| frzrw-ev | base | `C(x) AND EVENTUALLY[0,5] NOT B(x,x)` | 0.27 | 0.24 | 0.02 | 13 | 0.19 | 0.18 | 0.01 | 21 | 0.70 | yes | into a future window |
| frzrw-untilr | base | `C(x) AND (C(x) UNTIL[0,5] NOT B(x,x))` | 0.24 | 0.23 | 0.01 | 13 | 0.20 | 0.19 | 0.03 | 21 | 0.81 | yes | into Until's right operand |
| inf-since | base | `A(x,y) SINCE[0,*) B(x,y)` | 0.49 | 0.44 | 0.16 | 46 | 0.38 | 0.37 | 0.14 | 54 | 0.77 | yes | unbounded Since |
| inf-sincelb | base | `A(x,y) SINCE[5,*) B(x,y)` | 0.41 | 0.40 | 0.13 | 47 | 0.37 | 0.37 | 0.14 | 54 | 0.90 | yes | with a lower bound |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | 1.37 | 1.30 | 1.09 | 81 | 1.36 | 1.28 | 1.10 | 84 | 0.99 | yes | with a negated left operand |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.29 | 0.28 | 0.00 | 13 | 0.24 | 0.23 | 0.01 | 21 | 0.82 | yes | Prev with an unbounded interval |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | 1.19 | 1.13 | 0.90 | 86 | 1.08 | 1.07 | 0.91 | 94 | 0.91 | yes | an aggregation over the whole past |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 0.31 | 0.30 | 0.03 | 13 | 0.25 | 0.25 | 0.04 | 22 | 0.81 | yes | an implication under a guard |
| der-forall | base | `C(x) AND FORALL y. (A(x,y) IMPLIES y < 150)` | 0.22 | 0.22 | 0.01 | 13 | 0.21 | 0.20 | 0.02 | 21 | 0.95 | yes | a universal quantifier: an anti-join with a filter |
| der-true | base | `A(x,y) AND TRUE` | 0.22 | 0.21 | -0.01 | 13 | 0.15 | 0.15 | -0.01 | 21 | 0.67 | yes | a trivially true conjunct |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.28 | 0.27 | -0.00 | 13 | 0.26 | 0.25 | 0.02 | 21 | 0.95 | yes | a trivially false disjunct |
| der-guardhist | base | `C(x) AND HISTORICALLY[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.53 | 0.50 | 0.24 | 14 | 0.43 | 0.41 | 0.20 | 21 | 0.81 | yes | a guarded past Always |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.59 | 0.54 | 0.27 | 14 | 0.52 | 0.48 | 0.28 | 22 | 0.87 | yes | a guarded future Always |
| term-mul | base | `A(x,y) AND z = x * y` | 0.25 | 0.24 | 0.01 | 13 | 0.24 | 0.22 | 0.06 | 20 | 0.95 | yes | multiplication |
| term-mod | base | `A(x,y) AND z = x MOD 7` | 0.27 | 0.26 | 0.03 | 13 | 0.26 | 0.23 | 0.07 | 20 | 0.95 | yes | remainder |
| term-div | base | `A(x,y) AND z = x / 3` | 0.29 | 0.28 | 0.05 | 13 | 0.22 | 0.22 | 0.06 | 20 | 0.78 | yes | division |
| term-neg | base | `A(x,y) AND z = -x` | 0.27 | 0.24 | 0.02 | 13 | 0.21 | 0.19 | 0.03 | 20 | 0.77 | yes | negation |
| term-i2f | base | `A(x,y) AND z = i2f(x)` | 0.37 | 0.34 | 0.11 | 13 | 0.29 | 0.28 | 0.12 | 21 | 0.80 | yes | to a float |
| term-f2i | base | `A(x,y) AND z = f2i(i2f(x) + 0.5)` | 0.23 | 0.22 | 0.00 | 13 | 0.24 | 0.23 | 0.07 | 21 | 1.02 | yes | float arithmetic and back |
| term-modfilt | base | `A(x,y) AND x MOD 10 = 0` | 0.22 | 0.21 | -0.01 | 13 | 0.18 | 0.16 | -0.00 | 20 | 0.78 | yes | a constraint over a term |
| term-chain | base | `A(x,y) AND z = x + y AND w = z * 2 AND w < 300` | 0.35 | 0.32 | 0.10 | 13 | 0.21 | 0.21 | 0.05 | 21 | 0.60 | yes | assignments feeding assignments and a filter |
| term-tp | base | `A(x,y) AND tp(i)` | 0.27 | 0.26 | 0.04 | 13 | 0.22 | 0.21 | 0.05 | 21 | 0.81 | yes | the time point as a column |
| term-ts | base | `A(x,y) AND ts(t) AND t MOD 10 = 0` | 0.26 | 0.25 | 0.03 | 13 | 0.16 | 0.16 | 0.00 | 21 | 0.63 | yes | the timestamp as a column, filtered |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | 1.48 | 1.40 | 1.17 | 15 | 1.55 | 1.45 | 1.29 | 23 | 1.05 | yes | AVG over a past window |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | 2.18 | 2.12 | 1.90 | 17 | 2.05 | 1.96 | 1.80 | 25 | 0.94 | yes | MED over a wide one |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 0.59 | 0.59 | 0.32 | 14 | 0.57 | 0.57 | 0.34 | 22 | 0.97 | yes | over a Since |
| agg-until | base | `r <- SUM y; x (B(x,y) UNTIL[0,5] A(x,y))` | 0.59 | 0.59 | 0.32 | 14 | 0.46 | 0.45 | 0.22 | 22 | 0.77 | yes | over an Until |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | 1.64 | 1.54 | 1.31 | 15 | 1.58 | 1.54 | 1.38 | 23 | 0.97 | yes | AVG over a future window |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | 1.21 | 1.14 | 0.92 | 15 | 1.15 | 1.14 | 0.98 | 24 | 0.95 | yes | MIN over a future window |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | 0.78 | 0.72 | 0.50 | 14 | 0.68 | 0.67 | 0.51 | 22 | 0.87 | yes | an aggregation of an aggregation |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | 0.42 | 0.41 | 0.19 | 14 | 0.38 | 0.35 | 0.19 | 21 | 0.91 | yes | over a projected window |
| agg-empty | base | `r <- CNT y ONCE[0,5] (A(x,y) AND x < 0)` | 0.23 | 0.21 | -0.01 | 13 | 0.18 | 0.16 | 0.00 | 21 | 0.75 | yes | over an always empty table: the default value |
| agg-float | base | `r <- SUM z; x (A(x,y) AND z = i2f(y))` | 0.57 | 0.55 | 0.32 | 14 | 0.45 | 0.45 | 0.29 | 22 | 0.78 | yes | a sum of floats |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | 0.32 | 0.29 | 0.02 | 14 | 0.29 | 0.27 | 0.04 | 21 | 0.91 | yes | Trigger |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | 0.36 | 0.34 | 0.07 | 14 | 0.29 | 0.28 | 0.05 | 21 | 0.81 | yes | with a negated left operand |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | 0.32 | 0.32 | 0.10 | 34 | 0.27 | 0.27 | 0.11 | 41 | 0.86 | yes | over the unbounded past |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | 0.31 | 0.29 | 0.02 | 14 | 0.26 | 0.25 | 0.03 | 21 | 0.84 | yes | Release |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | 0.39 | 0.38 | 0.11 | 14 | 0.29 | 0.29 | 0.06 | 21 | 0.75 | yes | with a negated left operand |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | 0.25 | 0.24 | 0.03 | 13 | 0.20 | 0.19 | 0.01 | 21 | 0.79 | yes | recursion through the past: reachability along A |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | 0.25 | 0.23 | 0.03 | 13 | 0.19 | 0.19 | 0.01 | 21 | 0.78 | yes | with a bounded step |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | 0.38 | 0.35 | 0.15 | 14 | 0.30 | 0.30 | 0.12 | 21 | 0.80 | yes | through a window |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.32 | 0.32 | 0.10 | 13 | 0.26 | 0.25 | 0.09 | 22 | 0.82 | yes | a state kept until B resets it |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | 2.73 | 2.73 | 2.68 | 26 | 2.61 | 2.46 | 2.42 | 34 | 0.95 | yes | a binary state; on a short log, its cost grows faster than the log |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | 0.29 | 0.28 | 0.10 | 13 | 0.22 | 0.21 | 0.06 | 21 | 0.77 | yes | unguarded past Always |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | 0.14 | 0.13 | -0.01 | 13 | 0.09 | 0.08 | 0.00 | 21 | 0.66 | yes | over a wider window |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | 0.27 | 0.26 | 0.08 | 13 | 0.23 | 0.23 | 0.07 | 21 | 0.87 | yes | unguarded future Always |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | 0.32 | 0.31 | 0.10 | 13 | 0.33 | 0.32 | 0.14 | 22 | 1.04 | yes | an equivalence |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | 0.29 | 0.28 | 0.07 | 13 | 0.23 | 0.23 | 0.07 | 21 | 0.79 | yes | the rewriter's freeze into a trigger |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | 0.27 | 0.26 | 0.04 | 13 | 0.27 | 0.25 | 0.09 | 21 | 1.00 | yes | and into a release |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 0.27 | 0.26 | 0.22 | 17 | 0.28 | 0.27 | 0.23 | 24 | 1.00 | yes | unary guard, bounded window of about 2000 A tuples |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | 0.16 | 0.15 | 0.11 | 31 | 0.17 | 0.17 | 0.13 | 39 | 1.10 | yes | unary guard, unbounded window |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 0.19 | 0.18 | 0.14 | 34 | 0.21 | 0.19 | 0.15 | 40 | 1.11 | yes | the guard shares the window's second column |
| probe-once-eq | miss | `A(x,y) AND ONCE A(x,y)` | 0.15 | 0.14 | 0.10 | 27 | 0.13 | 0.13 | 0.10 | 34 | 0.88 | yes | control: the guard binds all of the window's columns |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.20 | 0.20 | 0.14 | 37 | 0.19 | 0.19 | 0.14 | 43 | 0.96 | yes | unary guard, unbounded SINCE |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.26 | 0.25 | 0.21 | 17 | 0.25 | 0.23 | 0.20 | 25 | 0.98 | yes | unary guard, bounded future window |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | 0.19 | 0.18 | 0.13 | 31 | 0.20 | 0.18 | 0.15 | 37 | 1.06 | yes | the window bound by LET |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.03 | 0.02 | 0.02 | 22 | - | yes | linear transitive closure, a chain of 100 edges: 100 rounds, 5050 pairs |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.08 | 0.08 | 0.07 | 29 | - | yes | 200 edges |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.36 | 0.35 | 0.34 | 61 | - | yes | 400 edges, 80200 pairs |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 24 | - | yes | a random graph, 300 edges over 200 nodes |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.27 | 0.26 | 0.25 | 49 | - | yes | the left-recursive mirror, also linear |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.01 | 22 | - | yes | the closure by squaring, which the preparation evaluates as the linear closure |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 24 | - | yes | on the random graph |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.37 | 0.34 | 0.34 | 62 | - | yes | 400 edges |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 22 | - | yes | both orders swapped |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.95 | 0.91 | 0.79 | 120 | - | yes | a chain of 100 edges beside 100 000 disjoint ones: the linear closure's 100 rounds each scan the large base relation |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error | - | - | - | 2.35 | 2.21 | 2.20 | 319 | - | yes | control: not a composition, stays naive |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error | - | - | - | 1.59 | 1.50 | 1.49 | 183 | - | yes | control: three factors, stays naive |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.33 | 0.32 | 0.32 | 56 | - | yes | a constant query: the whole closure is computed, then filtered |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.01 | 0.01 | 0.00 | 20 | - | yes | control: 3 edges per time point, the closure of each time point's own edges |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error | - | - | - | 0.66 | 0.63 | 0.62 | 39 | - | yes | reachability over all edges so far (600 by the end, over 600 nodes), recomputed at every time point |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error | - | - | - | 0.64 | 0.60 | 0.59 | 35 | - | yes | the same by squaring |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 23 | - | yes | single-source reachability on a chain of 4000 edges: 4000 rounds, each a one-tuple delta against the edge relation |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 23 | - | yes | the mirror: the edge relation is the first operand of the join |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error | - | - | - | 0.24 | 0.24 | 0.23 | 23 | - | yes | single-source reachability over a chain that grows by one edge per time point: the window is joined in every round |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error | - | - | - | 0.28 | 0.25 | 0.25 | 23 | - | yes | the same with the window bound by an outer LET |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | 2.55 | 2.49 | 2.27 | 17 | 1.18 | 1.10 | 0.95 | 22 | 0.46 | yes | the filter runs on each new A table, not on the window at every time point |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | 1.07 | 1.03 | 0.81 | 15 | 1.08 | 1.04 | 0.88 | 22 | 1.01 | yes | control: the comparison written inside by hand |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | 0.89 | 0.86 | 0.58 | 17 | 0.55 | 0.53 | 0.30 | 23 | 0.61 | yes | in a multiway conjunction |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 0.46 | 0.43 | 0.22 | 14 | 0.29 | 0.27 | 0.10 | 21 | 0.64 | yes | a unary left operand, a constant bound |
| cstr-until20 | base | `(C(x) UNTIL[0,20] A(x,y)) AND y < x` | 0.40 | 0.39 | 0.19 | 14 | 0.27 | 0.26 | 0.09 | 22 | 0.68 | yes | the future: filtered before it enters the Until's tables |
| cstr-burst-u5 | burst | `(A(x,y) UNTIL[0,5] B(x,y)) AND x < y` | 0.39 | 0.39 | 0.11 | 20 | 0.32 | 0.32 | 0.10 | 24 | 0.82 | yes | Until over many time points per timestamp |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.09 | 1.09 | 0.87 | 17 | 0.16 | 0.16 | 0.00 | 21 | 0.15 | yes | the constant instantiates A: the window holds only A(5,y) |
| ceq-once50-in | base | `ONCE[0,50] (A(x,y) AND x = 5)` | 0.20 | 0.19 | -0.03 | 13 | 0.17 | 0.16 | 0.00 | 21 | 0.84 | yes | control: the equality written inside by hand |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 0.35 | 0.34 | 0.21 | 14 | 0.11 | 0.11 | 0.01 | 20 | 0.32 | yes | two equalities instantiate one predicate |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 0.42 | 0.41 | 0.20 | 14 | 0.18 | 0.17 | -0.01 | 21 | 0.42 | yes | into the right operand of a Since |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 0.47 | 0.44 | 0.24 | 14 | 0.17 | 0.16 | -0.00 | 21 | 0.37 | yes | the future: instantiated before it enters the window |
| ceq-join | base | `A(x,y) AND B(y,z) AND x = 5` | 0.31 | 0.29 | 0.02 | 13 | 0.22 | 0.21 | -0.01 | 21 | 0.69 | yes | in a multiway conjunction, into the predicate binding x |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.43 | 1.39 | 1.16 | 17 | 0.15 | 0.14 | -0.02 | 21 | 0.10 | yes | an equality of two variables filters like x < y |
