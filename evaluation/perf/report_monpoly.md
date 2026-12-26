# Performance suite: monpoly vs verimon

399 formulas, 38 families; 3 repetitions (best of), and 12 further repetitions of the 33 formulas that were more than 1.08x slower, timeout 5 s per run, one worker.

## Floors and net times

A formula's floor is the CPU time of a formula that reads the same log and the events of the same predicates and outputs nothing; net = CPU time - floor is what its operators cost (net times below 0.05 s are mostly noise).

| floor | formula | monpoly CPU s | verimon CPU s | formulas |
|---|---|---|---|---|
| floor~altidle~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.080 | 0.063 | 1 |
| floor~altidle~none | `FALSE` | 0.030 | 0.021 | 0 |
| floor~alt~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.094 | 0.072 | 1 |
| floor~alt~none | `FALSE` | 0.035 | 0.023 | 0 |
| floor~base~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.206 | 0.148 | 60 |
| floor~base~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.272 | 0.198 | 79 |
| floor~base~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.292 | 0.204 | 35 |
| floor~base~A+B+C+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.307 | 0.226 | 1 |
| floor~base~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.296 | 0.238 | 6 |
| floor~base~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.223 | 0.146 | 26 |
| floor~base~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.255 | 0.179 | 3 |
| floor~base~B | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.206 | 0.151 | 1 |
| floor~base~B+C | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.264 | 0.160 | 10 |
| floor~base~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.185 | 0.094 | 12 |
| floor~base~D | `(EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.157 | 0.087 | 10 |
| floor~base~none | `FALSE` | 0.151 | 0.078 | 0 |
| floor~burst~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.266 | 0.192 | 11 |
| floor~burst~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.278 | 0.207 | 2 |
| floor~burst~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.259 | 0.168 | 1 |
| floor~burst~none | `FALSE` | 0.137 | 0.072 | 0 |
| floor~chain100~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.002 | 0.006 | 5 |
| floor~chain100~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~chain200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.006 | 1 |
| floor~chain200~none | `FALSE` | 0.002 | 0.005 | 0 |
| floor~chain4000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.006 | 0.012 | 2 |
| floor~chain4000~none | `FALSE` | 0.004 | 0.006 | 0 |
| floor~chain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.006 | 4 |
| floor~chain400~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~dom1000~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.234 | 0.125 | 1 |
| floor~dom1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.264 | 0.184 | 3 |
| floor~dom1000~none | `FALSE` | 0.148 | 0.065 | 0 |
| floor~dom50~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.252 | 0.133 | 3 |
| floor~dom50~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.320 | 0.211 | 5 |
| floor~dom50~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.173 | 0.085 | 1 |
| floor~dom50~none | `FALSE` | 0.155 | 0.073 | 0 |
| floor~fast~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.104 | 0.068 | 1 |
| floor~fast~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.148 | 0.109 | 5 |
| floor~fast~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.174 | 0.128 | 1 |
| floor~fast~none | `FALSE` | 0.056 | 0.034 | 0 |
| floor~gchain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.007 | 2 |
| floor~gchain400~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~grow~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.007 | 3 |
| floor~grow~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~iso100k~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.110 | 0.110 | 1 |
| floor~iso100k~none | `FALSE` | 0.024 | 0.021 | 0 |
| floor~jitter~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.052 | 0.053 | 1 |
| floor~jitter~none | `FALSE` | 0.030 | 0.021 | 0 |
| floor~long~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.264 | 0.192 | 3 |
| floor~long~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.283 | 0.224 | 6 |
| floor~long~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.308 | 0.217 | 1 |
| floor~long~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.221 | 0.119 | 2 |
| floor~long~none | `FALSE` | 0.165 | 0.106 | 0 |
| floor~mid~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.048 | 0.038 | 2 |
| floor~mid~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.048 | 0.037 | 1 |
| floor~mid~none | `FALSE` | 0.018 | 0.017 | 0 |
| floor~miss~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.037 | 0.029 | 1 |
| floor~miss~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.048 | 0.039 | 1 |
| floor~miss~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.058 | 0.050 | 1 |
| floor~miss~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.040 | 0.035 | 4 |
| floor~miss~none | `FALSE` | 0.024 | 0.018 | 0 |
| floor~rand200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 4 |
| floor~rand200~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~rate10~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.061 | 0.047 | 1 |
| floor~rate10~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.070 | 0.060 | 2 |
| floor~rate10~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.089 | 0.077 | 1 |
| floor~rate10~none | `FALSE` | 0.038 | 0.028 | 0 |
| floor~rate20~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.150 | 0.108 | 4 |
| floor~rate20~none | `FALSE` | 0.068 | 0.043 | 0 |
| floor~rate80~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.415 | 0.281 | 1 |
| floor~rate80~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.674 | 0.439 | 2 |
| floor~rate80~none | `FALSE` | 0.330 | 0.155 | 0 |
| floor~satur~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.326 | 0.216 | 1 |
| floor~satur~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.343 | 0.226 | 1 |
| floor~satur~none | `FALSE` | 0.097 | 0.048 | 0 |
| floor~skew2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.041 | 0.031 | 1 |
| floor~skew2000~none | `FALSE` | 0.011 | 0.013 | 0 |
| floor~slow~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.011 | 0.015 | 1 |
| floor~slow~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.012 | 0.017 | 19 |
| floor~slow~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.015 | 0.020 | 6 |
| floor~slow~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.015 | 0.018 | 1 |
| floor~slow~none | `FALSE` | 0.008 | 0.010 | 0 |
| floor~tp1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.057 | 0.048 | 1 |
| floor~tp1000~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.052 | 0.046 | 1 |
| floor~tp1000~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.047 | 0.035 | 2 |
| floor~tp1000~none | `FALSE` | 0.028 | 0.018 | 0 |
| floor~tp250~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.016 | 0.019 | 2 |
| floor~tp250~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.015 | 0.017 | 4 |
| floor~tp250~none | `FALSE` | 0.010 | 0.011 | 0 |
| floor~tp500~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.026 | 0.027 | 1 |
| floor~tp500~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.033 | 0.029 | 3 |
| floor~tp500~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.026 | 0.023 | 18 |
| floor~tp500~none | `FALSE` | 0.014 | 0.013 | 0 |
| floor~uni2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.038 | 0.030 | 2 |
| floor~uni2000~none | `FALSE` | 0.012 | 0.012 | 0 |

monpoly: the floor is a median 45% of a formula's CPU time; more than half on 145 of 341 formulas, more than 80% on 41; the net time is at least 0.05 s on 288.

verimon: the floor is a median 45% of a formula's CPU time; more than half on 180 of 399 formulas, more than 80% on 61; the net time is at least 0.05 s on 303.

verimon/monpoly: geometric mean of the net CPU times 0.59 over the 252 formulas with a net time of at least 0.05 s for both (median 0.76); of the floors, 0.88.

## verimon against monpoly

| | monpoly | verimon |
|---|---|---|
| ok | 341 | 399 |
| timeout | 2 | 0 |
| refused | 0 | 0 |
| unmonitorable | 56 | 0 |
| error | 0 | 0 |

Over the 341 formulas both finish: geometric mean of verimon/monpoly = **0.59**, median 0.71, 296 where verimon is faster, 38 within 10%, 1 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/monpoly = **0.59**, median 0.71.
Peak RSS: n/a (only VeriMon reports its peak RSS, and only on Linux).

Verdict disagreements: none

### By family

| family | n | both ok | geomean verimon/monpoly | min | max | CPU | RSS | monpoly timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.64 | 0.52 | 0.83 | 0.64 | - | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.82 | 0.76 | 0.92 | 0.82 | - | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.33 | 0.06 | 0.99 | 0.33 | - | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.72 | 0.58 | 0.87 | 0.71 | - | 0 | 0 | 0 |
| rel | 8 | 8 | 0.64 | 0.50 | 0.78 | 0.64 | - | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.72 | 0.64 | 0.91 | 0.73 | - | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.63 | 0.41 | 0.80 | 0.63 | - | 0 | 0 | 0 |
| once | 16 | 16 | 0.80 | 0.43 | 1.30 | 0.80 | - | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.31 | 0.17 | 0.57 | 0.31 | - | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.86 | 0.78 | 0.92 | 0.86 | - | 0 | 0 | 0 |
| since | 13 | 13 | 0.75 | 0.40 | 1.03 | 0.75 | - | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.77 | 0.32 | 1.20 | 0.78 | - | 0 | 0 | 0 |
| until | 6 | 6 | 0.81 | 0.68 | 1.08 | 0.81 | - | 0 | 0 | 0 |
| burst | 9 | 9 | 0.85 | 0.67 | 1.19 | 0.85 | - | 0 | 0 | 0 |
| nested | 11 | 11 | 0.77 | 0.39 | 1.02 | 0.77 | - | 0 | 0 | 0 |
| agg | 8 | 8 | 0.65 | 0.55 | 0.78 | 0.65 | - | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.85 | 0.56 | 1.34 | 0.85 | - | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.64 | 0.53 | 0.75 | 0.64 | - | 0 | 0 | 0 |
| let | 4 | 4 | 0.75 | 0.63 | 0.87 | 0.75 | - | 0 | 0 | 0 |
| wide | 8 | 8 | 0.65 | 0.48 | 0.90 | 0.66 | - | 0 | 0 | 0 |
| long | 12 | 12 | 0.87 | 0.63 | 1.30 | 0.87 | - | 0 | 0 | 0 |
| policy | 10 | 10 | 0.75 | 0.52 | 1.49 | 0.75 | - | 0 | 0 | 0 |
| match | 11 | 11 | 0.67 | 0.51 | 0.79 | 0.67 | - | 0 | 0 | 0 |
| andtrigger | 6 | 1 | 0.14 | 0.14 | 0.14 | 0.14 | - | 0 | 0 | 0 |
| andrelease | 8 | 1 | 0.13 | 0.13 | 0.13 | 0.13 | - | 0 | 0 | 0 |
| frz | 30 | 29 | 0.70 | 0.02 | 1.66 | 0.70 | - | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.45 | 0.18 | 0.97 | 0.44 | - | 0 | 0 | 0 |
| restrict | 9 | 7 | 0.35 | 0.13 | 0.83 | 0.35 | - | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.74 | 0.65 | 0.93 | 0.74 | - | 0 | 0 | 0 |
| derived | 6 | 6 | 0.69 | 0.60 | 0.85 | 0.69 | - | 0 | 0 | 0 |
| terms | 10 | 10 | 0.62 | 0.51 | 0.71 | 0.62 | - | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.68 | 0.36 | 0.98 | 0.68 | - | 0 | 0 | 0 |
| vm_only | 16 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| probe | 7 | 7 | 0.23 | 0.07 | 1.22 | 0.23 | - | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.62 | 0.54 | 0.76 | 0.62 | - | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.44 | 0.36 | 0.59 | 0.43 | - | 0 | 0 | 0 |
| state | 42 | 38 | 0.27 | 0.03 | 3.49 | 0.27 | - | 2 | 0 | 0 |

### Where verimon is slowest relative to monpoly

| name | log | formula | monpoly s | verimon s | ratio |
|---|---|---|---|---|---|
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | 0.93 | 3.25 | 3.49 |
| state-notex-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 0.38 | 0.69 | 1.80 |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | 0.34 | 0.59 | 1.75 |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 0.35 | 0.60 | 1.71 |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.08 | 0.14 | 1.66 |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 0.86 | 1.28 | 1.49 |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.08 | 0.11 | 1.35 |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.11 | 0.14 | 1.34 |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | 0.76 | 1.01 | 1.34 |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | 0.83 | 1.08 | 1.30 |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.44 | 0.57 | 1.30 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | 1.18 | 1.53 | 1.30 |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | 0.61 | 0.78 | 1.27 |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.04 | 0.05 | 1.26 |
| state-flat-f | fast | `(ONCE[0,4] A(x,y)) AND B(y,z)` | 0.36 | 0.44 | 1.25 |

### Where verimon is fastest relative to monpoly

| name | log | formula | monpoly s | verimon s | ratio |
|---|---|---|---|---|---|
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 1.31 | 0.03 | 0.02 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 3.33 | 0.12 | 0.03 |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 3.39 | 0.13 | 0.04 |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | 2.60 | 0.10 | 0.04 |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | 2.05 | 0.09 | 0.04 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.43 | 0.11 | 0.04 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 2.15 | 0.10 | 0.05 |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.87 | 0.09 | 0.05 |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | 1.97 | 0.10 | 0.05 |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.86 | 0.10 | 0.05 |

### Timeouts, refusals and errors

| name | log | formula | monpoly | verimon |
|---|---|---|---|---|
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | unmonitorable | 0.33 s |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | unmonitorable | 0.31 s |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | unmonitorable | 0.44 s |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | unmonitorable | 0.33 s |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | unmonitorable | 0.33 s |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | unmonitorable | 0.34 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | unmonitorable | 0.39 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | unmonitorable | 0.47 s |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | unmonitorable | 0.37 s |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | unmonitorable | 0.33 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | unmonitorable | 0.73 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | unmonitorable | 0.94 s |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | unmonitorable | 0.54 s |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | unmonitorable | 0.30 s |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | unmonitorable | 0.32 s |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | unmonitorable | 0.30 s |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | unmonitorable | 0.27 s |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | unmonitorable | 0.24 s |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | unmonitorable | 0.24 s |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | unmonitorable | 0.22 s |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | unmonitorable | 0.34 s |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | unmonitorable | 0.19 s |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | unmonitorable | 0.16 s |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | unmonitorable | 0.33 s |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | unmonitorable | 0.24 s |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | unmonitorable | 2.12 s |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | unmonitorable | 0.23 s |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | unmonitorable | 0.09 s |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | unmonitorable | 0.24 s |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | unmonitorable | 0.29 s |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | unmonitorable | 0.15 s |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | unmonitorable | 0.20 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.06 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.30 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.23 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.03 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.34 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | unmonitorable | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.96 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | unmonitorable | 1.92 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | unmonitorable | 1.33 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | 0.31 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | unmonitorable | 0.57 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | unmonitorable | 0.59 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | unmonitorable | 0.03 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | unmonitorable | 0.03 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | unmonitorable | 0.18 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | unmonitorable | 0.16 s |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | unmonitorable | 0.09 s |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | unmonitorable | 0.28 s |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.17 s |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | timeout | 0.18 s |

## All formulas

Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.

| name | log | formula | monpoly s | monpoly CPU s | monpoly net s | monpoly MB | verimon s | verimon CPU s | verimon net s | verimon MB | ratio | agree | why |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| join-both | base | `A(x,y) AND B(x,y)` | 0.33 | 0.33 | 0.06 | - | 0.20 | 0.20 | 0.00 | 22 | 0.61 | yes | equi-join on both columns: a set intersection |
| join-one | base | `A(x,y) AND B(y,z)` | 0.39 | 0.39 | 0.12 | - | 0.30 | 0.30 | 0.10 | 22 | 0.76 | yes | one shared column, the common case |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.36 | 0.36 | 0.08 | - | 0.23 | 0.23 | 0.03 | 22 | 0.64 | yes | both columns shared, permuted: the index must reorder |
| join-first | base | `A(x,y) AND B(z,x)` | 0.37 | 0.37 | 0.10 | - | 0.31 | 0.31 | 0.11 | 22 | 0.83 | yes | shared column in different positions |
| join-chain3 | base | `A(x,y) AND B(y,z) AND C(z)` | 0.39 | 0.39 | 0.10 | - | 0.22 | 0.22 | 0.02 | 22 | 0.57 | yes | a chain closed by a unary filter |
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | 0.41 | 0.41 | 0.14 | - | 0.27 | 0.27 | 0.07 | 22 | 0.66 | yes | four-way chain: the multi-way join |
| join-ternary | base | `A(x,y) AND D(y,z,w)` | 0.29 | 0.29 | 0.04 | - | 0.16 | 0.16 | -0.02 | 22 | 0.55 | yes | binary with ternary |
| join-self3 | base | `D(x,y,z) AND D(z,y,x)` | 0.19 | 0.19 | 0.03 | - | 0.10 | 0.10 | 0.01 | 21 | 0.52 | yes | ternary self-join, all columns permuted |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.29 | 0.29 | -0.00 | - | 0.21 | 0.21 | 0.00 | 22 | 0.72 | yes | intersection with unary filters on both columns |
| join-rate10 | rate10 | `A(x,y) AND B(y,z)` | 0.09 | 0.09 | 0.02 | - | 0.08 | 0.08 | 0.02 | 21 | 0.87 | yes | 10 events per predicate per time point |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 0.31 | 0.31 | 0.04 | - | 0.28 | 0.28 | 0.09 | 22 | 0.92 | yes | 40 (the base log) |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 0.75 | 0.75 | 0.08 | - | 0.61 | 0.61 | 0.17 | 22 | 0.81 | yes | 80: result size grows with the square of the rate |
| join-dom50 | dom50 | `A(x,y) AND B(y,z)` | 0.43 | 0.42 | 0.11 | - | 0.32 | 0.32 | 0.11 | 22 | 0.76 | yes | small domain: many matches per key |
| join-dom1000 | dom1000 | `A(x,y) AND B(y,z)` | 0.35 | 0.35 | 0.08 | - | 0.27 | 0.26 | 0.08 | 22 | 0.76 | yes | large domain: few matches, more distinct keys |
| tri-base | base | `A(x,y) AND B(y,z) AND A(z,x)` | 0.38 | 0.38 | 0.11 | - | 0.34 | 0.34 | 0.14 | 22 | 0.89 | yes | a triangle over 40 tuples per operand: almost no result |
| tri-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,x)` | 0.41 | 0.41 | 0.09 | - | 0.33 | 0.33 | 0.12 | 22 | 0.81 | yes | a small domain: more partial results |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 0.22 | 0.22 | 0.18 | - | 0.12 | 0.12 | 0.09 | 27 | 0.56 | yes | uniform: the pairwise join has five times the tuples of an operand |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 1.57 | 1.56 | 1.52 | - | 0.24 | 0.24 | 0.21 | 29 | 0.15 | yes | skewed: a few nodes with most of the edges make the pairwise join large |
| cyc4-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,x)` | 0.40 | 0.40 | 0.08 | - | 0.39 | 0.39 | 0.18 | 22 | 0.99 | yes | a cycle of four over small tables |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | 1.54 | 1.54 | 1.50 | - | 0.54 | 0.54 | 0.51 | 32 | 0.35 | yes | a cycle of four: two joins grow before the last operand closes it |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.80 | 0.80 | 0.75 | - | 0.04 | 0.04 | -0.00 | 21 | 0.06 | yes | the first two operands share no column: a cross product in the order of the formula |
| order-window | tp250 | `(ONCE[0,20] A(x,y)) AND (ONCE[0,20] B(y,z)) AND C(x)` | 0.78 | 0.78 | 0.76 | - | 0.11 | 0.10 | 0.09 | 24 | 0.13 | yes | two windows are joined before the small table that restricts them |
| andnot-both | base | `A(x,y) AND NOT B(x,y)` | 0.33 | 0.32 | 0.04 | - | 0.26 | 0.26 | 0.06 | 22 | 0.79 | yes | difference on both columns |
| andnot-one | base | `A(x,y) AND NOT C(x)` | 0.35 | 0.35 | 0.12 | - | 0.20 | 0.20 | 0.05 | 22 | 0.58 | yes | anti-join on one column |
| andnot-swap | base | `A(x,y) AND NOT B(y,x)` | 0.42 | 0.42 | 0.15 | - | 0.30 | 0.30 | 0.10 | 22 | 0.72 | yes | permuted |
| andnot-exists | base | `A(x,y) AND NOT (EXISTS z. B(x,z))` | 0.41 | 0.41 | 0.14 | - | 0.32 | 0.32 | 0.12 | 22 | 0.79 | yes | projection, then anti-join |
| andnot-wide | base | `D(x,y,z) AND NOT A(x,y)` | 0.31 | 0.31 | 0.05 | - | 0.20 | 0.19 | 0.01 | 22 | 0.63 | yes | ternary minus binary |
| andnot-chain | base | `A(x,y) AND B(y,z) AND NOT A(z,x)` | 0.38 | 0.38 | 0.11 | - | 0.33 | 0.33 | 0.14 | 22 | 0.87 | yes | anti-join after a join |
| andnot-dom50 | dom50 | `A(x,y) AND NOT B(x,y)` | 0.38 | 0.38 | 0.06 | - | 0.26 | 0.26 | 0.05 | 22 | 0.67 | yes | small domain: most tuples are removed |
| andnot-dom1000 | dom1000 | `A(x,y) AND NOT B(x,y)` | 0.31 | 0.31 | 0.05 | - | 0.22 | 0.22 | 0.03 | 22 | 0.71 | yes | large domain: almost nothing is removed |
| rel-lt | base | `A(x,y) AND x < y` | 0.28 | 0.28 | 0.07 | - | 0.17 | 0.17 | 0.02 | 21 | 0.62 | yes | a filter that keeps half |
| rel-eq | base | `A(x,y) AND x = y` | 0.25 | 0.25 | 0.05 | - | 0.13 | 0.13 | -0.02 | 21 | 0.52 | yes | a filter that keeps almost nothing |
| rel-const | base | `A(x,y) AND x < 20` | 0.26 | 0.26 | 0.05 | - | 0.15 | 0.15 | 0.01 | 21 | 0.60 | yes | constant bound |
| rel-notlt | base | `A(x,y) AND NOT x < y` | 0.30 | 0.30 | 0.09 | - | 0.15 | 0.15 | 0.00 | 21 | 0.50 | yes | negated constraint |
| rel-assign | base | `A(x,y) AND z = x + y` | 0.33 | 0.32 | 0.12 | - | 0.22 | 0.22 | 0.07 | 21 | 0.67 | yes | an assignment adds a column |
| rel-assign2 | base | `A(x,y) AND B(y,z) AND w = x + z` | 0.38 | 0.37 | 0.10 | - | 0.28 | 0.28 | 0.09 | 22 | 0.75 | yes | assignment after a join |
| rel-joinlt | base | `A(x,y) AND B(y,z) AND x < z` | 0.32 | 0.31 | 0.04 | - | 0.24 | 0.23 | 0.04 | 22 | 0.74 | yes | constraint across a join |
| rel-two | base | `A(x,y) AND x < y AND y < 100` | 0.22 | 0.22 | 0.01 | - | 0.17 | 0.17 | 0.02 | 21 | 0.78 | yes | two constraints |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.39 | 0.39 | 0.11 | - | 0.25 | 0.25 | 0.05 | 22 | 0.64 | yes | union |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.41 | 0.41 | 0.13 | - | 0.28 | 0.28 | 0.09 | 22 | 0.69 | yes | union of filtered operands |
| exists-one | base | `EXISTS y. A(x,y)` | 0.24 | 0.24 | 0.03 | - | 0.22 | 0.22 | 0.07 | 21 | 0.91 | yes | projection |
| exists-join | base | `(EXISTS x. A(x,y)) AND B(y,z)` | 0.35 | 0.35 | 0.08 | - | 0.23 | 0.23 | 0.03 | 22 | 0.67 | yes | projection feeding a join |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.36 | 0.34 | 0.05 | - | 0.29 | 0.29 | 0.09 | 22 | 0.82 | yes | quantifier over a join, guarded |
| exists-wide | base | `(EXISTS z. D(x,y,z)) AND NOT A(x,y)` | 0.30 | 0.30 | 0.04 | - | 0.19 | 0.19 | 0.01 | 22 | 0.64 | yes | projection of a ternary, then anti-join |
| prev-unary | base | `PREV[0,1] C(x)` | 0.17 | 0.17 | -0.02 | - | 0.11 | 0.11 | 0.01 | 20 | 0.64 | yes | one time point back |
| next-unary | base | `NEXT[0,1] C(x)` | 0.21 | 0.21 | 0.02 | - | 0.09 | 0.09 | -0.01 | 20 | 0.41 | yes | one time point ahead: a one-step buffer |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.38 | 0.38 | 0.11 | - | 0.22 | 0.22 | 0.02 | 22 | 0.58 | yes | joined with the previous table |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.29 | 0.28 | 0.01 | - | 0.23 | 0.23 | 0.03 | 22 | 0.80 | yes | joined with the next table |
| prev-first | base | `A(x,y) AND NOT PREV[0,1] A(x,y)` | 0.34 | 0.34 | 0.13 | - | 0.20 | 0.20 | 0.06 | 22 | 0.61 | yes | tuples new since the previous time point |
| prev-join3 | base | `A(x,y) AND PREV[0,1] (B(x,z) AND C(z))` | 0.44 | 0.44 | 0.15 | - | 0.26 | 0.26 | 0.06 | 22 | 0.60 | yes | Prev of a join |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.37 | 0.37 | 0.10 | - | 0.26 | 0.25 | 0.06 | 22 | 0.70 | yes | previous time point with the same timestamp |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.27 | 0.27 | 0.00 | - | 0.20 | 0.20 | 0.01 | 22 | 0.76 | yes | next time point with the same timestamp |
| once-raw0 | base | `ONCE[0,0] C(x)` | 0.18 | 0.18 | -0.01 | - | 0.10 | 0.10 | 0.00 | 21 | 0.55 | yes | the current time point only |
| once-raw5 | base | `ONCE[0,5] C(x)` | 0.22 | 0.22 | 0.03 | - | 0.16 | 0.16 | 0.06 | 21 | 0.73 | yes | unguarded, small predicate: the verdict is the window |
| once-raw20 | base | `ONCE[0,20] C(x)` | 0.26 | 0.26 | 0.08 | - | 0.16 | 0.16 | 0.07 | 22 | 0.62 | yes | window of 200 tuples, at most 200 distinct |
| once-g1 | base | `A(x,y) AND ONCE[0,1] B(x,y)` | 0.42 | 0.42 | 0.15 | - | 0.34 | 0.34 | 0.14 | 22 | 0.80 | yes | guarded: the window is probed, not printed |
| once-g5 | base | `A(x,y) AND ONCE[0,5] B(x,y)` | 0.58 | 0.58 | 0.31 | - | 0.51 | 0.51 | 0.31 | 23 | 0.87 | yes | 240 tuples in the window |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.88 | 0.88 | 0.61 | - | 0.94 | 0.94 | 0.74 | 24 | 1.06 | yes | 2000 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.37 | 1.37 | 1.10 | - | 1.70 | 1.69 | 1.50 | 44 | 1.24 | yes | 20000: half of the 40000 possible tuples |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | 1.25 | 1.25 | 0.98 | - | 1.45 | 1.45 | 1.26 | 94 | 1.16 | yes | the window saturates: every tuple has been seen |
| once-first5 | base | `A(x,y) AND NOT ONCE[1,5] A(x,y)` | 0.76 | 0.76 | 0.55 | - | 0.46 | 0.46 | 0.31 | 22 | 0.61 | yes | first occurrence within the window |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | 1.12 | 1.12 | 0.91 | - | 0.83 | 0.82 | 0.67 | 25 | 0.74 | yes |  |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | 2.09 | 2.07 | 1.86 | - | 1.63 | 1.62 | 1.48 | 44 | 0.78 | yes |  |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | 1.56 | 1.55 | 1.33 | - | 0.79 | 0.79 | 0.64 | 24 | 0.51 | yes | positive lower bound: entries wait before they count |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | 1.81 | 1.80 | 1.58 | - | 0.77 | 0.77 | 0.62 | 35 | 0.43 | yes | a long wait, a short window |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | 0.83 | 0.83 | 0.55 | - | 1.08 | 1.07 | 0.87 | 93 | 1.30 | yes | unbounded: the window only grows |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | 0.77 | 0.77 | 0.56 | - | 0.80 | 0.80 | 0.65 | 89 | 1.03 | yes | first occurrence ever |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | 0.73 | 0.73 | 0.46 | - | 0.74 | 0.74 | 0.54 | 25 | 1.01 | yes | half-open interval |
| onceex-5 | base | `C(x) AND (EXISTS y. ONCE[0,5] A(x,y))` | 0.56 | 0.56 | 0.34 | - | 0.32 | 0.32 | 0.17 | 22 | 0.57 | yes | the window is projected before the guard applies |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | 0.97 | 0.96 | 0.74 | - | 0.34 | 0.34 | 0.20 | 23 | 0.35 | yes |  |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | 1.80 | 1.79 | 1.57 | - | 0.35 | 0.35 | 0.20 | 23 | 0.19 | yes |  |
| onceex-not5 | base | `C(x) AND NOT (EXISTS y. ONCE[1,5] A(x,y))` | 0.88 | 0.85 | 0.62 | - | 0.39 | 0.39 | 0.25 | 22 | 0.45 | yes | negated |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | 2.17 | 2.16 | 1.94 | - | 0.36 | 0.36 | 0.22 | 23 | 0.17 | yes |  |
| once-rate10 | rate10 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.13 | 0.13 | 0.06 | - | 0.12 | 0.12 | 0.06 | 22 | 0.92 | yes | 200 tuples in the window |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | 1.54 | 1.54 | 0.87 | - | 1.41 | 1.41 | 0.97 | 25 | 0.92 | yes | 1600 |
| once-dom50 | dom50 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.74 | 0.73 | 0.41 | - | 0.59 | 0.59 | 0.38 | 24 | 0.81 | yes | 2500 possible tuples: the window nearly saturates |
| once-dom1000 | dom1000 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.67 | 0.67 | 0.41 | - | 0.53 | 0.53 | 0.34 | 24 | 0.78 | yes | a million possible: every tuple new |
| since-bb5 | base | `A(x,y) SINCE[0,5] B(x,y)` | 0.47 | 0.47 | 0.20 | - | 0.37 | 0.37 | 0.18 | 22 | 0.79 | yes | both binary: the left operand must hold at every time point |
| since-bb50 | base | `A(x,y) SINCE[0,50] B(x,y)` | 0.60 | 0.60 | 0.33 | - | 0.42 | 0.41 | 0.21 | 24 | 0.69 | yes |  |
| since-bb500 | base | `A(x,y) SINCE[0,500] B(x,y)` | 0.59 | 0.57 | 0.30 | - | 0.37 | 0.36 | 0.17 | 34 | 0.61 | yes |  |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 0.46 | 0.46 | 0.17 | - | 0.39 | 0.39 | 0.18 | 22 | 0.85 | yes | unary left operand |
| since-u50 | base | `B(x,y) AND (C(x) SINCE[0,50] A(x,y))` | 0.58 | 0.57 | 0.28 | - | 0.43 | 0.43 | 0.22 | 24 | 0.75 | yes |  |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 0.57 | 0.57 | 0.28 | - | 0.45 | 0.45 | 0.25 | 34 | 0.79 | yes |  |
| since-nu5 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,5] A(x,y))` | 0.74 | 0.73 | 0.44 | - | 0.76 | 0.74 | 0.54 | 23 | 1.03 | yes | negated unary left operand |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 0.95 | 0.93 | 0.64 | - | 0.81 | 0.80 | 0.60 | 25 | 0.86 | yes |  |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | 0.88 | 0.87 | 0.57 | - | 0.87 | 0.86 | 0.66 | 35 | 1.00 | yes |  |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | 0.89 | 0.88 | 0.59 | - | 0.68 | 0.68 | 0.47 | 23 | 0.76 | yes | negated binary left operand |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | 1.35 | 1.34 | 1.05 | - | 0.94 | 0.94 | 0.73 | 24 | 0.69 | yes |  |
| since-lb | base | `A(x,y) SINCE[2,500] B(x,y)` | 1.15 | 1.12 | 0.85 | - | 0.46 | 0.46 | 0.26 | 37 | 0.40 | yes | positive lower bound |
| since-inf | base | `C(x) SINCE[5,*) A(x,y)` | 0.47 | 0.47 | 0.25 | - | 0.34 | 0.34 | 0.19 | 55 | 0.71 | yes | unbounded |
| ev-g1 | base | `A(x,y) AND EVENTUALLY[0,1] B(x,y)` | 0.58 | 0.57 | 0.30 | - | 0.39 | 0.39 | 0.19 | 22 | 0.68 | yes | one time point of delay |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 0.75 | 0.73 | 0.46 | - | 0.75 | 0.74 | 0.55 | 25 | 1.00 | yes | verdicts delayed by 20 time points |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.52 | 1.52 | 1.25 | - | 1.81 | 1.81 | 1.62 | 56 | 1.20 | yes | 500 time points buffered |
| ev-n1 | base | `A(x,y) AND NOT EVENTUALLY[0,1] B(x,y)` | 0.60 | 0.59 | 0.32 | - | 0.46 | 0.45 | 0.26 | 22 | 0.76 | yes | negated (the P2 shape) |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 0.89 | 0.83 | 0.56 | - | 0.76 | 0.75 | 0.55 | 25 | 0.85 | yes |  |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | 1.81 | 1.81 | 1.54 | - | 1.97 | 1.93 | 1.73 | 56 | 1.09 | yes |  |
| ev-raw5 | base | `EVENTUALLY[0,5] C(x)` | 0.22 | 0.22 | 0.04 | - | 0.15 | 0.15 | 0.06 | 22 | 0.69 | yes | unguarded, small predicate |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | 1.19 | 1.19 | 0.97 | - | 0.38 | 0.38 | 0.24 | 23 | 0.32 | yes | quantifier over the future window |
| until-bb5 | base | `A(x,y) UNTIL[0,5] B(x,y)` | 0.46 | 0.45 | 0.18 | - | 0.31 | 0.31 | 0.11 | 23 | 0.68 | yes | both binary |
| until-bb50 | base | `A(x,y) UNTIL[0,50] B(x,y)` | 0.47 | 0.47 | 0.20 | - | 0.35 | 0.35 | 0.15 | 24 | 0.75 | yes |  |
| until-bb500 | base | `A(x,y) UNTIL[0,500] B(x,y)` | 0.59 | 0.58 | 0.30 | - | 0.42 | 0.42 | 0.22 | 39 | 0.72 | yes |  |
| until-u5 | base | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.43 | 0.43 | 0.13 | - | 0.36 | 0.36 | 0.16 | 23 | 0.85 | yes | unary left operand |
| until-u50 | base | `B(x,y) AND (C(x) UNTIL[0,50] A(x,y))` | 0.49 | 0.48 | 0.19 | - | 0.40 | 0.40 | 0.19 | 25 | 0.82 | yes |  |
| until-nu20 | base | `B(x,y) AND ((NOT C(x)) UNTIL[0,20] A(x,y))` | 0.74 | 0.73 | 0.44 | - | 0.80 | 0.79 | 0.59 | 25 | 1.08 | yes | negated unary left operand |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 0.80 | 0.79 | 0.52 | - | 0.62 | 0.61 | 0.42 | 26 | 0.77 | yes | the same timestamp only: 60 time points |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | 1.14 | 1.14 | 0.87 | - | 1.11 | 1.11 | 0.91 | 33 | 0.97 | yes | 180 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.56 | 1.56 | 1.29 | - | 1.62 | 1.61 | 1.41 | 52 | 1.04 | yes | 660 time points buffered under the conjunction |
| burst-p2 | burst | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,5] C(y)` | 0.35 | 0.35 | 0.09 | - | 0.26 | 0.26 | 0.09 | 26 | 0.75 | yes | the P2 policy shape |
| burst-u1 | burst | `A(x,y) UNTIL[0,1] B(x,y)` | 0.55 | 0.55 | 0.28 | - | 0.37 | 0.37 | 0.18 | 25 | 0.68 | yes | Until over 120 time points |
| burst-u5 | burst | `A(x,y) UNTIL[0,5] B(x,y)` | 0.44 | 0.44 | 0.17 | - | 0.36 | 0.36 | 0.17 | 29 | 0.82 | yes |  |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.50 | 0.50 | 0.22 | - | 0.45 | 0.45 | 0.24 | 34 | 0.89 | yes | unary left operand |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | 1.02 | 1.02 | 0.75 | - | 1.21 | 1.21 | 1.02 | 34 | 1.19 | yes | the past on the same log, for comparison |
| burst-p3 | burst | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.60 | 0.59 | 0.33 | - | 0.40 | 0.40 | 0.20 | 32 | 0.67 | yes | the P3 policy shape |
| nest-oo5 | base | `A(x,y) AND ONCE[0,5] (B(y,z) AND ONCE[0,5] C(z))` | 0.53 | 0.52 | 0.23 | - | 0.46 | 0.45 | 0.25 | 22 | 0.87 | yes | a window over a window |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | 1.32 | 1.32 | 1.03 | - | 1.04 | 1.04 | 0.83 | 24 | 0.79 | yes |  |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | 2.50 | 2.50 | 2.21 | - | 1.91 | 1.91 | 1.70 | 25 | 0.76 | yes |  |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | 0.81 | 0.80 | 0.72 | - | 0.32 | 0.32 | 0.24 | 24 | 0.39 | yes | a long outer window, on the thin log |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | 1.17 | 1.16 | 0.87 | - | 1.06 | 1.06 | 0.86 | 24 | 0.91 | yes | future over past |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | 1.42 | 1.41 | 1.12 | - | 1.14 | 1.14 | 0.93 | 25 | 0.80 | yes | past over future |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | 1.03 | 1.03 | 0.74 | - | 0.90 | 0.90 | 0.69 | 25 | 0.87 | yes | a window as the left operand of Since |
| nest-notso | base | `A(x,y) AND NOT ((B(x,y) SINCE[0,20] A(x,y)) AND ONCE[0,20] C(y))` | 0.61 | 0.61 | 0.32 | - | 0.44 | 0.44 | 0.23 | 23 | 0.71 | yes | negated Since |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 0.60 | 0.60 | 0.31 | - | 0.41 | 0.41 | 0.21 | 23 | 0.68 | yes | anti-join with a Since |
| nest-notuntil | base | `A(x,y) AND NOT (C(x) UNTIL[0,20] B(x,y))` | 0.52 | 0.51 | 0.22 | - | 0.48 | 0.48 | 0.27 | 24 | 0.92 | yes | anti-join with an Until |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | 1.23 | 1.23 | 0.95 | - | 1.25 | 1.25 | 1.05 | 28 | 1.02 | yes | last occurrence: past and future together |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 0.41 | 0.41 | 0.21 | - | 0.23 | 0.23 | 0.08 | 22 | 0.55 | yes | grouped count, about 200 groups |
| agg-sum | base | `r <- SUM y; x A(x,y)` | 0.39 | 0.39 | 0.19 | - | 0.23 | 0.23 | 0.08 | 22 | 0.58 | yes |  |
| agg-min | base | `r <- MIN y; x A(x,y)` | 0.38 | 0.38 | 0.17 | - | 0.25 | 0.25 | 0.11 | 22 | 0.67 | yes |  |
| agg-max | base | `r <- MAX y; x A(x,y)` | 0.38 | 0.38 | 0.18 | - | 0.23 | 0.23 | 0.08 | 22 | 0.60 | yes |  |
| agg-avg | base | `r <- AVG y; x A(x,y)` | 0.45 | 0.45 | 0.24 | - | 0.33 | 0.33 | 0.18 | 23 | 0.74 | yes |  |
| agg-med | base | `r <- MED y; x A(x,y)` | 0.48 | 0.47 | 0.26 | - | 0.37 | 0.37 | 0.22 | 23 | 0.77 | yes | the median needs the whole group |
| agg-nogroup | base | `r <- CNT y A(x,y)` | 0.23 | 0.23 | 0.02 | - | 0.14 | 0.14 | -0.01 | 22 | 0.59 | yes | one group |
| agg-join | base | `r <- CNT z; x (A(x,y) AND B(y,z))` | 0.34 | 0.34 | 0.07 | - | 0.27 | 0.27 | 0.07 | 23 | 0.78 | yes | aggregation of a join |
| aggonce-cnt5 | base | `r <- CNT y; x ONCE[0,5] A(x,y)` | 0.81 | 0.81 | 0.60 | - | 0.51 | 0.51 | 0.36 | 23 | 0.63 | yes | grouped count of the window |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | 1.09 | 1.08 | 0.87 | - | 0.87 | 0.86 | 0.72 | 25 | 0.79 | yes |  |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | 1.11 | 1.11 | 0.91 | - | 1.36 | 1.34 | 1.19 | 40 | 1.22 | yes |  |
| aggonce-sum5 | base | `r <- SUM y; x ONCE[0,5] A(x,y)` | 0.73 | 0.73 | 0.52 | - | 0.56 | 0.55 | 0.41 | 23 | 0.76 | yes |  |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | 1.04 | 1.04 | 0.83 | - | 0.83 | 0.83 | 0.68 | 24 | 0.80 | yes |  |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | 1.11 | 1.11 | 0.90 | - | 1.32 | 1.32 | 1.17 | 40 | 1.18 | yes |  |
| aggonce-min5 | base | `r <- MIN y; x ONCE[0,5] A(x,y)` | 0.74 | 0.72 | 0.51 | - | 0.71 | 0.69 | 0.55 | 23 | 0.96 | yes | the extremum leaves with its tuple: an order per group |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | 0.76 | 0.76 | 0.55 | - | 1.01 | 1.01 | 0.86 | 26 | 1.34 | yes |  |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | 0.80 | 0.80 | 0.59 | - | 0.95 | 0.95 | 0.80 | 26 | 1.18 | yes |  |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | 0.91 | 0.90 | 0.70 | - | 0.81 | 0.81 | 0.66 | 23 | 0.89 | yes |  |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | 1.35 | 1.34 | 1.13 | - | 1.41 | 1.38 | 1.24 | 25 | 1.05 | yes |  |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | 1.09 | 1.08 | 0.88 | - | 1.09 | 1.09 | 0.94 | 24 | 1.00 | yes |  |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | 1.67 | 1.66 | 1.45 | - | 1.65 | 1.65 | 1.50 | 25 | 0.99 | yes |  |
| aggonce-c5 | base | `r <- CNT x ONCE[0,5] C(x)` | 0.18 | 0.18 | -0.01 | - | 0.11 | 0.11 | 0.01 | 22 | 0.59 | yes | closed left operand, no group: the fused window |
| aggonce-c50 | base | `r <- CNT x ONCE[0,50] C(x)` | 0.23 | 0.22 | 0.04 | - | 0.15 | 0.15 | 0.05 | 22 | 0.66 | yes |  |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.18 | 0.18 | -0.00 | - | 0.15 | 0.15 | 0.05 | 24 | 0.80 | yes |  |
| aggonce-c2000 | base | `r <- CNT x ONCE[0,2000] C(x)` | 0.18 | 0.18 | -0.00 | - | 0.13 | 0.13 | 0.04 | 27 | 0.72 | yes |  |
| aggonce-wide | base | `r <- CNT z; x,y ONCE[0,5] D(x,y,z)` | 0.42 | 0.42 | 0.27 | - | 0.24 | 0.24 | 0.15 | 22 | 0.56 | yes | two group columns over a ternary window |
| aggonce-rate10 | rate10 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.44 | 0.44 | 0.37 | - | 0.29 | 0.29 | 0.25 | 23 | 0.68 | yes | the same sum as the rate and the domain grow |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.58 | 1.58 | 1.16 | - | 1.31 | 1.31 | 1.03 | 25 | 0.83 | yes |  |
| aggonce-dom50 | dom50 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.54 | 0.54 | 0.29 | - | 0.49 | 0.48 | 0.35 | 24 | 0.91 | yes | 50 groups, many tuples each |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.93 | 1.93 | 1.70 | - | 1.51 | 1.51 | 1.39 | 24 | 0.78 | yes | up to 840 groups of one or two tuples |
| aggev-cnt5 | base | `r <- CNT y; x EVENTUALLY[0,5] A(x,y)` | 0.97 | 0.97 | 0.76 | - | 0.57 | 0.57 | 0.42 | 23 | 0.59 | yes | the window completes late |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | 1.64 | 1.64 | 1.43 | - | 0.87 | 0.87 | 0.73 | 24 | 0.53 | yes |  |
| aggguard-cnt | base | `A(x,y) AND (r <- CNT z; y B(y,z)) AND r < 3` | 0.51 | 0.51 | 0.24 | - | 0.39 | 0.39 | 0.19 | 23 | 0.75 | yes | aggregate joined and filtered |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | 0.86 | 0.86 | 0.63 | - | 0.55 | 0.55 | 0.41 | 24 | 0.65 | yes | aggregate of a window, guarded |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | 1.18 | 1.18 | 0.96 | - | 0.85 | 0.85 | 0.71 | 24 | 0.72 | yes | aggregate of a window, anti-joined |
| let-once | base | `LET P(x) = ONCE[0,50] C(x) IN A(x,y) AND P(x)` | 0.36 | 0.36 | 0.14 | - | 0.23 | 0.23 | 0.08 | 22 | 0.63 | yes | a window bound once, used as a predicate |
| let-twice | base | `LET Q(x,y) = A(x,y) AND B(y,x) IN Q(x,y) AND ONCE[0,50] Q(y,x)` | 0.34 | 0.34 | 0.07 | - | 0.24 | 0.24 | 0.04 | 22 | 0.70 | yes | one definition used twice, permuted |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.32 | 0.32 | 0.03 | - | 0.26 | 0.26 | 0.06 | 22 | 0.80 | yes | a negated definition |
| let-nested | base | `LET P(x,y) = A(x,y) AND NOT B(x,y) IN LET Q(x) = EXISTS y. P(x,y) IN C(x) AND Q(x)` | 0.33 | 0.32 | 0.03 | - | 0.28 | 0.28 | 0.08 | 22 | 0.87 | yes | two levels |
| wide-once5 | base | `D(x,y,z) AND ONCE[0,5] D(x,y,z)` | 0.27 | 0.25 | 0.09 | - | 0.18 | 0.18 | 0.09 | 22 | 0.67 | yes | three-column tuples in the window |
| wide-once50 | base | `D(x,y,z) AND ONCE[0,50] D(x,y,z)` | 0.34 | 0.33 | 0.17 | - | 0.22 | 0.22 | 0.13 | 23 | 0.65 | yes |  |
| wide-once500 | base | `D(x,y,z) AND ONCE[0,500] D(x,y,z)` | 0.46 | 0.46 | 0.30 | - | 0.41 | 0.41 | 0.33 | 29 | 0.90 | yes |  |
| wide-first | base | `D(x,y,z) AND NOT ONCE[1,50] D(x,y,z)` | 0.40 | 0.40 | 0.24 | - | 0.19 | 0.19 | 0.10 | 23 | 0.48 | yes | first occurrence of a ternary tuple |
| wide-ev | base | `D(x,y,z) AND EVENTUALLY[0,20] D(x,y,z)` | 0.32 | 0.32 | 0.17 | - | 0.21 | 0.21 | 0.12 | 22 | 0.65 | yes |  |
| wide-since | base | `D(x,y,z) SINCE[0,20] D(z,y,x)` | 0.27 | 0.27 | 0.12 | - | 0.16 | 0.16 | 0.07 | 22 | 0.57 | yes | Since with permuted ternary operands |
| wide-until | base | `D(x,y,z) UNTIL[0,20] D(z,y,x)` | 0.25 | 0.25 | 0.09 | - | 0.16 | 0.16 | 0.07 | 22 | 0.62 | yes |  |
| wide-oncejoin | base | `D(x,y,z) AND ONCE[0,50] (A(x,y) AND B(y,z))` | 0.46 | 0.46 | 0.16 | - | 0.35 | 0.35 | 0.11 | 23 | 0.77 | yes | a join inside the window |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 0.49 | 0.49 | 0.21 | - | 0.42 | 0.42 | 0.19 | 22 | 0.84 | yes | 88 tuples in the window |
| long-g100 | long | `A(x,y) AND ONCE[0,100] B(x,y)` | 0.76 | 0.76 | 0.48 | - | 0.63 | 0.63 | 0.41 | 24 | 0.83 | yes | 808 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | 1.18 | 1.18 | 0.90 | - | 1.53 | 1.53 | 1.31 | 32 | 1.30 | yes | 8008 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.33 | 1.33 | 1.04 | - | 1.56 | 1.56 | 1.33 | 97 | 1.17 | yes | 80008: twice the 40000 possible tuples |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | 1.02 | 1.00 | 0.74 | - | 0.66 | 0.66 | 0.47 | 24 | 0.65 | yes |  |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | 1.71 | 1.70 | 1.44 | - | 1.29 | 1.29 | 1.10 | 95 | 0.76 | yes |  |
| long-ev100 | long | `A(x,y) AND NOT EVENTUALLY[0,100] B(x,y)` | 0.94 | 0.94 | 0.65 | - | 0.85 | 0.85 | 0.63 | 24 | 0.91 | yes | 100 time points buffered |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | 1.44 | 1.43 | 1.15 | - | 1.69 | 1.69 | 1.47 | 38 | 1.18 | yes | 1000 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 0.58 | 0.58 | 0.27 | - | 0.43 | 0.43 | 0.21 | 23 | 0.74 | yes |  |
| long-cnt100 | long | `r <- CNT x ONCE[0,100] C(x)` | 0.31 | 0.31 | 0.09 | - | 0.31 | 0.30 | 0.19 | 23 | 0.99 | yes | the fused count over 400 tuples |
| long-cnt10000 | long | `r <- CNT x ONCE[0,10000] C(x)` | 0.39 | 0.39 | 0.17 | - | 0.25 | 0.25 | 0.13 | 34 | 0.63 | yes | over 40000 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | 2.87 | 2.87 | 2.61 | - | 1.99 | 1.98 | 1.79 | 24 | 0.69 | yes | grouped sum over 800 tuples |
| pol-p2 | base | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,6] C(y)` | 0.38 | 0.38 | 0.16 | - | 0.24 | 0.24 | 0.10 | 22 | 0.64 | yes | P2: no report within six seconds |
| pol-p3 | base | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.64 | 0.64 | 0.37 | - | 0.41 | 0.41 | 0.21 | 23 | 0.65 | yes | P3: no earlier authorisation |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | 1.89 | 1.88 | 1.59 | - | 0.98 | 0.98 | 0.78 | 25 | 0.52 | yes | an A without a matching B in the window |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | 0.79 | 0.79 | 0.50 | - | 0.46 | 0.46 | 0.25 | 23 | 0.59 | yes | a nested chain of conditions |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | 0.55 | 0.55 | 0.34 | - | 0.51 | 0.51 | 0.36 | 25 | 0.93 | yes | a count over a window against a threshold |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.95 | 0.95 | 0.73 | - | 0.56 | 0.56 | 0.41 | 25 | 0.59 | yes | a sum over a window, anti-joined and thresholded |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | 0.54 | 0.54 | 0.26 | - | 0.45 | 0.44 | 0.25 | 23 | 0.83 | yes | first occurrence of a joined pair |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 0.88 | 0.87 | 0.58 | - | 1.05 | 1.05 | 0.84 | 28 | 1.20 | yes | past and future conditions together |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 0.86 | 0.84 | 0.56 | - | 1.28 | 1.27 | 1.07 | 46 | 1.49 | yes | the same on the bursty log |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 0.46 | 0.46 | 0.24 | - | 0.25 | 0.25 | 0.10 | 22 | 0.54 | yes | a Let-bound condition used positively and negatively |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.36 | 0.36 | 0.08 | - | 0.25 | 0.25 | 0.05 | 23 | 0.70 | yes | a one-test past regex, guarded |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.38 | 0.38 | 0.10 | - | 0.25 | 0.25 | 0.05 | 23 | 0.67 | yes | the same over a longer window |
| match-palt | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? + B(x,y)?)` | 0.37 | 0.37 | 0.10 | - | 0.29 | 0.29 | 0.09 | 23 | 0.79 | yes | a choice: two tables per step |
| match-pseq | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? . B(x,y)?)` | 0.37 | 0.36 | 0.09 | - | 0.23 | 0.23 | 0.04 | 22 | 0.64 | yes | a concatenation: the derivative walks two states |
| match-pstar | base | `A(x,y) AND MATCHP[0,10] (B(x,y)? . (A(x,y)? . B(x,y)?)*)` | 0.58 | 0.58 | 0.31 | - | 0.30 | 0.30 | 0.10 | 23 | 0.51 | yes | a star: the derivative set grows |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.36 | 0.36 | 0.08 | - | 0.28 | 0.28 | 0.08 | 23 | 0.78 | yes | the future twin, which buffers the window |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 0.50 | 0.50 | 0.23 | - | 0.40 | 0.39 | 0.19 | 24 | 0.79 | yes | a choice in the future |
| match-fseq | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? . B(x,y)?)` | 0.43 | 0.43 | 0.16 | - | 0.24 | 0.24 | 0.04 | 24 | 0.56 | yes | a concatenation in the future |
| match-fburst | burst | `A(x,y) AND MATCHF[0,3] B(x,y)?` | 0.61 | 0.60 | 0.33 | - | 0.46 | 0.46 | 0.27 | 28 | 0.77 | yes | the future regex on the bursty log |
| match-pnarrow | base | `C(x) AND MATCHP[0,20] (EXISTS y. A(x,y))?` | 0.31 | 0.30 | 0.08 | - | 0.24 | 0.24 | 0.09 | 22 | 0.78 | yes | the operand is narrower than the node's frame |
| match-pcnt | base | `r <- CNT x MATCHP[0,20] C(x)?` | 0.23 | 0.23 | 0.04 | - | 0.12 | 0.12 | 0.02 | 22 | 0.52 | yes | an aggregate over a past regex |
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | unmonitorable | - | - | - | 0.33 | 0.33 | 0.13 | 22 | - | yes | a short window, the trigger at the conjunct's frame |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | unmonitorable | - | - | - | 0.31 | 0.31 | 0.11 | 24 | - | yes | a longer window |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | unmonitorable | - | - | - | 0.44 | 0.44 | 0.25 | 24 | - | yes | a positive lower bound: the window starts empty |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | unmonitorable | - | - | - | 0.33 | 0.33 | 0.13 | 56 | - | yes | unbounded |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | unmonitorable | - | - | - | 0.33 | 0.33 | 0.13 | 22 | - | yes | the trigger narrower than the conjunct |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | 1.64 | 1.63 | 1.36 | - | 0.23 | 0.23 | 0.03 | 22 | 0.14 | yes | PAST_ALWAYS as a conjunct: the left operand B(x,y) AND FALSE |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | unmonitorable | - | - | - | 0.34 | 0.34 | 0.14 | 23 | - | yes | the release twin of atrig-5 |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | unmonitorable | - | - | - | 0.39 | 0.39 | 0.19 | 24 | - | yes | a longer window |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | unmonitorable | - | - | - | 0.47 | 0.47 | 0.27 | 24 | - | yes | a positive lower bound |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | unmonitorable | - | - | - | 0.37 | 0.37 | 0.17 | 23 | - | yes | the release narrower than the conjunct |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | unmonitorable | - | - | - | 0.33 | 0.33 | 0.13 | 23 | - | yes | releases that decide the verdict |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | unmonitorable | - | - | - | 0.73 | 0.73 | 0.53 | 100 | - | yes | a negated left operand through the freeze rewrite |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | unmonitorable | - | - | - | 0.94 | 0.92 | 0.73 | 25 | - | yes | a temporal conjunct |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | 1.79 | 1.78 | 1.51 | - | 0.24 | 0.24 | 0.04 | 23 | 0.13 | yes | ALWAYS as a conjunct: the left operand B(x,y) AND FALSE (Rewriting.thy) |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | - | 0.02 | 0.02 | 0.00 | 21 | 0.80 | yes | no temporal operator under the freeze: the cost of FRZ itself |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.01 | - | 0.05 | 0.05 | 0.02 | 22 | 1.26 | yes | a past window over the frozen predicate |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.08 | 0.08 | 0.05 | - | 0.07 | 0.07 | 0.05 | 23 | 0.89 | yes | a wider one |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | 0.27 | 0.27 | 0.24 | - | 0.13 | 0.13 | 0.10 | 29 | 0.47 | yes | wider still |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 0.71 | 0.70 | 0.68 | - | 0.12 | 0.12 | 0.10 | 31 | 0.17 | yes | the unbounded past |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | - | 0.05 | 0.05 | 0.02 | 22 | 0.88 | yes | a window that misses the current time point |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.01 | - | 0.02 | 0.02 | -0.00 | 21 | 0.60 | yes | the previous time point |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | 0.06 | 0.06 | 0.02 | - | 0.04 | 0.04 | 0.01 | 22 | 0.70 | yes | a Since whose interval misses the current time point |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.02 | - | 0.05 | 0.05 | 0.02 | 22 | 0.96 | yes | the future dual of frz-oncelb |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | 0.10 | 0.10 | 0.07 | - | 0.03 | 0.03 | 0.00 | 21 | 0.30 | yes | and of frz-sincelb |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.09 | 0.09 | 0.06 | - | 0.07 | 0.07 | 0.05 | 25 | 0.78 | yes | a frozen formula that lags: the window is replayed |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.08 | 0.08 | 0.06 | - | 0.14 | 0.14 | 0.12 | 28 | 1.66 | yes | it lags, and the frozen predicate is negated: nothing to hoist |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.08 | 0.08 | 0.06 | - | 0.11 | 0.11 | 0.09 | 27 | 1.35 | yes | it lags, and the frozen predicate is the left operand of a Since |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.07 | 0.07 | 0.04 | - | 0.07 | 0.07 | 0.05 | 26 | 1.06 | yes | frz-neglag with a lag of 30 time points: many pending verdicts |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.11 | 0.10 | 0.08 | - | 0.14 | 0.14 | 0.12 | 28 | 1.34 | yes | and frz-sincelag |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.01 | - | 0.02 | 0.02 | -0.00 | 21 | 0.66 | yes | the next time point |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.02 | - | 0.05 | 0.05 | 0.03 | 22 | 1.07 | yes | a future window |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | 0.07 | 0.07 | 0.03 | - | 0.04 | 0.04 | 0.01 | 23 | 0.63 | yes | the frozen predicate in Since's right operand |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.03 | - | 0.03 | 0.03 | 0.01 | 22 | 0.62 | yes | and in Until's |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.04 | - | 0.04 | 0.04 | 0.02 | 22 | 0.71 | yes | a temporal formula frozen |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 1.31 | 1.30 | 1.29 | - | 0.03 | 0.03 | 0.01 | 22 | 0.02 | yes | two freezes, nested |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 0.06 | 0.06 | 0.03 | - | 0.06 | 0.06 | 0.03 | 23 | 0.94 | yes | a binary frozen predicate |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.02 | - | 0.06 | 0.06 | 0.04 | 23 | 1.18 | yes | an aggregation over the frozen window |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.04 | - | 0.04 | 0.04 | 0.02 | 22 | 0.71 | yes | a projection over it |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 0.06 | 0.06 | 0.03 | - | 0.05 | 0.04 | 0.02 | 22 | 0.77 | yes | the freeze under a conjunction |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.02 | - | 0.04 | 0.04 | 0.02 | 22 | 1.02 | yes | frz-once20 on 250 time points |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.14 | 0.14 | 0.09 | - | 0.12 | 0.12 | 0.08 | 24 | 0.86 | yes | and on 1000 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 0.00 | - | 0.02 | 0.02 | -0.00 | 21 | 1.06 | yes | frz-now on 250 time points |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.00 | - | 0.04 | 0.04 | 0.00 | 21 | 0.74 | yes | and on 1000 |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | unmonitorable | - | - | - | 0.54 | 0.54 | 0.44 | 34 | - | yes | nested releases with 0 in their intervals below a freeze: the right operands are shared |
| frzrw-once | base | `C(x) AND ONCE[0,5] NOT B(x,x)` | 0.46 | 0.46 | 0.20 | - | 0.18 | 0.18 | 0.02 | 22 | 0.38 | yes | the guard frozen into a past window |
| frzrw-once20 | base | `C(x) AND ONCE[0,20] NOT B(x,x)` | 0.54 | 0.54 | 0.28 | - | 0.18 | 0.17 | 0.01 | 22 | 0.33 | yes | a wider one |
| frzrw-oncelb | base | `C(x) AND ONCE[2,10] NOT B(x,x)` | 0.67 | 0.65 | 0.39 | - | 0.35 | 0.35 | 0.19 | 25 | 0.52 | yes | a window that misses the current time point |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | 1.47 | 1.47 | 1.19 | - | 0.27 | 0.26 | 0.07 | 22 | 0.18 | yes | a binary guard |
| frzrw-sincer | base | `C(x) AND (C(x) SINCE[0,5] NOT B(x,x))` | 0.48 | 0.48 | 0.22 | - | 0.15 | 0.15 | -0.01 | 22 | 0.30 | yes | into Since's right operand |
| frzrw-sincelb | base | `C(x) AND ((EXISTS y. A(x,y)) SINCE[1,5] NOT B(x,x))` | 0.81 | 0.81 | 0.52 | - | 0.65 | 0.65 | 0.44 | 23 | 0.80 | yes | and with an interval that misses the current time point |
| frzrw-ev | base | `C(x) AND EVENTUALLY[0,5] NOT B(x,x)` | 0.40 | 0.40 | 0.14 | - | 0.15 | 0.15 | -0.01 | 22 | 0.38 | yes | into a future window |
| frzrw-untilr | base | `C(x) AND (C(x) UNTIL[0,5] NOT B(x,x))` | 0.46 | 0.46 | 0.19 | - | 0.15 | 0.15 | -0.01 | 22 | 0.34 | yes | into Until's right operand |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | 0.45 | 0.44 | 0.15 | - | 0.39 | 0.39 | 0.16 | 23 | 0.88 | yes | a rare guard outside a negated Since, whose left operand restricts the right one by NEXT |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | unmonitorable | - | - | - | 0.30 | 0.30 | 0.07 | 23 | - | yes | and outside a disjunction |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | 0.43 | 0.43 | 0.14 | - | 0.42 | 0.42 | 0.18 | 53 | 0.97 | yes | a rare guard outside a Since with a large left operand: frozen |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | unmonitorable | - | - | - | 0.32 | 0.32 | 0.12 | 23 | - | yes | an interval without 0: the left operand restricts the right one, without a guard |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | unmonitorable | - | - | - | 0.30 | 0.30 | 0.10 | 23 | - | yes | and its future dual |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 1.45 | 1.45 | 1.30 | - | 0.19 | 0.19 | 0.08 | 23 | 0.13 | yes | below a past window, a frequent guard outside |
| rst-since1-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y))` | 0.54 | 0.54 | 0.24 | - | 0.45 | 0.45 | 0.21 | 23 | 0.83 | yes | and a rare guard outside |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 1.26 | 1.26 | 1.11 | - | 0.19 | 0.19 | 0.08 | 23 | 0.15 | yes | an interval with 0: only distance 0 needs the frequent guard |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 0.45 | 0.45 | 0.15 | - | 0.32 | 0.32 | 0.08 | 23 | 0.71 | yes | and a rare guard outside |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 0.84 | 0.84 | 0.69 | - | 0.26 | 0.26 | 0.16 | 25 | 0.32 | yes | a comparison as the right operand |
| rst-since0-d | base | `D(x,x,y) AND ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] x > 100)` | 0.44 | 0.44 | 0.15 | - | 0.33 | 0.33 | 0.09 | 23 | 0.74 | yes | and directly under a rare guard, where the split gains nothing |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 0.85 | 0.85 | 0.70 | - | 0.20 | 0.20 | 0.10 | 22 | 0.24 | yes | rst-since0-o with Until |
| inf-since | base | `A(x,y) SINCE[0,*) B(x,y)` | 0.50 | 0.50 | 0.23 | - | 0.35 | 0.35 | 0.16 | 55 | 0.71 | yes | unbounded Since |
| inf-sincelb | base | `A(x,y) SINCE[5,*) B(x,y)` | 0.54 | 0.54 | 0.27 | - | 0.35 | 0.35 | 0.15 | 55 | 0.65 | yes | with a lower bound |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | 1.44 | 1.44 | 1.22 | - | 1.09 | 1.09 | 0.94 | 82 | 0.76 | yes | with a negated left operand |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.30 | 0.30 | 0.02 | - | 0.20 | 0.20 | 0.00 | 22 | 0.67 | yes | Prev with an unbounded interval |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | 0.96 | 0.96 | 0.75 | - | 0.89 | 0.89 | 0.74 | 93 | 0.93 | yes | an aggregation over the whole past |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 0.42 | 0.42 | 0.13 | - | 0.26 | 0.26 | 0.06 | 22 | 0.63 | yes | an implication under a guard |
| der-forall | base | `C(x) AND FORALL y. (A(x,y) IMPLIES y < 150)` | 0.25 | 0.25 | 0.03 | - | 0.19 | 0.18 | 0.04 | 22 | 0.74 | yes | a universal quantifier: an anti-join with a filter |
| der-true | base | `A(x,y) AND TRUE` | 0.25 | 0.25 | 0.04 | - | 0.15 | 0.15 | -0.00 | 22 | 0.60 | yes | a trivially true conjunct |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.31 | 0.31 | 0.03 | - | 0.23 | 0.23 | 0.03 | 22 | 0.74 | yes | a trivially false disjunct |
| der-guardhist | base | `C(x) AND HISTORICALLY[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.50 | 0.50 | 0.21 | - | 0.42 | 0.42 | 0.22 | 22 | 0.85 | yes | a guarded past Always |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.58 | 0.58 | 0.29 | - | 0.37 | 0.37 | 0.17 | 22 | 0.64 | yes | a guarded future Always |
| term-mul | base | `A(x,y) AND z = x * y` | 0.32 | 0.32 | 0.11 | - | 0.21 | 0.21 | 0.06 | 21 | 0.66 | yes | multiplication |
| term-mod | base | `A(x,y) AND z = x MOD 7` | 0.31 | 0.31 | 0.10 | - | 0.21 | 0.21 | 0.06 | 21 | 0.66 | yes | remainder |
| term-div | base | `A(x,y) AND z = x / 3` | 0.32 | 0.32 | 0.11 | - | 0.21 | 0.21 | 0.06 | 21 | 0.66 | yes | division |
| term-neg | base | `A(x,y) AND z = -x` | 0.32 | 0.32 | 0.11 | - | 0.18 | 0.18 | 0.03 | 21 | 0.55 | yes | negation |
| term-i2f | base | `A(x,y) AND z = i2f(x)` | 0.33 | 0.33 | 0.12 | - | 0.23 | 0.23 | 0.08 | 22 | 0.71 | yes | to a float |
| term-f2i | base | `A(x,y) AND z = f2i(i2f(x) + 0.5)` | 0.32 | 0.32 | 0.12 | - | 0.18 | 0.18 | 0.03 | 22 | 0.55 | yes | float arithmetic and back |
| term-modfilt | base | `A(x,y) AND x MOD 10 = 0` | 0.27 | 0.27 | 0.06 | - | 0.13 | 0.13 | -0.01 | 21 | 0.51 | yes | a constraint over a term |
| term-chain | base | `A(x,y) AND z = x + y AND w = z * 2 AND w < 300` | 0.30 | 0.30 | 0.10 | - | 0.21 | 0.21 | 0.06 | 22 | 0.69 | yes | assignments feeding assignments and a filter |
| term-tp | base | `A(x,y) AND tp(i)` | 0.38 | 0.37 | 0.17 | - | 0.22 | 0.21 | 0.07 | 22 | 0.57 | yes | the time point as a column |
| term-ts | base | `A(x,y) AND ts(t) AND t MOD 10 = 0` | 0.28 | 0.28 | 0.07 | - | 0.19 | 0.19 | 0.04 | 22 | 0.67 | yes | the timestamp as a column, filtered |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | 1.17 | 1.17 | 0.96 | - | 1.10 | 1.10 | 0.95 | 24 | 0.94 | yes | AVG over a past window |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | 2.00 | 2.00 | 1.80 | - | 1.68 | 1.68 | 1.53 | 27 | 0.84 | yes | MED over a wide one |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 0.71 | 0.71 | 0.44 | - | 0.54 | 0.54 | 0.35 | 23 | 0.76 | yes | over a Since |
| agg-until | base | `r <- SUM y; x (B(x,y) UNTIL[0,5] A(x,y))` | 0.60 | 0.60 | 0.33 | - | 0.53 | 0.53 | 0.33 | 23 | 0.89 | yes | over an Until |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | 2.33 | 2.33 | 2.12 | - | 1.26 | 1.26 | 1.11 | 24 | 0.54 | yes | AVG over a future window |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | 1.94 | 1.94 | 1.73 | - | 1.10 | 1.10 | 0.95 | 25 | 0.57 | yes | MIN over a future window |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | 0.78 | 0.78 | 0.57 | - | 0.57 | 0.57 | 0.42 | 23 | 0.73 | yes | an aggregation of an aggregation |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | 0.94 | 0.94 | 0.73 | - | 0.34 | 0.34 | 0.19 | 22 | 0.36 | yes | over a projected window |
| agg-empty | base | `r <- CNT y ONCE[0,5] (A(x,y) AND x < 0)` | 0.26 | 0.26 | 0.05 | - | 0.13 | 0.13 | -0.01 | 22 | 0.52 | yes | over an always empty table: the default value |
| agg-float | base | `r <- SUM z; x (A(x,y) AND z = i2f(y))` | 0.41 | 0.41 | 0.20 | - | 0.40 | 0.40 | 0.25 | 23 | 0.98 | yes | a sum of floats |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | unmonitorable | - | - | - | 0.27 | 0.27 | 0.07 | 22 | - | yes | Trigger |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | unmonitorable | - | - | - | 0.24 | 0.24 | 0.05 | 22 | - | yes | with a negated left operand |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | unmonitorable | - | - | - | 0.24 | 0.24 | 0.08 | 42 | - | yes | over the unbounded past |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | unmonitorable | - | - | - | 0.22 | 0.22 | 0.02 | 23 | - | yes | Release |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | unmonitorable | - | - | - | 0.34 | 0.33 | 0.14 | 22 | - | yes | with a negated left operand |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | unmonitorable | - | - | - | 0.19 | 0.19 | 0.04 | 22 | - | yes | recursion through the past: reachability along A |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | unmonitorable | - | - | - | 0.16 | 0.16 | 0.02 | 22 | - | yes | with a bounded step |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | unmonitorable | - | - | - | 0.33 | 0.33 | 0.18 | 22 | - | yes | through a window |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | unmonitorable | - | - | - | 0.24 | 0.24 | 0.08 | 22 | - | yes | a state kept until B resets it |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | unmonitorable | - | - | - | 2.12 | 2.12 | 2.08 | 34 | - | yes | a binary state; on a short log, its cost grows faster than the log |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | unmonitorable | - | - | - | 0.23 | 0.23 | 0.10 | 22 | - | yes | unguarded past Always |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | unmonitorable | - | - | - | 0.09 | 0.09 | 0.01 | 22 | - | yes | over a wider window |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | unmonitorable | - | - | - | 0.24 | 0.24 | 0.10 | 22 | - | yes | unguarded future Always |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | unmonitorable | - | - | - | 0.29 | 0.29 | 0.14 | 22 | - | yes | an equivalence |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | unmonitorable | - | - | - | 0.15 | 0.15 | -0.01 | 22 | - | yes | the rewriter's freeze into a trigger |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | unmonitorable | - | - | - | 0.20 | 0.20 | 0.04 | 23 | - | yes | and into a release |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 0.29 | 0.29 | 0.25 | - | 0.20 | 0.20 | 0.17 | 25 | 0.71 | yes | unary guard, bounded window of about 2000 A tuples |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | 1.86 | 1.86 | 1.82 | - | 0.16 | 0.16 | 0.12 | 40 | 0.09 | yes | unary guard, unbounded window |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 2.53 | 2.52 | 2.47 | - | 0.19 | 0.19 | 0.15 | 40 | 0.07 | yes | the guard shares the window's second column |
| probe-once-eq | miss | `A(x,y) AND ONCE A(x,y)` | 0.11 | 0.11 | 0.07 | - | 0.13 | 0.13 | 0.10 | 35 | 1.22 | yes | control: the guard binds all of the window's columns |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 2.07 | 2.07 | 2.01 | - | 0.19 | 0.18 | 0.13 | 45 | 0.09 | yes | unary guard, unbounded SINCE |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.25 | 0.25 | 0.21 | - | 0.19 | 0.18 | 0.15 | 26 | 0.73 | yes | unary guard, bounded future window |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | 1.79 | 1.75 | 1.71 | - | 0.18 | 0.18 | 0.14 | 40 | 0.10 | yes | the window bound by LET |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.01 | 23 | - | yes | linear transitive closure, a chain of 100 edges: 100 rounds, 5050 pairs |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.06 | 0.06 | 0.06 | 29 | - | yes | 200 edges |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.30 | 0.30 | 0.29 | 60 | - | yes | 400 edges, 80200 pairs |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.04 | 0.04 | 0.03 | 25 | - | yes | a random graph, 300 edges over 200 nodes |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.23 | 0.23 | 0.23 | 47 | - | yes | the left-recursive mirror, also linear |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.03 | 0.03 | 0.03 | 24 | - | yes | on the random graph |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.02 | 23 | - | yes | the closure by squaring, which the preparation evaluates as the linear closure |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.04 | 0.04 | 0.03 | 24 | - | yes | on the random graph |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.34 | 0.34 | 0.33 | 60 | - | yes | 400 edges |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.01 | 23 | - | yes | both orders swapped |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.96 | 0.95 | 0.84 | 114 | - | yes | a chain of 100 edges beside 100 000 disjoint ones: the linear closure's 100 rounds each scan the large base relation |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | unmonitorable | - | - | - | 1.92 | 1.92 | 1.91 | 300 | - | yes | control: not a composition, stays naive |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | unmonitorable | - | - | - | 1.33 | 1.33 | 1.33 | 231 | - | yes | control: three factors, stays naive |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | - | - | - | 0.31 | 0.30 | 0.30 | 56 | - | yes | a constant query: the whole closure is computed, then filtered |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | - | - | - | 0.04 | 0.04 | 0.03 | 24 | - | yes | on the random graph |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.01 | 0.01 | 0.00 | 21 | - | yes | control: 3 edges per time point, the closure of each time point's own edges |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | unmonitorable | - | - | - | 0.57 | 0.56 | 0.56 | 39 | - | yes | reachability over all edges so far (600 by the end, over 600 nodes), recomputed at every time point |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | unmonitorable | - | - | - | 0.59 | 0.57 | 0.56 | 37 | - | yes | the same by squaring |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | unmonitorable | - | - | - | 0.03 | 0.03 | 0.02 | 23 | - | yes | single-source reachability on a chain of 4000 edges: 4000 rounds, each a one-tuple delta against the edge relation |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | unmonitorable | - | - | - | 0.03 | 0.03 | 0.02 | 23 | - | yes | the mirror: the edge relation is the first operand of the join |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | unmonitorable | - | - | - | 0.18 | 0.18 | 0.17 | 24 | - | yes | single-source reachability over a chain that grows by one edge per time point: the window is joined in every round |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | unmonitorable | - | - | - | 0.16 | 0.16 | 0.15 | 24 | - | yes | the same with the window bound by an outer LET |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | 1.66 | 1.66 | 1.45 | - | 1.02 | 1.01 | 0.86 | 23 | 0.61 | yes | the filter runs on each new A table, not on the window at every time point |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | 1.31 | 1.31 | 1.10 | - | 0.87 | 0.87 | 0.72 | 23 | 0.66 | yes | control: the comparison written inside by hand |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | 0.82 | 0.81 | 0.54 | - | 0.45 | 0.45 | 0.25 | 24 | 0.56 | yes | in a multiway conjunction |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 0.49 | 0.49 | 0.27 | - | 0.27 | 0.26 | 0.12 | 23 | 0.54 | yes | a unary left operand, a constant bound |
| cstr-until20 | base | `(C(x) UNTIL[0,20] A(x,y)) AND y < x` | 0.37 | 0.37 | 0.14 | - | 0.23 | 0.23 | 0.09 | 23 | 0.63 | yes | the future: filtered before it enters the Until's tables |
| cstr-burst-u5 | burst | `(A(x,y) UNTIL[0,5] B(x,y)) AND x < y` | 0.49 | 0.49 | 0.22 | - | 0.37 | 0.37 | 0.18 | 25 | 0.76 | yes | Until over many time points per timestamp |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 0.46 | 0.46 | 0.25 | - | 0.18 | 0.17 | 0.02 | 22 | 0.39 | yes | the constant instantiates A: the window holds only A(5,y) |
| ceq-once50-in | base | `ONCE[0,50] (A(x,y) AND x = 5)` | 0.28 | 0.28 | 0.08 | - | 0.17 | 0.17 | 0.02 | 22 | 0.59 | yes | control: the equality written inside by hand |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 0.23 | 0.23 | 0.07 | - | 0.11 | 0.11 | 0.03 | 21 | 0.50 | yes | two equalities instantiate one predicate |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 0.46 | 0.46 | 0.24 | - | 0.16 | 0.16 | 0.02 | 22 | 0.36 | yes | into the right operand of a Since |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 0.35 | 0.35 | 0.14 | - | 0.14 | 0.14 | -0.02 | 22 | 0.39 | yes | the future: instantiated before it enters the window |
| ceq-join | base | `A(x,y) AND B(y,z) AND x = 5` | 0.36 | 0.36 | 0.09 | - | 0.19 | 0.19 | -0.01 | 22 | 0.53 | yes | in a multiway conjunction, into the predicate binding x |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 0.48 | 0.48 | 0.27 | - | 0.17 | 0.17 | 0.02 | 22 | 0.36 | yes | an equality of two variables filters like x < y |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.86 | 1.85 | 1.84 | - | 0.10 | 0.10 | 0.08 | 31 | 0.05 | yes | the window itself: 10 of its 10000 tuples change per time point, 2 events probe it |
| state-flat-f | fast | `(ONCE[0,4] A(x,y)) AND B(y,z)` | 0.36 | 0.36 | 0.21 | - | 0.44 | 0.44 | 0.33 | 26 | 1.25 | yes | a fifth of 1500 tuples changes, 300 events probe |
| state-flat-m | mid | `(ONCE[0,39] A(x,y)) AND B(y,z)` | 0.79 | 0.78 | 0.73 | - | 0.40 | 0.40 | 0.36 | 29 | 0.51 | yes | in between: 100 of 4000 tuples change, 5 events probe |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 3.39 | 3.39 | 3.38 | - | 0.13 | 0.13 | 0.11 | 33 | 0.04 | yes | a LET whose two uses probe different columns |
| state-fraud-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.44 | 0.44 | 0.29 | - | 0.49 | 0.49 | 0.38 | 27 | 1.12 | yes | the same, changing fast |
| state-fraud-m | mid | `LET r(x,y) = ONCE[0,39] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 1.15 | 1.15 | 1.10 | - | 0.50 | 0.50 | 0.46 | 29 | 0.44 | yes | the same, in between |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | 1.93 | 1.93 | 1.92 | - | 0.12 | 0.12 | 0.11 | 36 | 0.06 | yes | a future window |
| state-since | slow | `((NOT C(x)) SINCE[0,1000] A(x,y)) AND B(y,z)` | 2.01 | 2.01 | 2.00 | - | 0.13 | 0.13 | 0.11 | 33 | 0.06 | yes | a window with removals by the left operand |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | 1.97 | 1.96 | 1.95 | - | 0.10 | 0.10 | 0.08 | 31 | 0.05 | yes | a union of the window with a few events |
| state-or-f | fast | `((ONCE[0,4] A(x,y)) OR A(y,x)) AND B(y,z)` | 0.44 | 0.44 | 0.29 | - | 0.54 | 0.54 | 0.43 | 27 | 1.22 | yes | the same, changing fast |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.87 | 1.85 | 1.84 | - | 0.09 | 0.09 | 0.07 | 32 | 0.05 | yes | the window of the previous time point |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 2.15 | 2.15 | 2.14 | - | 0.10 | 0.10 | 0.08 | 32 | 0.05 | yes | a comparison between the LET and the join |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | 2.05 | 2.04 | 2.02 | - | 0.09 | 0.09 | 0.07 | 31 | 0.04 | yes | a LET that permutes the window's columns |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 0.50 | 0.46 | 0.45 | - | 0.16 | 0.16 | 0.14 | 31 | 0.31 | yes | a use that permutes the LET's parameters: the bound variable is the first column |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 0.35 | 0.35 | 0.20 | - | 0.60 | 0.59 | 0.49 | 28 | 1.71 | yes | the same, changing fast |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | 0.71 | 0.71 | 0.70 | - | 0.18 | 0.18 | 0.16 | 30 | 0.25 | yes | uses in both orders |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.43 | 2.42 | 2.41 | - | 0.11 | 0.11 | 0.09 | 31 | 0.04 | yes | an anti-join that removes few tuples, in the LET's body |
| state-neg-f | fast | `LET r(x,y) = (ONCE[0,4] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 0.42 | 0.42 | 0.25 | - | 0.49 | 0.49 | 0.36 | 27 | 1.17 | yes | the same, changing fast |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 3.33 | 3.29 | 3.28 | - | 0.12 | 0.12 | 0.10 | 31 | 0.03 | yes | an anti-join with a small window |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | 2.60 | 2.59 | 2.57 | - | 0.10 | 0.10 | 0.08 | 32 | 0.04 | yes | the anti-join in the same conjunction as the join |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | 3.13 | 3.12 | 3.11 | - | 0.75 | 0.75 | 0.73 | 39 | 0.24 | yes | nested joins: two large windows in the LET's body |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | 0.91 | 0.91 | 0.90 | - | 0.93 | 0.93 | 0.91 | 28 | 1.01 | yes | two large windows joined: both sides are the result's size |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | 0.61 | 0.61 | 0.51 | - | 0.78 | 0.78 | 0.71 | 28 | 1.27 | yes | the same, changing fast |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 2.81 | 2.77 | 2.75 | - | 0.24 | 0.24 | 0.23 | 35 | 0.09 | yes | two large windows and a few events |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | 0.34 | 0.33 | 0.32 | - | 0.59 | 0.59 | 0.58 | 33 | 1.75 | yes | a triangle over windows: the closing step probes two of them |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | unmonitorable | - | - | - | 0.09 | 0.09 | 0.07 | 31 | - | yes | a state kept by a recursive definition |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | unmonitorable | - | - | - | 0.28 | 0.28 | 0.24 | 51 | - | yes | the same with 100 insertions per time point |
| state-alt | alt | `(ONCE[0,49] A(x,y)) AND B(y,z)` | 1.69 | 1.69 | 1.59 | - | 1.04 | 1.04 | 0.97 | 38 | 0.62 | yes | 400 tuples enter at every second time point, none at the others |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.44 | 0.44 | 0.36 | - | 0.57 | 0.57 | 0.50 | 38 | 1.30 | yes | the same with two uses and no event that probes them: an index is a pure loss |
| state-jitter | jitter | `LET r(x,y) = ONCE[0,33] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.84 | 0.84 | 0.79 | - | 0.45 | 0.44 | 0.39 | 24 | 0.53 | yes | the change varies around the rate at which an index pays |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | 3.39 | 3.37 | 3.05 | - | 0.99 | 0.98 | 0.76 | 116 | 0.29 | yes | 300 tuples per time point that are nearly all in the window already |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | 1.65 | 1.63 | 1.29 | - | 0.86 | 0.85 | 0.63 | 122 | 0.52 | yes | the same, selected by an event |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 0.48 | 0.48 | 0.47 | - | 0.19 | 0.19 | 0.18 | 32 | 0.40 | yes | the first column of a window: 10 of 3000 tuples change |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 0.47 | 0.47 | 0.46 | - | 0.18 | 0.18 | 0.16 | 32 | 0.38 | yes | the same, negated |
| state-notex-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 0.38 | 0.37 | 0.22 | - | 0.69 | 0.69 | 0.58 | 27 | 1.80 | yes | the same, changing fast |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 0.53 | 0.53 | 0.52 | - | 0.18 | 0.18 | 0.16 | 33 | 0.34 | yes | the first column of the tuples that satisfy a comparison: a derived table of a derived table |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 1.18 | 1.18 | 1.17 | - | 0.15 | 0.15 | 0.13 | 31 | 0.13 | yes | an assignment between the LET and the join |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.17 | 0.17 | 0.15 | 39 | - | yes | the union of two large windows, which the joins only look into |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.18 | 0.18 | 0.16 | 38 | - | yes | the same for the anti-join of two large windows |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | 2.58 | 2.58 | 2.57 | - | 0.19 | 0.19 | 0.17 | 32 | 0.07 | yes | nested LETs with unions of large selections |
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | 0.93 | 0.93 | 0.92 | - | 3.25 | 3.24 | 3.23 | 34 | 3.49 | yes | the union of two windows that an aggregation reads as a whole and a join looks into |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | 1.29 | 1.27 | 1.26 | - | 0.15 | 0.15 | 0.13 | 39 | 0.12 | yes | derived tables and no event that probes them |
