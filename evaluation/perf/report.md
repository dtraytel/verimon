# Performance suite: verimon/old vs verimon vs verimon/main

399 formulas, 38 families; one interleaved run of 3 repetitions (best of), and 15 further repetitions of 20 formulas, timeout 5 s per run, one worker. The versions `verimon/prev` and `verimon/ix` ran interleaved with `verimon` in a second run; their comparisons are the last two parts.

## Floors and net times

A formula's floor is the CPU time of a formula that reads the same log and the events of the same predicates and outputs nothing; net = CPU time - floor is what its operators cost (net times below 0.05 s are mostly noise).

| floor | formula | verimon/old CPU s | verimon CPU s | verimon/main CPU s | formulas |
|---|---|---|---|---|---|
| floor~altidle~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.080 | 0.071 | 0.073 | 1 |
| floor~altidle~none | `FALSE` | 0.030 | 0.023 | 0.023 | 0 |
| floor~alt~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.089 | 0.080 | 0.082 | 1 |
| floor~alt~none | `FALSE` | 0.035 | 0.026 | 0.027 | 0 |
| floor~base~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.231 | 0.174 | 0.177 | 60 |
| floor~base~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.314 | 0.260 | 0.267 | 79 |
| floor~base~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.332 | 0.278 | 0.281 | 35 |
| floor~base~A+B+C+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.361 | 0.310 | 0.314 | 1 |
| floor~base~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.341 | 0.290 | 0.296 | 6 |
| floor~base~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.220 | 0.170 | 0.183 | 26 |
| floor~base~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.257 | 0.203 | 0.206 | 3 |
| floor~base~B | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.232 | 0.179 | 0.181 | 1 |
| floor~base~B+C | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.249 | 0.193 | 0.197 | 10 |
| floor~base~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.157 | 0.105 | 0.104 | 12 |
| floor~base~D | `(EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.171 | 0.120 | 0.121 | 10 |
| floor~base~none | `FALSE` | 0.140 | 0.092 | 0.092 | 0 |
| floor~burst~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.316 | 0.258 | 0.260 | 11 |
| floor~burst~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.338 | 0.284 | 0.282 | 2 |
| floor~burst~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.251 | 0.197 | 0.196 | 1 |
| floor~burst~none | `FALSE` | 0.148 | 0.096 | 0.096 | 0 |
| floor~chain100~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 5 |
| floor~chain100~none | `FALSE` | 0.003 | 0.006 | 0.006 | 0 |
| floor~chain200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 1 |
| floor~chain200~none | `FALSE` | 0.004 | 0.005 | 0.005 | 0 |
| floor~chain4000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.009 | 0.011 | 0.011 | 2 |
| floor~chain4000~none | `FALSE` | 0.005 | 0.007 | 0.006 | 0 |
| floor~chain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 4 |
| floor~chain400~none | `FALSE` | 0.003 | 0.006 | 0.006 | 0 |
| floor~dom1000~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.229 | 0.174 | 0.176 | 1 |
| floor~dom1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.304 | 0.243 | 0.252 | 3 |
| floor~dom1000~none | `FALSE` | 0.136 | 0.087 | 0.088 | 0 |
| floor~dom50~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.222 | 0.170 | 0.172 | 3 |
| floor~dom50~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.288 | 0.237 | 0.246 | 5 |
| floor~dom50~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.154 | 0.101 | 0.102 | 1 |
| floor~dom50~none | `FALSE` | 0.125 | 0.079 | 0.080 | 0 |
| floor~fast~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.116 | 0.095 | 0.097 | 1 |
| floor~fast~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.172 | 0.146 | 0.154 | 5 |
| floor~fast~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.172 | 0.153 | 0.156 | 1 |
| floor~fast~none | `FALSE` | 0.063 | 0.043 | 0.043 | 0 |
| floor~gchain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 2 |
| floor~gchain400~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~grow~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.005 | 0.007 | 0.007 | 3 |
| floor~grow~none | `FALSE` | 0.004 | 0.006 | 0.006 | 0 |
| floor~iso100k~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.125 | 0.111 | 0.114 | 1 |
| floor~iso100k~none | `FALSE` | 0.029 | 0.022 | 0.022 | 0 |
| floor~jitter~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.068 | 0.059 | 0.060 | 1 |
| floor~jitter~none | `FALSE` | 0.031 | 0.024 | 0.024 | 0 |
| floor~long~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.280 | 0.216 | 0.215 | 3 |
| floor~long~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.368 | 0.315 | 0.308 | 6 |
| floor~long~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.312 | 0.250 | 0.242 | 1 |
| floor~long~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.231 | 0.160 | 0.161 | 2 |
| floor~long~none | `FALSE` | 0.190 | 0.124 | 0.125 | 0 |
| floor~mid~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.046 | 0.041 | 0.041 | 2 |
| floor~mid~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.048 | 0.043 | 0.044 | 1 |
| floor~mid~none | `FALSE` | 0.021 | 0.018 | 0.017 | 0 |
| floor~miss~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.040 | 0.034 | 0.035 | 1 |
| floor~miss~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.057 | 0.051 | 0.051 | 1 |
| floor~miss~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.061 | 0.053 | 0.054 | 1 |
| floor~miss~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.047 | 0.040 | 0.041 | 4 |
| floor~miss~none | `FALSE` | 0.024 | 0.019 | 0.019 | 0 |
| floor~rand200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 4 |
| floor~rand200~none | `FALSE` | 0.003 | 0.005 | 0.006 | 0 |
| floor~rate10~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.067 | 0.056 | 0.056 | 1 |
| floor~rate10~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.090 | 0.079 | 0.081 | 2 |
| floor~rate10~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.098 | 0.087 | 0.085 | 1 |
| floor~rate10~none | `FALSE` | 0.045 | 0.033 | 0.033 | 0 |
| floor~rate20~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.155 | 0.129 | 0.130 | 4 |
| floor~rate20~none | `FALSE` | 0.073 | 0.049 | 0.049 | 0 |
| floor~rate80~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.454 | 0.350 | 0.357 | 1 |
| floor~rate80~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.637 | 0.525 | 0.530 | 2 |
| floor~rate80~none | `FALSE` | 0.271 | 0.173 | 0.174 | 0 |
| floor~satur~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.292 | 0.255 | 0.260 | 1 |
| floor~satur~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.288 | 0.252 | 0.261 | 1 |
| floor~satur~none | `FALSE` | 0.100 | 0.066 | 0.066 | 0 |
| floor~skew2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.026 | 0.027 | 0.027 | 1 |
| floor~skew2000~none | `FALSE` | 0.012 | 0.011 | 0.011 | 0 |
| floor~slow~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.015 | 0.016 | 0.015 | 1 |
| floor~slow~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.017 | 0.018 | 0.016 | 19 |
| floor~slow~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.018 | 0.018 | 0.018 | 6 |
| floor~slow~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.018 | 0.019 | 0.018 | 1 |
| floor~slow~none | `FALSE` | 0.009 | 0.010 | 0.009 | 0 |
| floor~tp1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.054 | 0.045 | 0.049 | 1 |
| floor~tp1000~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.060 | 0.054 | 0.054 | 1 |
| floor~tp1000~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.047 | 0.039 | 0.040 | 2 |
| floor~tp1000~none | `FALSE` | 0.025 | 0.019 | 0.019 | 0 |
| floor~tp250~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.019 | 0.019 | 0.019 | 2 |
| floor~tp250~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.015 | 0.015 | 0.015 | 4 |
| floor~tp250~none | `FALSE` | 0.010 | 0.010 | 0.010 | 0 |
| floor~tp500~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.032 | 0.030 | 0.030 | 1 |
| floor~tp500~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.033 | 0.032 | 0.032 | 3 |
| floor~tp500~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.025 | 0.024 | 0.023 | 18 |
| floor~tp500~none | `FALSE` | 0.017 | 0.015 | 0.015 | 0 |
| floor~uni2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.027 | 0.028 | 0.028 | 2 |
| floor~uni2000~none | `FALSE` | 0.013 | 0.012 | 0.011 | 0 |

verimon/old: the floor is a median 48% of a formula's CPU time; more than half on 179 of 369 formulas, more than 80% on 67; the net time is at least 0.05 s on 307.

verimon: the floor is a median 46% of a formula's CPU time; more than half on 189 of 399 formulas, more than 80% on 65; the net time is at least 0.05 s on 318.

verimon/main: the floor is a median 47% of a formula's CPU time; more than half on 189 of 398 formulas, more than 80% on 69; the net time is at least 0.05 s on 311.

verimon/verimon/old: geometric mean of the net CPU times 0.68 over the 297 formulas with a net time of at least 0.05 s for both (median 0.97); of the floors, 0.91.

verimon/main/verimon/old: geometric mean of the net CPU times 0.87 over the 294 formulas with a net time of at least 0.05 s for both (median 0.99); of the floors, 0.91.

## verimon against verimon/old

| | verimon/old | verimon |
|---|---|---|
| ok | 369 | 399 |
| timeout | 6 | 0 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 369 formulas both finish: geometric mean of verimon/verimon/old = **0.68**, median 0.87, 359 where verimon is faster, 141 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/old = **0.68**, median 0.87.
Peak RSS: geometric mean of verimon/verimon/old = **1.44**, median 1.60, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.84 | 0.74 | 0.89 | 0.84 | 1.67 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.87 | 0.84 | 0.92 | 0.87 | 1.65 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.44 | 0.10 | 0.91 | 0.44 | 1.17 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.85 | 0.81 | 0.87 | 0.85 | 1.68 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.80 | 0.77 | 0.86 | 0.80 | 1.63 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.85 | 0.82 | 0.88 | 0.85 | 1.66 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.81 | 0.68 | 0.88 | 0.81 | 1.65 | 0 | 0 | 0 |
| once | 16 | 16 | 0.91 | 0.71 | 0.99 | 0.91 | 1.42 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.88 | 0.86 | 0.91 | 0.88 | 1.61 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.97 | 0.96 | 0.99 | 0.97 | 1.60 | 0 | 0 | 0 |
| since | 13 | 13 | 0.93 | 0.86 | 0.99 | 0.93 | 1.48 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.93 | 0.76 | 1.02 | 0.93 | 1.47 | 0 | 0 | 0 |
| until | 6 | 6 | 0.91 | 0.88 | 0.97 | 0.91 | 1.54 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.92 | 0.84 | 0.99 | 0.92 | 1.43 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.87 | 0.42 | 1.00 | 0.87 | 1.58 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.84 | 0.77 | 0.88 | 0.84 | 1.67 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.88 | 0.70 | 0.97 | 0.88 | 1.55 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.92 | 0.89 | 0.94 | 0.91 | 1.64 | 0 | 0 | 0 |
| let | 4 | 4 | 0.88 | 0.85 | 0.90 | 0.88 | 1.65 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.83 | 0.76 | 0.91 | 0.83 | 1.61 | 0 | 0 | 0 |
| long | 12 | 12 | 0.92 | 0.75 | 0.99 | 0.91 | 1.44 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.91 | 0.83 | 0.99 | 0.91 | 1.54 | 0 | 0 | 0 |
| match | 11 | 11 | 0.84 | 0.69 | 0.91 | 0.84 | 1.61 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.87 | 0.85 | 0.90 | 0.87 | 1.50 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.11 | 0.08 | 0.20 | 0.11 | 1.34 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.92 | 0.45 | 1.03 | 0.92 | 1.55 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.77 | 0.57 | 0.92 | 0.77 | 1.15 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.19 | 0.07 | 0.75 | 0.19 | 0.28 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.89 | 0.85 | 0.95 | 0.89 | 1.22 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.85 | 0.80 | 0.90 | 0.85 | 1.64 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.82 | 0.77 | 0.87 | 0.82 | 1.62 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.90 | 0.78 | 0.96 | 0.90 | 1.61 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.83 | 0.66 | 0.90 | 0.82 | 1.58 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.94 | 0.87 | 1.01 | 0.94 | 1.31 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.65 | 0.42 | 0.91 | 0.65 | 1.44 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.32 | 0.12 | 0.77 | 0.32 | 1.48 | 0 | 0 | 0 |
| state | 42 | 41 | 0.20 | 0.03 | 1.06 | 0.20 | 1.36 | 1 | 0 | 0 |

### Where verimon is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.47 | 0.49 | 1.06 |
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | 3.35 | 3.51 | 1.05 |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 1.03 |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.04 | 0.04 | 1.02 |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.76 | 1.79 | 1.02 |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.03 | 0.03 | 1.02 |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.21 | 0.21 | 1.01 |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.06 | 0.06 | 1.00 |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | 1.41 | 1.41 | 1.00 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 1.00 |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 0.81 | 0.81 | 1.00 |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.99 |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 0.06 | 0.06 | 0.99 |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.91 | 0.91 | 0.99 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.64 | 1.63 | 0.99 |

### Where verimon is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.73 | 0.09 | 0.03 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 2.91 | 0.11 | 0.04 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.72 | 0.11 | 0.04 |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | 3.62 | 0.17 | 0.05 |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 3.28 | 0.16 | 0.05 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.97 | 0.10 | 0.05 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.12 | 0.16 | 0.05 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.05 | 0.16 | 0.05 |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | 2.80 | 0.16 | 0.06 |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 3.50 | 0.21 | 0.06 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.28 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.42 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.60 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.91 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.98 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.29 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.55 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.08 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.35 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.27 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.34 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.02 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 2.38 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.64 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.34 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.65 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.67 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.20 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.19 s |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.14 s |

## verimon/main against verimon/old

| | verimon/old | verimon/main |
|---|---|---|
| ok | 369 | 398 |
| timeout | 6 | 1 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 369 formulas both finish: geometric mean of verimon/main/verimon/old = **0.83**, median 0.90, 328 where verimon/main is faster, 178 within 10%, 0 where verimon/main is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/main/verimon/old = **0.83**, median 0.90.
Peak RSS: geometric mean of verimon/main/verimon/old = **1.40**, median 1.53, 0 formulas where verimon/main needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/main/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon/main timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.84 | 0.73 | 0.88 | 0.84 | 1.58 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.88 | 0.85 | 0.90 | 0.88 | 1.56 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.98 | 0.85 | 1.11 | 0.98 | 1.40 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.85 | 0.82 | 0.88 | 0.85 | 1.59 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.82 | 0.78 | 0.88 | 0.82 | 1.55 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.84 | 0.81 | 0.87 | 0.84 | 1.58 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.80 | 0.68 | 0.87 | 0.80 | 1.57 | 0 | 0 | 0 |
| once | 16 | 16 | 0.92 | 0.71 | 1.01 | 0.92 | 1.38 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.89 | 0.87 | 0.91 | 0.89 | 1.55 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.96 | 0.94 | 0.98 | 0.96 | 1.52 | 0 | 0 | 0 |
| since | 13 | 13 | 0.92 | 0.87 | 0.97 | 0.92 | 1.41 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.93 | 0.77 | 1.03 | 0.93 | 1.42 | 0 | 0 | 0 |
| until | 6 | 6 | 0.91 | 0.88 | 0.98 | 0.91 | 1.47 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.93 | 0.84 | 1.05 | 0.93 | 1.36 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.98 | 0.92 | 1.03 | 0.98 | 1.51 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.85 | 0.78 | 0.89 | 0.85 | 1.59 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.89 | 0.70 | 0.96 | 0.89 | 1.49 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.95 | 0.90 | 0.98 | 0.95 | 1.57 | 0 | 0 | 0 |
| let | 4 | 4 | 0.87 | 0.84 | 0.91 | 0.87 | 1.59 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.82 | 0.76 | 0.92 | 0.82 | 1.54 | 0 | 0 | 0 |
| long | 12 | 12 | 0.90 | 0.75 | 0.98 | 0.90 | 1.39 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.91 | 0.83 | 0.97 | 0.90 | 1.49 | 0 | 0 | 0 |
| match | 11 | 11 | 0.84 | 0.69 | 0.89 | 0.84 | 1.54 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.89 | 0.87 | 0.91 | 0.89 | 1.46 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.12 | 0.09 | 0.20 | 0.12 | 1.29 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.95 | 0.43 | 1.05 | 0.95 | 1.49 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.76 | 0.56 | 0.89 | 0.76 | 1.10 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.19 | 0.07 | 0.75 | 0.19 | 0.27 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.90 | 0.84 | 0.98 | 0.90 | 1.22 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.85 | 0.81 | 0.89 | 0.85 | 1.57 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.83 | 0.78 | 0.86 | 0.83 | 1.55 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.91 | 0.77 | 0.98 | 0.91 | 1.56 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.82 | 0.64 | 0.93 | 0.82 | 1.52 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.98 | 0.96 | 1.02 | 0.98 | 1.28 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.67 | 0.44 | 0.96 | 0.67 | 1.38 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.32 | 0.12 | 0.76 | 0.32 | 1.43 | 0 | 0 | 0 |
| state | 42 | 41 | 1.01 | 0.94 | 1.15 | 1.01 | 1.40 | 1 | 1 | 0 |

### Where verimon/main is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon/main s | ratio |
|---|---|---|---|---|---|
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 2.02 | 2.32 | 1.15 |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.76 | 3.12 | 1.13 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.12 | 3.49 | 1.12 |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 2.02 | 2.25 | 1.11 |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.56 | 0.62 | 1.11 |
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | 3.35 | 3.72 | 1.11 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.05 | 3.36 | 1.10 |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | 1.53 | 1.65 | 1.08 |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | 2.80 | 3.00 | 1.07 |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 1.12 | 1.18 | 1.06 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.58 | 1.67 | 1.05 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.72 | 2.86 | 1.05 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.97 | 2.06 | 1.05 |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.04 | 0.04 | 1.05 |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.76 | 1.81 | 1.03 |

### Where verimon/main is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon/main s | ratio |
|---|---|---|---|---|---|
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 3.00 | 0.21 | 0.07 |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.38 | 0.38 | 0.09 |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.27 | 0.39 | 0.09 |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 2.44 | 0.23 | 0.10 |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 2.41 | 0.25 | 0.10 |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.69 | 0.20 | 0.12 |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.45 | 0.20 | 0.14 |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 1.69 | 0.32 | 0.19 |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.25 | 0.46 | 0.20 |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 2.20 | 0.46 | 0.21 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon/main |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.27 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.42 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.61 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.92 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.98 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.29 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.55 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.08 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.37 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.29 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.36 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.06 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 2.53 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.73 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.36 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.66 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.67 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.28 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.26 s |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | timeout |

## All formulas

Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.

| name | log | formula | verimon/old s | verimon/old CPU s | verimon/old net s | verimon/old MB | verimon s | verimon CPU s | verimon net s | verimon MB | verimon/main s | verimon/main CPU s | verimon/main net s | verimon/main MB | ratio | agree | why |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| join-both | base | `A(x,y) AND B(x,y)` | 0.29 | 0.29 | -0.02 | 13 | 0.26 | 0.26 | -0.00 | 22 | 0.24 | 0.24 | -0.02 | 21 | 0.88 | yes | equi-join on both columns: a set intersection |
| join-one | base | `A(x,y) AND B(y,z)` | 0.39 | 0.39 | 0.08 | 13 | 0.34 | 0.34 | 0.08 | 22 | 0.34 | 0.34 | 0.07 | 21 | 0.86 | yes | one shared column, the common case |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.36 | 0.36 | 0.05 | 13 | 0.32 | 0.32 | 0.06 | 22 | 0.31 | 0.31 | 0.04 | 21 | 0.89 | yes | both columns shared, permuted: the index must reorder |
| join-first | base | `A(x,y) AND B(z,x)` | 0.42 | 0.42 | 0.11 | 13 | 0.36 | 0.36 | 0.10 | 22 | 0.37 | 0.37 | 0.10 | 21 | 0.86 | yes | shared column in different positions |
| join-chain3 | base | `A(x,y) AND B(y,z) AND C(z)` | 0.40 | 0.40 | 0.07 | 13 | 0.30 | 0.30 | 0.03 | 22 | 0.35 | 0.35 | 0.07 | 21 | 0.76 | yes | a chain closed by a unary filter |
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | 0.42 | 0.42 | 0.11 | 13 | 0.37 | 0.37 | 0.11 | 22 | 0.36 | 0.36 | 0.10 | 21 | 0.89 | yes | four-way chain: the multi-way join |
| join-ternary | base | `A(x,y) AND D(y,z,w)` | 0.28 | 0.28 | 0.02 | 13 | 0.23 | 0.23 | 0.02 | 22 | 0.23 | 0.23 | 0.02 | 21 | 0.81 | yes | binary with ternary |
| join-self3 | base | `D(x,y,z) AND D(z,y,x)` | 0.19 | 0.19 | 0.01 | 13 | 0.14 | 0.14 | 0.02 | 21 | 0.14 | 0.14 | 0.01 | 20 | 0.74 | yes | ternary self-join, all columns permuted |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.33 | 0.33 | 0.00 | 13 | 0.29 | 0.29 | 0.01 | 22 | 0.28 | 0.28 | 0.00 | 21 | 0.86 | yes | intersection with unary filters on both columns |
| join-rate10 | rate10 | `A(x,y) AND B(y,z)` | 0.10 | 0.10 | 0.01 | 13 | 0.09 | 0.09 | 0.01 | 21 | 0.09 | 0.09 | 0.01 | 20 | 0.92 | yes | 10 events per predicate per time point |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 0.39 | 0.39 | 0.08 | 13 | 0.33 | 0.33 | 0.07 | 22 | 0.34 | 0.34 | 0.07 | 21 | 0.85 | yes | 40 (the base log) |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 0.81 | 0.81 | 0.17 | 14 | 0.71 | 0.71 | 0.18 | 22 | 0.72 | 0.72 | 0.19 | 21 | 0.87 | yes | 80: result size grows with the square of the rate |
| join-dom50 | dom50 | `A(x,y) AND B(y,z)` | 0.42 | 0.42 | 0.13 | 13 | 0.36 | 0.36 | 0.13 | 22 | 0.37 | 0.37 | 0.13 | 21 | 0.86 | yes | small domain: many matches per key |
| join-dom1000 | dom1000 | `A(x,y) AND B(y,z)` | 0.37 | 0.37 | 0.07 | 13 | 0.31 | 0.31 | 0.07 | 22 | 0.32 | 0.32 | 0.07 | 21 | 0.84 | yes | large domain: few matches, more distinct keys |
| tri-base | base | `A(x,y) AND B(y,z) AND A(z,x)` | 0.43 | 0.43 | 0.12 | 13 | 0.38 | 0.38 | 0.12 | 22 | 0.37 | 0.37 | 0.10 | 21 | 0.89 | yes | a triangle over 40 tuples per operand: almost no result |
| tri-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,x)` | 0.45 | 0.45 | 0.16 | 13 | 0.41 | 0.41 | 0.17 | 22 | 0.40 | 0.40 | 0.16 | 21 | 0.91 | yes | a small domain: more partial results |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 0.20 | 0.20 | 0.17 | 25 | 0.15 | 0.14 | 0.12 | 27 | 0.20 | 0.20 | 0.18 | 34 | 0.73 | yes | uniform: the pairwise join has five times the tuples of an operand |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 1.12 | 1.12 | 1.09 | 57 | 0.26 | 0.26 | 0.24 | 29 | 1.18 | 1.18 | 1.15 | 54 | 0.24 | yes | skewed: a few nodes with most of the edges make the pairwise join large |
| cyc4-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,x)` | 0.53 | 0.53 | 0.24 | 13 | 0.48 | 0.48 | 0.24 | 22 | 0.48 | 0.48 | 0.23 | 21 | 0.90 | yes | a cycle of four over small tables |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | 1.05 | 1.03 | 1.00 | 45 | 0.55 | 0.55 | 0.52 | 32 | 1.08 | 1.08 | 1.05 | 58 | 0.52 | yes | a cycle of four: two joins grow before the last operand closes it |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.56 | 0.56 | 0.50 | 15 | 0.06 | 0.06 | 0.00 | 21 | 0.62 | 0.62 | 0.57 | 22 | 0.10 | yes | the first two operands share no column: a cross product in the order of the formula |
| order-window | tp250 | `(ONCE[0,20] A(x,y)) AND (ONCE[0,20] B(y,z)) AND C(x)` | 0.51 | 0.51 | 0.49 | 17 | 0.11 | 0.11 | 0.09 | 24 | 0.52 | 0.52 | 0.50 | 25 | 0.21 | yes | two windows are joined before the small table that restricts them |
| andnot-both | base | `A(x,y) AND NOT B(x,y)` | 0.36 | 0.36 | 0.05 | 13 | 0.31 | 0.30 | 0.04 | 22 | 0.31 | 0.31 | 0.05 | 21 | 0.85 | yes | difference on both columns |
| andnot-one | base | `A(x,y) AND NOT C(x)` | 0.29 | 0.29 | 0.07 | 13 | 0.24 | 0.24 | 0.07 | 22 | 0.24 | 0.24 | 0.06 | 20 | 0.82 | yes | anti-join on one column |
| andnot-swap | base | `A(x,y) AND NOT B(y,x)` | 0.40 | 0.40 | 0.08 | 13 | 0.35 | 0.35 | 0.09 | 22 | 0.34 | 0.34 | 0.08 | 21 | 0.87 | yes | permuted |
| andnot-exists | base | `A(x,y) AND NOT (EXISTS z. B(x,z))` | 0.44 | 0.44 | 0.12 | 13 | 0.37 | 0.37 | 0.11 | 22 | 0.38 | 0.38 | 0.11 | 21 | 0.85 | yes | projection, then anti-join |
| andnot-wide | base | `D(x,y,z) AND NOT A(x,y)` | 0.27 | 0.26 | 0.01 | 13 | 0.22 | 0.22 | 0.01 | 22 | 0.22 | 0.22 | 0.01 | 20 | 0.81 | yes | ternary minus binary |
| andnot-chain | base | `A(x,y) AND B(y,z) AND NOT A(z,x)` | 0.43 | 0.43 | 0.11 | 13 | 0.37 | 0.37 | 0.11 | 22 | 0.38 | 0.38 | 0.11 | 21 | 0.87 | yes | anti-join after a join |
| andnot-dom50 | dom50 | `A(x,y) AND NOT B(x,y)` | 0.35 | 0.35 | 0.06 | 13 | 0.30 | 0.30 | 0.06 | 22 | 0.30 | 0.30 | 0.05 | 21 | 0.86 | yes | small domain: most tuples are removed |
| andnot-dom1000 | dom1000 | `A(x,y) AND NOT B(x,y)` | 0.35 | 0.35 | 0.04 | 13 | 0.30 | 0.29 | 0.05 | 22 | 0.29 | 0.29 | 0.04 | 21 | 0.85 | yes | large domain: almost nothing is removed |
| rel-lt | base | `A(x,y) AND x < y` | 0.25 | 0.25 | 0.02 | 13 | 0.20 | 0.20 | 0.02 | 21 | 0.20 | 0.20 | 0.03 | 20 | 0.78 | yes | a filter that keeps half |
| rel-eq | base | `A(x,y) AND x = y` | 0.22 | 0.22 | -0.01 | 13 | 0.17 | 0.17 | -0.00 | 21 | 0.18 | 0.17 | -0.00 | 20 | 0.77 | yes | a filter that keeps almost nothing |
| rel-const | base | `A(x,y) AND x < 20` | 0.23 | 0.23 | -0.00 | 13 | 0.17 | 0.17 | 0.00 | 21 | 0.18 | 0.18 | 0.00 | 20 | 0.77 | yes | constant bound |
| rel-notlt | base | `A(x,y) AND NOT x < y` | 0.26 | 0.26 | 0.03 | 13 | 0.20 | 0.20 | 0.03 | 21 | 0.21 | 0.21 | 0.03 | 20 | 0.78 | yes | negated constraint |
| rel-assign | base | `A(x,y) AND z = x + y` | 0.31 | 0.31 | 0.08 | 13 | 0.25 | 0.25 | 0.07 | 21 | 0.25 | 0.25 | 0.08 | 20 | 0.81 | yes | an assignment adds a column |
| rel-assign2 | base | `A(x,y) AND B(y,z) AND w = x + z` | 0.39 | 0.39 | 0.08 | 13 | 0.34 | 0.34 | 0.08 | 22 | 0.35 | 0.35 | 0.08 | 21 | 0.86 | yes | assignment after a join |
| rel-joinlt | base | `A(x,y) AND B(y,z) AND x < z` | 0.37 | 0.37 | 0.06 | 13 | 0.32 | 0.32 | 0.06 | 22 | 0.32 | 0.32 | 0.06 | 21 | 0.86 | yes | constraint across a join |
| rel-two | base | `A(x,y) AND x < y AND y < 100` | 0.25 | 0.25 | 0.02 | 13 | 0.20 | 0.19 | 0.02 | 21 | 0.20 | 0.20 | 0.02 | 20 | 0.78 | yes | two constraints |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.39 | 0.39 | 0.08 | 13 | 0.34 | 0.34 | 0.08 | 22 | 0.34 | 0.34 | 0.07 | 21 | 0.87 | yes | union |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.38 | 0.37 | 0.06 | 13 | 0.32 | 0.32 | 0.06 | 22 | 0.33 | 0.33 | 0.06 | 21 | 0.86 | yes | union of filtered operands |
| exists-one | base | `EXISTS y. A(x,y)` | 0.32 | 0.32 | 0.09 | 13 | 0.26 | 0.26 | 0.08 | 21 | 0.26 | 0.26 | 0.08 | 20 | 0.82 | yes | projection |
| exists-join | base | `(EXISTS x. A(x,y)) AND B(y,z)` | 0.37 | 0.37 | 0.05 | 13 | 0.32 | 0.32 | 0.05 | 22 | 0.31 | 0.31 | 0.04 | 21 | 0.86 | yes | projection feeding a join |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.38 | 0.38 | 0.05 | 13 | 0.33 | 0.33 | 0.06 | 22 | 0.33 | 0.32 | 0.04 | 21 | 0.88 | yes | quantifier over a join, guarded |
| exists-wide | base | `(EXISTS z. D(x,y,z)) AND NOT A(x,y)` | 0.28 | 0.28 | 0.02 | 13 | 0.23 | 0.23 | 0.03 | 22 | 0.23 | 0.23 | 0.02 | 20 | 0.82 | yes | projection of a ternary, then anti-join |
| prev-unary | base | `PREV[0,1] C(x)` | 0.17 | 0.17 | 0.01 | 13 | 0.12 | 0.12 | 0.01 | 20 | 0.12 | 0.12 | 0.01 | 19 | 0.69 | yes | one time point back |
| next-unary | base | `NEXT[0,1] C(x)` | 0.17 | 0.17 | 0.01 | 13 | 0.11 | 0.11 | 0.01 | 20 | 0.12 | 0.12 | 0.01 | 19 | 0.68 | yes | one time point ahead: a one-step buffer |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.30 | 0.30 | -0.01 | 13 | 0.26 | 0.26 | 0.00 | 22 | 0.25 | 0.25 | -0.01 | 21 | 0.87 | yes | joined with the previous table |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.32 | 0.32 | 0.01 | 13 | 0.27 | 0.27 | 0.01 | 22 | 0.26 | 0.26 | -0.00 | 21 | 0.85 | yes | joined with the next table |
| prev-first | base | `A(x,y) AND NOT PREV[0,1] A(x,y)` | 0.28 | 0.28 | 0.05 | 13 | 0.23 | 0.23 | 0.06 | 22 | 0.24 | 0.24 | 0.06 | 21 | 0.83 | yes | tuples new since the previous time point |
| prev-join3 | base | `A(x,y) AND PREV[0,1] (B(x,z) AND C(z))` | 0.35 | 0.35 | 0.02 | 13 | 0.30 | 0.30 | 0.02 | 22 | 0.30 | 0.30 | 0.02 | 21 | 0.85 | yes | Prev of a join |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.30 | 0.30 | -0.02 | 13 | 0.26 | 0.26 | -0.00 | 22 | 0.25 | 0.25 | -0.01 | 21 | 0.87 | yes | previous time point with the same timestamp |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.32 | 0.32 | 0.01 | 13 | 0.28 | 0.28 | 0.03 | 22 | 0.28 | 0.28 | 0.02 | 21 | 0.88 | yes | next time point with the same timestamp |
| once-raw0 | base | `ONCE[0,0] C(x)` | 0.19 | 0.19 | 0.03 | 13 | 0.13 | 0.13 | 0.03 | 20 | 0.13 | 0.13 | 0.03 | 20 | 0.71 | yes | the current time point only |
| once-raw5 | base | `ONCE[0,5] C(x)` | 0.24 | 0.24 | 0.08 | 13 | 0.18 | 0.18 | 0.07 | 21 | 0.18 | 0.18 | 0.07 | 20 | 0.76 | yes | unguarded, small predicate: the verdict is the window |
| once-raw20 | base | `ONCE[0,20] C(x)` | 0.28 | 0.28 | 0.13 | 13 | 0.23 | 0.23 | 0.12 | 22 | 0.23 | 0.23 | 0.13 | 21 | 0.80 | yes | window of 200 tuples, at most 200 distinct |
| once-g1 | base | `A(x,y) AND ONCE[0,1] B(x,y)` | 0.52 | 0.52 | 0.20 | 14 | 0.48 | 0.48 | 0.22 | 22 | 0.47 | 0.47 | 0.21 | 21 | 0.92 | yes | guarded: the window is probed, not printed |
| once-g5 | base | `A(x,y) AND ONCE[0,5] B(x,y)` | 0.62 | 0.62 | 0.31 | 14 | 0.58 | 0.58 | 0.32 | 23 | 0.57 | 0.57 | 0.30 | 22 | 0.93 | yes | 240 tuples in the window |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.91 | 0.91 | 0.60 | 17 | 0.91 | 0.90 | 0.64 | 25 | 0.92 | 0.92 | 0.65 | 23 | 0.99 | yes | 2000 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.64 | 1.64 | 1.33 | 35 | 1.63 | 1.63 | 1.37 | 43 | 1.61 | 1.61 | 1.34 | 42 | 0.99 | yes | 20000: half of the 40000 possible tuples |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | 1.37 | 1.37 | 1.05 | 85 | 1.35 | 1.35 | 1.09 | 94 | 1.36 | 1.36 | 1.09 | 92 | 0.99 | yes | the window saturates: every tuple has been seen |
| once-first5 | base | `A(x,y) AND NOT ONCE[1,5] A(x,y)` | 0.56 | 0.56 | 0.33 | 14 | 0.52 | 0.52 | 0.34 | 22 | 0.53 | 0.53 | 0.35 | 22 | 0.93 | yes | first occurrence within the window |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | 0.83 | 0.83 | 0.60 | 16 | 0.80 | 0.80 | 0.62 | 25 | 0.82 | 0.82 | 0.65 | 24 | 0.96 | yes |  |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | 1.49 | 1.49 | 1.26 | 36 | 1.47 | 1.47 | 1.29 | 44 | 1.43 | 1.43 | 1.26 | 44 | 0.99 | yes |  |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | 1.01 | 1.01 | 0.79 | 15 | 0.91 | 0.91 | 0.74 | 24 | 0.97 | 0.97 | 0.79 | 23 | 0.90 | yes | positive lower bound: entries wait before they count |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | 0.92 | 0.92 | 0.70 | 26 | 0.84 | 0.83 | 0.66 | 35 | 0.91 | 0.91 | 0.72 | 33 | 0.91 | yes | a long wait, a short window |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | 1.06 | 1.06 | 0.75 | 88 | 1.04 | 1.04 | 0.78 | 93 | 1.03 | 1.03 | 0.76 | 92 | 0.98 | yes | unbounded: the window only grows |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | 0.89 | 0.89 | 0.66 | 79 | 0.82 | 0.82 | 0.65 | 89 | 0.84 | 0.84 | 0.66 | 89 | 0.92 | yes | first occurrence ever |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | 0.93 | 0.93 | 0.61 | 16 | 0.90 | 0.90 | 0.64 | 25 | 0.89 | 0.89 | 0.62 | 24 | 0.97 | yes | half-open interval |
| onceex-5 | base | `C(x) AND (EXISTS y. ONCE[0,5] A(x,y))` | 0.49 | 0.49 | 0.27 | 13 | 0.44 | 0.44 | 0.27 | 22 | 0.44 | 0.44 | 0.26 | 21 | 0.91 | yes | the window is projected before the guard applies |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | 0.48 | 0.48 | 0.26 | 14 | 0.42 | 0.42 | 0.25 | 23 | 0.43 | 0.43 | 0.25 | 22 | 0.89 | yes |  |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | 0.48 | 0.48 | 0.26 | 15 | 0.42 | 0.42 | 0.25 | 23 | 0.42 | 0.42 | 0.24 | 22 | 0.87 | yes |  |
| onceex-not5 | base | `C(x) AND NOT (EXISTS y. ONCE[1,5] A(x,y))` | 0.50 | 0.50 | 0.28 | 14 | 0.44 | 0.44 | 0.27 | 22 | 0.44 | 0.44 | 0.26 | 21 | 0.89 | yes | negated |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | 0.47 | 0.47 | 0.25 | 15 | 0.40 | 0.40 | 0.23 | 23 | 0.40 | 0.40 | 0.22 | 22 | 0.86 | yes |  |
| once-rate10 | rate10 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.17 | 0.17 | 0.08 | 14 | 0.16 | 0.16 | 0.08 | 22 | 0.16 | 0.16 | 0.08 | 21 | 0.98 | yes | 200 tuples in the window |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | 1.69 | 1.69 | 1.05 | 16 | 1.67 | 1.67 | 1.15 | 25 | 1.66 | 1.66 | 1.13 | 24 | 0.99 | yes | 1600 |
| once-dom50 | dom50 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.74 | 0.74 | 0.45 | 15 | 0.71 | 0.71 | 0.48 | 24 | 0.71 | 0.71 | 0.47 | 22 | 0.97 | yes | 2500 possible tuples: the window nearly saturates |
| once-dom1000 | dom1000 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.71 | 0.71 | 0.41 | 15 | 0.68 | 0.68 | 0.44 | 24 | 0.67 | 0.67 | 0.42 | 23 | 0.96 | yes | a million possible: every tuple new |
| since-bb5 | base | `A(x,y) SINCE[0,5] B(x,y)` | 0.46 | 0.46 | 0.15 | 14 | 0.41 | 0.41 | 0.15 | 22 | 0.40 | 0.40 | 0.13 | 21 | 0.89 | yes | both binary: the left operand must hold at every time point |
| since-bb50 | base | `A(x,y) SINCE[0,50] B(x,y)` | 0.49 | 0.49 | 0.17 | 15 | 0.44 | 0.44 | 0.18 | 24 | 0.44 | 0.44 | 0.17 | 23 | 0.90 | yes |  |
| since-bb500 | base | `A(x,y) SINCE[0,500] B(x,y)` | 0.50 | 0.50 | 0.19 | 26 | 0.45 | 0.45 | 0.19 | 34 | 0.46 | 0.46 | 0.19 | 33 | 0.90 | yes |  |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 0.52 | 0.52 | 0.19 | 14 | 0.47 | 0.47 | 0.19 | 22 | 0.47 | 0.47 | 0.19 | 21 | 0.91 | yes | unary left operand |
| since-u50 | base | `B(x,y) AND (C(x) SINCE[0,50] A(x,y))` | 0.56 | 0.56 | 0.22 | 15 | 0.51 | 0.51 | 0.23 | 24 | 0.50 | 0.50 | 0.22 | 23 | 0.91 | yes |  |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 0.57 | 0.56 | 0.23 | 26 | 0.53 | 0.53 | 0.25 | 34 | 0.52 | 0.52 | 0.24 | 33 | 0.93 | yes |  |
| since-nu5 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,5] A(x,y))` | 0.85 | 0.84 | 0.51 | 14 | 0.83 | 0.83 | 0.55 | 23 | 0.81 | 0.81 | 0.53 | 22 | 0.98 | yes | negated unary left operand |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 0.92 | 0.92 | 0.59 | 16 | 0.91 | 0.91 | 0.63 | 25 | 0.89 | 0.89 | 0.61 | 23 | 0.99 | yes |  |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | 0.89 | 0.89 | 0.56 | 26 | 0.87 | 0.87 | 0.59 | 35 | 0.83 | 0.83 | 0.55 | 33 | 0.98 | yes |  |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | 0.79 | 0.79 | 0.46 | 14 | 0.75 | 0.75 | 0.47 | 23 | 0.77 | 0.77 | 0.49 | 22 | 0.95 | yes | negated binary left operand |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | 1.23 | 1.23 | 0.90 | 15 | 1.15 | 1.14 | 0.87 | 24 | 1.19 | 1.19 | 0.91 | 23 | 0.93 | yes |  |
| since-lb | base | `A(x,y) SINCE[2,500] B(x,y)` | 0.58 | 0.58 | 0.27 | 26 | 0.54 | 0.54 | 0.28 | 36 | 0.54 | 0.54 | 0.27 | 33 | 0.93 | yes | positive lower bound |
| since-inf | base | `C(x) SINCE[5,*) A(x,y)` | 0.46 | 0.46 | 0.24 | 46 | 0.40 | 0.40 | 0.23 | 55 | 0.41 | 0.41 | 0.23 | 54 | 0.86 | yes | unbounded |
| ev-g1 | base | `A(x,y) AND EVENTUALLY[0,1] B(x,y)` | 0.52 | 0.52 | 0.21 | 14 | 0.48 | 0.48 | 0.22 | 22 | 0.48 | 0.48 | 0.21 | 21 | 0.92 | yes | one time point of delay |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 0.81 | 0.81 | 0.50 | 16 | 0.81 | 0.81 | 0.55 | 25 | 0.80 | 0.80 | 0.53 | 24 | 1.00 | yes | verdicts delayed by 20 time points |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.76 | 1.75 | 1.44 | 47 | 1.79 | 1.78 | 1.52 | 56 | 1.81 | 1.81 | 1.54 | 55 | 1.02 | yes | 500 time points buffered |
| ev-n1 | base | `A(x,y) AND NOT EVENTUALLY[0,1] B(x,y)` | 0.58 | 0.58 | 0.27 | 14 | 0.54 | 0.54 | 0.28 | 22 | 0.54 | 0.54 | 0.27 | 21 | 0.93 | yes | negated (the P2 shape) |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 0.88 | 0.87 | 0.56 | 16 | 0.85 | 0.85 | 0.59 | 25 | 0.86 | 0.86 | 0.59 | 24 | 0.97 | yes |  |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | 1.84 | 1.84 | 1.52 | 47 | 1.81 | 1.81 | 1.55 | 56 | 1.82 | 1.82 | 1.55 | 55 | 0.99 | yes |  |
| ev-raw5 | base | `EVENTUALLY[0,5] C(x)` | 0.24 | 0.24 | 0.09 | 13 | 0.19 | 0.18 | 0.08 | 21 | 0.19 | 0.19 | 0.08 | 21 | 0.76 | yes | unguarded, small predicate |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | 0.50 | 0.50 | 0.28 | 14 | 0.43 | 0.43 | 0.26 | 23 | 0.44 | 0.44 | 0.26 | 21 | 0.87 | yes | quantifier over the future window |
| until-bb5 | base | `A(x,y) UNTIL[0,5] B(x,y)` | 0.48 | 0.48 | 0.17 | 14 | 0.43 | 0.43 | 0.17 | 23 | 0.43 | 0.43 | 0.17 | 21 | 0.88 | yes | both binary |
| until-bb50 | base | `A(x,y) UNTIL[0,50] B(x,y)` | 0.53 | 0.53 | 0.21 | 16 | 0.47 | 0.47 | 0.21 | 24 | 0.46 | 0.46 | 0.20 | 23 | 0.90 | yes |  |
| until-bb500 | base | `A(x,y) UNTIL[0,500] B(x,y)` | 0.53 | 0.53 | 0.21 | 30 | 0.47 | 0.47 | 0.21 | 38 | 0.48 | 0.48 | 0.22 | 37 | 0.89 | yes |  |
| until-u5 | base | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.49 | 0.49 | 0.16 | 14 | 0.44 | 0.44 | 0.17 | 23 | 0.44 | 0.44 | 0.16 | 22 | 0.90 | yes | unary left operand |
| until-u50 | base | `B(x,y) AND (C(x) UNTIL[0,50] A(x,y))` | 0.55 | 0.55 | 0.22 | 16 | 0.51 | 0.51 | 0.23 | 25 | 0.50 | 0.50 | 0.22 | 24 | 0.93 | yes |  |
| until-nu20 | base | `B(x,y) AND ((NOT C(x)) UNTIL[0,20] A(x,y))` | 0.94 | 0.94 | 0.61 | 16 | 0.92 | 0.92 | 0.64 | 25 | 0.92 | 0.92 | 0.64 | 24 | 0.97 | yes | negated unary left operand |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 0.80 | 0.80 | 0.49 | 17 | 0.78 | 0.78 | 0.52 | 26 | 0.78 | 0.78 | 0.52 | 25 | 0.97 | yes | the same timestamp only: 60 time points |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | 1.10 | 1.10 | 0.78 | 23 | 1.08 | 1.08 | 0.83 | 33 | 1.09 | 1.09 | 0.83 | 30 | 0.98 | yes | 180 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.58 | 1.58 | 1.27 | 43 | 1.57 | 1.57 | 1.31 | 52 | 1.67 | 1.67 | 1.41 | 46 | 0.99 | yes | 660 time points buffered under the conjunction |
| burst-p2 | burst | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,5] C(y)` | 0.36 | 0.36 | 0.11 | 17 | 0.30 | 0.30 | 0.10 | 25 | 0.30 | 0.30 | 0.10 | 24 | 0.84 | yes | the P2 policy shape |
| burst-u1 | burst | `A(x,y) UNTIL[0,1] B(x,y)` | 0.52 | 0.52 | 0.20 | 16 | 0.46 | 0.46 | 0.20 | 25 | 0.46 | 0.46 | 0.20 | 24 | 0.89 | yes | Until over 120 time points |
| burst-u5 | burst | `A(x,y) UNTIL[0,5] B(x,y)` | 0.51 | 0.51 | 0.20 | 20 | 0.46 | 0.46 | 0.20 | 29 | 0.46 | 0.46 | 0.20 | 28 | 0.89 | yes |  |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.54 | 0.54 | 0.20 | 24 | 0.50 | 0.50 | 0.22 | 34 | 0.50 | 0.50 | 0.22 | 33 | 0.92 | yes | unary left operand |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | 1.30 | 1.30 | 0.99 | 22 | 1.28 | 1.28 | 1.02 | 34 | 1.23 | 1.23 | 0.97 | 32 | 0.98 | yes | the past on the same log, for comparison |
| burst-p3 | burst | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.51 | 0.51 | 0.19 | 24 | 0.44 | 0.44 | 0.19 | 32 | 0.44 | 0.44 | 0.18 | 31 | 0.87 | yes | the P3 policy shape |
| nest-oo5 | base | `A(x,y) AND ONCE[0,5] (B(y,z) AND ONCE[0,5] C(z))` | 0.57 | 0.57 | 0.24 | 14 | 0.52 | 0.52 | 0.25 | 22 | 0.53 | 0.53 | 0.25 | 21 | 0.91 | yes | a window over a window |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | 1.35 | 1.35 | 1.02 | 15 | 1.24 | 1.24 | 0.97 | 24 | 1.35 | 1.35 | 1.07 | 22 | 0.92 | yes |  |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | 2.33 | 2.33 | 1.99 | 16 | 2.07 | 2.06 | 1.79 | 25 | 2.38 | 2.38 | 2.10 | 24 | 0.89 | yes |  |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | 0.94 | 0.94 | 0.84 | 16 | 0.39 | 0.39 | 0.30 | 24 | 0.97 | 0.96 | 0.88 | 23 | 0.42 | yes | a long outer window, on the thin log |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | 1.36 | 1.36 | 1.03 | 16 | 1.26 | 1.26 | 0.98 | 24 | 1.36 | 1.36 | 1.08 | 23 | 0.92 | yes | future over past |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | 1.39 | 1.39 | 1.06 | 16 | 1.29 | 1.29 | 1.01 | 25 | 1.40 | 1.40 | 1.12 | 24 | 0.93 | yes | past over future |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | 1.14 | 1.14 | 0.81 | 16 | 1.13 | 1.13 | 0.85 | 25 | 1.13 | 1.13 | 0.85 | 24 | 0.99 | yes | a window as the left operand of Since |
| nest-notso | base | `A(x,y) AND NOT ((B(x,y) SINCE[0,20] A(x,y)) AND ONCE[0,20] C(y))` | 0.64 | 0.64 | 0.31 | 14 | 0.60 | 0.60 | 0.32 | 23 | 0.60 | 0.60 | 0.32 | 22 | 0.94 | yes | negated Since |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 0.62 | 0.62 | 0.28 | 14 | 0.57 | 0.57 | 0.29 | 23 | 0.57 | 0.57 | 0.29 | 22 | 0.92 | yes | anti-join with a Since |
| nest-notuntil | base | `A(x,y) AND NOT (C(x) UNTIL[0,20] B(x,y))` | 0.61 | 0.61 | 0.28 | 15 | 0.56 | 0.56 | 0.29 | 24 | 0.58 | 0.58 | 0.30 | 23 | 0.92 | yes | anti-join with an Until |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | 1.41 | 1.41 | 1.10 | 19 | 1.41 | 1.41 | 1.15 | 28 | 1.38 | 1.38 | 1.11 | 27 | 1.00 | yes | last occurrence: past and future together |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 0.39 | 0.39 | 0.16 | 13 | 0.33 | 0.33 | 0.16 | 22 | 0.34 | 0.34 | 0.16 | 21 | 0.85 | yes | grouped count, about 200 groups |
| agg-sum | base | `r <- SUM y; x A(x,y)` | 0.39 | 0.39 | 0.16 | 13 | 0.33 | 0.33 | 0.15 | 22 | 0.33 | 0.33 | 0.16 | 21 | 0.83 | yes |  |
| agg-min | base | `r <- MIN y; x A(x,y)` | 0.38 | 0.37 | 0.14 | 13 | 0.31 | 0.31 | 0.14 | 22 | 0.32 | 0.32 | 0.14 | 21 | 0.83 | yes |  |
| agg-max | base | `r <- MAX y; x A(x,y)` | 0.38 | 0.38 | 0.14 | 13 | 0.31 | 0.31 | 0.13 | 22 | 0.32 | 0.32 | 0.14 | 21 | 0.82 | yes |  |
| agg-avg | base | `r <- AVG y; x A(x,y)` | 0.50 | 0.50 | 0.27 | 13 | 0.44 | 0.44 | 0.26 | 22 | 0.44 | 0.44 | 0.26 | 21 | 0.87 | yes |  |
| agg-med | base | `r <- MED y; x A(x,y)` | 0.53 | 0.52 | 0.29 | 13 | 0.46 | 0.46 | 0.29 | 22 | 0.46 | 0.46 | 0.29 | 21 | 0.88 | yes | the median needs the whole group |
| agg-nogroup | base | `r <- CNT y A(x,y)` | 0.25 | 0.25 | 0.02 | 13 | 0.19 | 0.19 | 0.02 | 21 | 0.20 | 0.20 | 0.02 | 20 | 0.77 | yes | one group |
| agg-join | base | `r <- CNT z; x (A(x,y) AND B(y,z))` | 0.44 | 0.44 | 0.13 | 13 | 0.38 | 0.38 | 0.12 | 22 | 0.39 | 0.39 | 0.12 | 21 | 0.86 | yes | aggregation of a join |
| aggonce-cnt5 | base | `r <- CNT y; x ONCE[0,5] A(x,y)` | 0.74 | 0.74 | 0.51 | 14 | 0.67 | 0.67 | 0.50 | 23 | 0.69 | 0.69 | 0.51 | 22 | 0.91 | yes | grouped count of the window |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | 1.04 | 1.04 | 0.81 | 16 | 0.97 | 0.97 | 0.80 | 24 | 0.98 | 0.97 | 0.80 | 23 | 0.93 | yes |  |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | 1.53 | 1.53 | 1.30 | 31 | 1.42 | 1.42 | 1.25 | 40 | 1.47 | 1.46 | 1.29 | 39 | 0.93 | yes |  |
| aggonce-sum5 | base | `r <- SUM y; x ONCE[0,5] A(x,y)` | 0.75 | 0.74 | 0.51 | 14 | 0.65 | 0.65 | 0.48 | 23 | 0.68 | 0.68 | 0.51 | 22 | 0.87 | yes |  |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | 1.04 | 1.04 | 0.81 | 16 | 0.96 | 0.96 | 0.79 | 24 | 0.97 | 0.96 | 0.79 | 24 | 0.93 | yes |  |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | 1.54 | 1.53 | 1.30 | 31 | 1.45 | 1.44 | 1.27 | 40 | 1.48 | 1.47 | 1.30 | 39 | 0.94 | yes |  |
| aggonce-min5 | base | `r <- MIN y; x ONCE[0,5] A(x,y)` | 0.89 | 0.89 | 0.66 | 14 | 0.83 | 0.82 | 0.65 | 23 | 0.85 | 0.85 | 0.67 | 22 | 0.93 | yes | the extremum leaves with its tuple: an order per group |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | 1.20 | 1.20 | 0.97 | 17 | 1.14 | 1.14 | 0.97 | 26 | 1.15 | 1.15 | 0.98 | 25 | 0.95 | yes |  |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | 1.21 | 1.21 | 0.98 | 17 | 1.12 | 1.12 | 0.94 | 26 | 1.14 | 1.14 | 0.96 | 25 | 0.92 | yes |  |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | 1.17 | 1.17 | 0.94 | 14 | 1.10 | 1.10 | 0.93 | 23 | 1.10 | 1.10 | 0.92 | 22 | 0.94 | yes |  |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | 1.70 | 1.70 | 1.47 | 16 | 1.63 | 1.63 | 1.46 | 25 | 1.63 | 1.63 | 1.45 | 24 | 0.96 | yes |  |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | 1.44 | 1.42 | 1.19 | 15 | 1.29 | 1.29 | 1.12 | 23 | 1.32 | 1.32 | 1.14 | 22 | 0.90 | yes |  |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | 1.95 | 1.95 | 1.72 | 15 | 1.89 | 1.88 | 1.71 | 24 | 1.88 | 1.88 | 1.70 | 24 | 0.97 | yes |  |
| aggonce-c5 | base | `r <- CNT x ONCE[0,5] C(x)` | 0.21 | 0.21 | 0.05 | 13 | 0.15 | 0.15 | 0.04 | 21 | 0.15 | 0.15 | 0.04 | 20 | 0.70 | yes | closed left operand, no group: the fused window |
| aggonce-c50 | base | `r <- CNT x ONCE[0,50] C(x)` | 0.23 | 0.23 | 0.07 | 14 | 0.16 | 0.16 | 0.06 | 22 | 0.16 | 0.16 | 0.06 | 21 | 0.71 | yes |  |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.22 | 0.22 | 0.06 | 16 | 0.16 | 0.16 | 0.05 | 24 | 0.16 | 0.16 | 0.05 | 23 | 0.71 | yes |  |
| aggonce-c2000 | base | `r <- CNT x ONCE[0,2000] C(x)` | 0.21 | 0.21 | 0.06 | 19 | 0.15 | 0.15 | 0.05 | 27 | 0.15 | 0.15 | 0.05 | 26 | 0.72 | yes |  |
| aggonce-wide | base | `r <- CNT z; x,y ONCE[0,5] D(x,y,z)` | 0.33 | 0.33 | 0.16 | 13 | 0.28 | 0.28 | 0.16 | 22 | 0.29 | 0.29 | 0.17 | 21 | 0.84 | yes | two group columns over a ternary window |
| aggonce-rate10 | rate10 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.37 | 0.37 | 0.30 | 14 | 0.34 | 0.34 | 0.28 | 23 | 0.35 | 0.35 | 0.30 | 21 | 0.92 | yes | the same sum as the rate and the domain grow |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.58 | 1.58 | 1.12 | 16 | 1.43 | 1.43 | 1.08 | 25 | 1.47 | 1.47 | 1.11 | 24 | 0.91 | yes |  |
| aggonce-dom50 | dom50 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.61 | 0.61 | 0.39 | 15 | 0.53 | 0.53 | 0.36 | 24 | 0.53 | 0.53 | 0.36 | 23 | 0.88 | yes | 50 groups, many tuples each |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.88 | 1.88 | 1.65 | 15 | 1.75 | 1.75 | 1.58 | 24 | 1.76 | 1.76 | 1.59 | 23 | 0.93 | yes | up to 840 groups of one or two tuples |
| aggev-cnt5 | base | `r <- CNT y; x EVENTUALLY[0,5] A(x,y)` | 0.87 | 0.87 | 0.64 | 14 | 0.82 | 0.82 | 0.64 | 23 | 0.85 | 0.85 | 0.67 | 22 | 0.94 | yes | the window completes late |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | 1.09 | 1.08 | 0.85 | 15 | 1.02 | 1.02 | 0.85 | 24 | 1.06 | 1.06 | 0.88 | 23 | 0.94 | yes |  |
| aggguard-cnt | base | `A(x,y) AND (r <- CNT z; y B(y,z)) AND r < 3` | 0.51 | 0.51 | 0.20 | 13 | 0.45 | 0.45 | 0.19 | 22 | 0.46 | 0.46 | 0.19 | 21 | 0.89 | yes | aggregate joined and filtered |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | 0.81 | 0.81 | 0.59 | 15 | 0.72 | 0.72 | 0.55 | 24 | 0.73 | 0.73 | 0.55 | 23 | 0.90 | yes | aggregate of a window, guarded |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | 1.09 | 1.09 | 0.87 | 15 | 0.99 | 0.99 | 0.82 | 24 | 1.05 | 1.05 | 0.87 | 23 | 0.91 | yes | aggregate of a window, anti-joined |
| let-once | base | `LET P(x) = ONCE[0,50] C(x) IN A(x,y) AND P(x)` | 0.38 | 0.38 | 0.16 | 14 | 0.32 | 0.32 | 0.15 | 22 | 0.32 | 0.32 | 0.14 | 21 | 0.85 | yes | a window bound once, used as a predicate |
| let-twice | base | `LET Q(x,y) = A(x,y) AND B(y,x) IN Q(x,y) AND ONCE[0,50] Q(y,x)` | 0.38 | 0.38 | 0.06 | 13 | 0.33 | 0.33 | 0.07 | 22 | 0.32 | 0.32 | 0.05 | 21 | 0.88 | yes | one definition used twice, permuted |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.41 | 0.41 | 0.08 | 13 | 0.37 | 0.37 | 0.09 | 22 | 0.37 | 0.37 | 0.09 | 21 | 0.90 | yes | a negated definition |
| let-nested | base | `LET P(x,y) = A(x,y) AND NOT B(x,y) IN LET Q(x) = EXISTS y. P(x,y) IN C(x) AND Q(x)` | 0.45 | 0.45 | 0.11 | 13 | 0.39 | 0.39 | 0.11 | 22 | 0.39 | 0.39 | 0.11 | 21 | 0.88 | yes | two levels |
| wide-once5 | base | `D(x,y,z) AND ONCE[0,5] D(x,y,z)` | 0.26 | 0.26 | 0.09 | 13 | 0.21 | 0.21 | 0.09 | 22 | 0.20 | 0.20 | 0.08 | 21 | 0.80 | yes | three-column tuples in the window |
| wide-once50 | base | `D(x,y,z) AND ONCE[0,50] D(x,y,z)` | 0.31 | 0.31 | 0.14 | 14 | 0.26 | 0.26 | 0.14 | 23 | 0.26 | 0.26 | 0.14 | 22 | 0.85 | yes |  |
| wide-once500 | base | `D(x,y,z) AND ONCE[0,500] D(x,y,z)` | 0.45 | 0.45 | 0.28 | 20 | 0.40 | 0.40 | 0.28 | 29 | 0.40 | 0.40 | 0.28 | 28 | 0.89 | yes |  |
| wide-first | base | `D(x,y,z) AND NOT ONCE[1,50] D(x,y,z)` | 0.31 | 0.31 | 0.14 | 14 | 0.26 | 0.26 | 0.14 | 23 | 0.26 | 0.26 | 0.13 | 22 | 0.82 | yes | first occurrence of a ternary tuple |
| wide-ev | base | `D(x,y,z) AND EVENTUALLY[0,20] D(x,y,z)` | 0.28 | 0.28 | 0.11 | 14 | 0.23 | 0.23 | 0.11 | 22 | 0.23 | 0.23 | 0.11 | 21 | 0.83 | yes |  |
| wide-since | base | `D(x,y,z) SINCE[0,20] D(z,y,x)` | 0.23 | 0.23 | 0.06 | 13 | 0.18 | 0.18 | 0.05 | 22 | 0.17 | 0.17 | 0.05 | 21 | 0.77 | yes | Since with permuted ternary operands |
| wide-until | base | `D(x,y,z) UNTIL[0,20] D(z,y,x)` | 0.24 | 0.24 | 0.07 | 13 | 0.18 | 0.18 | 0.06 | 22 | 0.18 | 0.18 | 0.06 | 21 | 0.76 | yes |  |
| wide-oncejoin | base | `D(x,y,z) AND ONCE[0,50] (A(x,y) AND B(y,z))` | 0.51 | 0.51 | 0.17 | 14 | 0.47 | 0.47 | 0.18 | 23 | 0.47 | 0.47 | 0.17 | 22 | 0.91 | yes | a join inside the window |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 0.62 | 0.62 | 0.26 | 13 | 0.58 | 0.58 | 0.27 | 22 | 0.56 | 0.56 | 0.25 | 21 | 0.93 | yes | 88 tuples in the window |
| long-g100 | long | `A(x,y) AND ONCE[0,100] B(x,y)` | 0.85 | 0.85 | 0.48 | 15 | 0.82 | 0.82 | 0.51 | 23 | 0.81 | 0.81 | 0.50 | 23 | 0.97 | yes | 808 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | 1.52 | 1.52 | 1.15 | 23 | 1.50 | 1.49 | 1.18 | 32 | 1.45 | 1.45 | 1.14 | 31 | 0.99 | yes | 8008 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.54 | 1.54 | 1.18 | 88 | 1.52 | 1.52 | 1.20 | 97 | 1.51 | 1.51 | 1.20 | 96 | 0.98 | yes | 80008: twice the 40000 possible tuples |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | 0.80 | 0.80 | 0.52 | 15 | 0.77 | 0.77 | 0.55 | 24 | 0.75 | 0.75 | 0.54 | 23 | 0.96 | yes |  |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | 1.37 | 1.37 | 1.09 | 86 | 1.29 | 1.29 | 1.08 | 94 | 1.29 | 1.29 | 1.07 | 96 | 0.94 | yes |  |
| long-ev100 | long | `A(x,y) AND NOT EVENTUALLY[0,100] B(x,y)` | 0.98 | 0.98 | 0.61 | 15 | 0.94 | 0.94 | 0.63 | 24 | 0.93 | 0.93 | 0.62 | 23 | 0.96 | yes | 100 time points buffered |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | 1.78 | 1.78 | 1.42 | 28 | 1.73 | 1.73 | 1.42 | 37 | 1.71 | 1.70 | 1.40 | 37 | 0.97 | yes | 1000 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 0.51 | 0.50 | 0.19 | 14 | 0.45 | 0.45 | 0.20 | 23 | 0.42 | 0.42 | 0.18 | 22 | 0.89 | yes |  |
| long-cnt100 | long | `r <- CNT x ONCE[0,100] C(x)` | 0.38 | 0.38 | 0.15 | 14 | 0.29 | 0.29 | 0.12 | 22 | 0.28 | 0.28 | 0.12 | 21 | 0.76 | yes | the fused count over 400 tuples |
| long-cnt10000 | long | `r <- CNT x ONCE[0,10000] C(x)` | 0.35 | 0.35 | 0.12 | 28 | 0.26 | 0.26 | 0.10 | 34 | 0.26 | 0.26 | 0.10 | 33 | 0.75 | yes | over 40000 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | 2.52 | 2.52 | 2.24 | 15 | 2.35 | 2.34 | 2.12 | 24 | 2.41 | 2.41 | 2.20 | 23 | 0.93 | yes | grouped sum over 800 tuples |
| pol-p2 | base | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,6] C(y)` | 0.35 | 0.35 | 0.13 | 14 | 0.29 | 0.29 | 0.12 | 22 | 0.29 | 0.29 | 0.11 | 21 | 0.83 | yes | P2: no report within six seconds |
| pol-p3 | base | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.52 | 0.52 | 0.20 | 14 | 0.46 | 0.46 | 0.20 | 23 | 0.47 | 0.47 | 0.20 | 22 | 0.89 | yes | P3: no earlier authorisation |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | 1.14 | 1.14 | 0.81 | 17 | 1.11 | 1.11 | 0.83 | 25 | 1.11 | 1.11 | 0.83 | 24 | 0.97 | yes | an A without a matching B in the window |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | 0.68 | 0.68 | 0.35 | 14 | 0.63 | 0.63 | 0.35 | 23 | 0.64 | 0.63 | 0.35 | 22 | 0.92 | yes | a nested chain of conditions |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | 0.64 | 0.64 | 0.41 | 16 | 0.56 | 0.56 | 0.38 | 25 | 0.56 | 0.56 | 0.39 | 25 | 0.87 | yes | a count over a window against a threshold |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.69 | 0.69 | 0.47 | 16 | 0.62 | 0.62 | 0.45 | 25 | 0.62 | 0.62 | 0.44 | 24 | 0.90 | yes | a sum over a window, anti-joined and thresholded |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | 0.59 | 0.59 | 0.28 | 15 | 0.53 | 0.53 | 0.27 | 23 | 0.54 | 0.54 | 0.27 | 22 | 0.89 | yes | first occurrence of a joined pair |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 1.15 | 1.15 | 0.81 | 19 | 1.14 | 1.14 | 0.86 | 28 | 1.12 | 1.11 | 0.83 | 27 | 0.99 | yes | past and future conditions together |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 1.48 | 1.48 | 1.14 | 34 | 1.41 | 1.41 | 1.12 | 44 | 1.35 | 1.35 | 1.06 | 45 | 0.95 | yes | the same on the bursty log |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 0.39 | 0.39 | 0.17 | 14 | 0.33 | 0.33 | 0.16 | 22 | 0.33 | 0.33 | 0.15 | 21 | 0.86 | yes | a Let-bound condition used positively and negatively |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.32 | 0.32 | 0.00 | 13 | 0.27 | 0.27 | 0.01 | 22 | 0.27 | 0.27 | -0.00 | 21 | 0.86 | yes | a one-test past regex, guarded |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.38 | 0.38 | 0.06 | 14 | 0.32 | 0.32 | 0.06 | 22 | 0.32 | 0.32 | 0.05 | 21 | 0.85 | yes | the same over a longer window |
| match-palt | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? + B(x,y)?)` | 0.43 | 0.43 | 0.11 | 14 | 0.37 | 0.37 | 0.11 | 22 | 0.37 | 0.37 | 0.11 | 21 | 0.87 | yes | a choice: two tables per step |
| match-pseq | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? . B(x,y)?)` | 0.38 | 0.38 | 0.06 | 13 | 0.32 | 0.32 | 0.06 | 22 | 0.32 | 0.32 | 0.06 | 21 | 0.85 | yes | a concatenation: the derivative walks two states |
| match-pstar | base | `A(x,y) AND MATCHP[0,10] (B(x,y)? . (A(x,y)? . B(x,y)?)*)` | 0.48 | 0.48 | 0.17 | 13 | 0.42 | 0.42 | 0.16 | 22 | 0.41 | 0.41 | 0.14 | 21 | 0.86 | yes | a star: the derivative set grows |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.37 | 0.37 | 0.06 | 14 | 0.32 | 0.32 | 0.06 | 23 | 0.31 | 0.31 | 0.04 | 22 | 0.86 | yes | the future twin, which buffers the window |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 0.48 | 0.48 | 0.17 | 15 | 0.44 | 0.44 | 0.18 | 23 | 0.43 | 0.43 | 0.16 | 22 | 0.91 | yes | a choice in the future |
| match-fseq | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? . B(x,y)?)` | 0.39 | 0.39 | 0.07 | 14 | 0.33 | 0.33 | 0.07 | 23 | 0.33 | 0.33 | 0.06 | 22 | 0.85 | yes | a concatenation in the future |
| match-fburst | burst | `A(x,y) AND MATCHF[0,3] B(x,y)?` | 0.70 | 0.70 | 0.38 | 20 | 0.56 | 0.56 | 0.31 | 28 | 0.61 | 0.61 | 0.35 | 27 | 0.81 | yes | the future regex on the bursty log |
| match-pnarrow | base | `C(x) AND MATCHP[0,20] (EXISTS y. A(x,y))?` | 0.35 | 0.35 | 0.13 | 13 | 0.29 | 0.29 | 0.12 | 22 | 0.29 | 0.29 | 0.10 | 21 | 0.84 | yes | the operand is narrower than the node's frame |
| match-pcnt | base | `r <- CNT x MATCHP[0,20] C(x)?` | 0.20 | 0.20 | 0.04 | 13 | 0.14 | 0.14 | 0.03 | 21 | 0.13 | 0.13 | 0.03 | 20 | 0.69 | yes | an aggregate over a past regex |
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | 0.45 | 0.45 | 0.13 | 14 | 0.38 | 0.38 | 0.12 | 22 | 0.39 | 0.39 | 0.13 | 21 | 0.86 | yes | a short window, the trigger at the conjunct's frame |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | 0.46 | 0.46 | 0.15 | 15 | 0.39 | 0.39 | 0.13 | 23 | 0.41 | 0.41 | 0.14 | 22 | 0.85 | yes | a longer window |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | 0.67 | 0.67 | 0.35 | 14 | 0.60 | 0.60 | 0.34 | 23 | 0.61 | 0.61 | 0.34 | 22 | 0.90 | yes | a positive lower bound: the window starts empty |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | 0.46 | 0.46 | 0.15 | 47 | 0.40 | 0.40 | 0.14 | 56 | 0.41 | 0.41 | 0.15 | 55 | 0.87 | yes | unbounded |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | 0.49 | 0.49 | 0.15 | 14 | 0.42 | 0.42 | 0.14 | 22 | 0.42 | 0.42 | 0.14 | 21 | 0.85 | yes | the trigger narrower than the conjunct |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.28 | 0.28 | 0.02 | 22 | 0.27 | 0.27 | 0.01 | 21 | - | yes | PAST_ALWAYS as a conjunct: the left operand B(x,y) AND FALSE |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.27 | 4.27 | 3.96 | 17 | 0.38 | 0.38 | 0.12 | 22 | 0.39 | 0.39 | 0.13 | 21 | 0.09 | NO | the release twin of atrig-5 |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | - | - | - | 0.42 | 0.41 | 0.15 | 23 | 0.42 | 0.42 | 0.15 | 22 | - | yes | a longer window |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | - | - | - | 0.60 | 0.60 | 0.34 | 24 | 0.61 | 0.61 | 0.35 | 23 | - | yes | a positive lower bound |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.25 | 2.25 | 1.92 | 17 | 0.46 | 0.46 | 0.18 | 23 | 0.46 | 0.46 | 0.18 | 22 | 0.20 | NO | the release narrower than the conjunct |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.38 | 4.38 | 4.06 | 17 | 0.37 | 0.37 | 0.11 | 22 | 0.38 | 0.37 | 0.11 | 22 | 0.08 | NO | releases that decide the verdict |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | - | - | - | 0.91 | 0.91 | 0.65 | 100 | 0.92 | 0.91 | 0.65 | 99 | - | yes | a negated left operand through the freeze rewrite |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.98 | 0.97 | 0.71 | 25 | 0.98 | 0.98 | 0.72 | 24 | - | yes | a temporal conjunct |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.29 | 0.29 | 0.03 | 23 | 0.29 | 0.29 | 0.02 | 22 | - | yes | ALWAYS as a conjunct: the left operand B(x,y) AND FALSE (Rewriting.thy) |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 21 | 0.03 | 0.03 | 0.00 | 20 | 0.91 | yes | no temporal operator under the freeze: the cost of FRZ itself |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.06 | 0.06 | 0.03 | 22 | 0.06 | 0.06 | 0.03 | 21 | 1.00 | yes | a past window over the frozen predicate |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.09 | 0.09 | 0.07 | 14 | 0.08 | 0.08 | 0.06 | 23 | 0.09 | 0.09 | 0.07 | 22 | 0.91 | yes | a wider one |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | 0.24 | 0.24 | 0.21 | 19 | 0.14 | 0.14 | 0.11 | 29 | 0.24 | 0.24 | 0.21 | 27 | 0.58 | yes | wider still |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 0.17 | 0.17 | 0.15 | 24 | 0.13 | 0.13 | 0.11 | 31 | 0.14 | 0.14 | 0.12 | 32 | 0.77 | yes | the unbounded past |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.07 | 0.07 | 0.04 | 14 | 0.06 | 0.06 | 0.04 | 22 | 0.06 | 0.06 | 0.04 | 21 | 0.95 | yes | a window that misses the current time point |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 21 | 0.03 | 0.03 | 0.00 | 20 | 0.96 | yes | the previous time point |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.02 | 14 | 0.05 | 0.05 | 0.01 | 22 | 0.05 | 0.05 | 0.02 | 21 | 0.93 | yes | a Since whose interval misses the current time point |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.04 | 14 | 0.06 | 0.06 | 0.03 | 22 | 0.06 | 0.06 | 0.04 | 21 | 0.94 | yes | the future dual of frz-oncelb |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.00 | 13 | 0.04 | 0.04 | 0.00 | 21 | 0.04 | 0.04 | 0.00 | 20 | 0.98 | yes | and of frz-sincelb |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.09 | 0.09 | 0.06 | 16 | 0.09 | 0.08 | 0.06 | 25 | 0.09 | 0.09 | 0.07 | 24 | 0.95 | yes | a frozen formula that lags: the window is replayed |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.19 | 0.19 | 0.16 | 19 | 0.19 | 0.19 | 0.16 | 28 | 0.19 | 0.19 | 0.17 | 27 | 0.98 | yes | it lags, and the frozen predicate is negated: nothing to hoist |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.16 | 0.16 | 0.13 | 18 | 0.15 | 0.15 | 0.13 | 27 | 0.16 | 0.16 | 0.13 | 26 | 0.98 | yes | it lags, and the frozen predicate is the left operand of a Since |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.09 | 0.09 | 0.07 | 17 | 0.09 | 0.09 | 0.06 | 26 | 0.09 | 0.09 | 0.07 | 25 | 0.95 | yes | frz-neglag with a lag of 30 time points: many pending verdicts |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.19 | 0.19 | 0.16 | 19 | 0.19 | 0.18 | 0.16 | 27 | 0.19 | 0.19 | 0.16 | 26 | 0.99 | yes | and frz-sincelag |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 21 | 0.03 | 0.03 | 0.00 | 20 | 0.95 | yes | the next time point |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.06 | 0.06 | 0.03 | 22 | 0.06 | 0.06 | 0.03 | 21 | 0.97 | yes | a future window |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.01 | 14 | 0.05 | 0.05 | 0.01 | 22 | 0.04 | 0.04 | 0.01 | 21 | 0.99 | yes | the frozen predicate in Since's right operand |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.03 | 0.03 | 0.01 | 13 | 0.03 | 0.03 | 0.01 | 21 | 0.03 | 0.03 | 0.01 | 20 | 1.02 | yes | and in Until's |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.04 | 22 | 0.05 | 0.05 | 0.04 | 21 | 1.03 | yes | a temporal formula frozen |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.04 | 0.04 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 22 | 0.04 | 0.04 | 0.02 | 21 | 1.02 | yes | two freezes, nested |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 0.06 | 0.06 | 0.03 | 14 | 0.06 | 0.06 | 0.03 | 23 | 0.06 | 0.06 | 0.03 | 22 | 0.99 | yes | a binary frozen predicate |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | 0.08 | 0.08 | 0.05 | 14 | 0.08 | 0.08 | 0.05 | 23 | 0.08 | 0.08 | 0.06 | 22 | 0.97 | yes | an aggregation over the frozen window |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 22 | 0.05 | 0.04 | 0.02 | 21 | 0.94 | yes | a projection over it |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.02 | 13 | 0.05 | 0.05 | 0.02 | 22 | 0.05 | 0.05 | 0.02 | 21 | 0.97 | yes | the freeze under a conjunction |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.05 | 0.05 | 0.03 | 22 | 0.98 | yes | frz-once20 on 250 time points |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.17 | 0.17 | 0.13 | 15 | 0.16 | 0.16 | 0.12 | 24 | 0.17 | 0.17 | 0.13 | 23 | 0.91 | yes | and on 1000 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 21 | 0.02 | 0.02 | 0.00 | 20 | 1.00 | yes | frz-now on 250 time points |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.00 | 13 | 0.04 | 0.04 | 0.00 | 21 | 0.04 | 0.04 | 0.00 | 20 | 0.86 | yes | and on 1000 |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | 1.38 | 1.38 | 1.22 | 38 | 0.62 | 0.62 | 0.51 | 33 | 0.59 | 0.59 | 0.48 | 32 | 0.45 | yes | nested releases with 0 in their intervals below a freeze: the right operands are shared |
| frzrw-once | base | `C(x) AND ONCE[0,5] NOT B(x,x)` | 0.26 | 0.26 | 0.01 | 13 | 0.21 | 0.21 | 0.01 | 22 | 0.21 | 0.21 | 0.01 | 21 | 0.79 | yes | the guard frozen into a past window |
| frzrw-once20 | base | `C(x) AND ONCE[0,20] NOT B(x,x)` | 0.26 | 0.26 | 0.01 | 13 | 0.21 | 0.20 | 0.01 | 22 | 0.21 | 0.21 | 0.01 | 21 | 0.78 | yes | a wider one |
| frzrw-oncelb | base | `C(x) AND ONCE[2,10] NOT B(x,x)` | 0.46 | 0.46 | 0.21 | 22 | 0.42 | 0.42 | 0.23 | 25 | 0.41 | 0.41 | 0.21 | 24 | 0.92 | yes | a window that misses the current time point |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | 0.36 | 0.36 | 0.05 | 14 | 0.31 | 0.31 | 0.05 | 22 | 0.31 | 0.31 | 0.04 | 21 | 0.84 | yes | a binary guard |
| frzrw-sincer | base | `C(x) AND (C(x) SINCE[0,5] NOT B(x,x))` | 0.26 | 0.26 | 0.01 | 13 | 0.20 | 0.20 | 0.01 | 22 | 0.21 | 0.21 | 0.01 | 21 | 0.78 | yes | into Since's right operand |
| frzrw-sincelb | base | `C(x) AND ((EXISTS y. A(x,y)) SINCE[1,5] NOT B(x,x))` | 0.91 | 0.91 | 0.57 | 52 | 0.79 | 0.79 | 0.51 | 22 | 0.80 | 0.80 | 0.52 | 22 | 0.87 | yes | and with an interval that misses the current time point |
| frzrw-ev | base | `C(x) AND EVENTUALLY[0,5] NOT B(x,x)` | 0.27 | 0.27 | 0.02 | 13 | 0.22 | 0.22 | 0.02 | 22 | 0.21 | 0.21 | 0.02 | 21 | 0.79 | yes | into a future window |
| frzrw-untilr | base | `C(x) AND (C(x) UNTIL[0,5] NOT B(x,x))` | 0.28 | 0.28 | 0.03 | 13 | 0.22 | 0.22 | 0.02 | 22 | 0.22 | 0.22 | 0.02 | 21 | 0.79 | yes | into Until's right operand |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | 0.82 | 0.82 | 0.48 | 62 | 0.49 | 0.49 | 0.20 | 22 | 0.49 | 0.49 | 0.19 | 22 | 0.60 | yes | a rare guard outside a negated Since, whose left operand restricts the right one by NEXT |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | 0.74 | 0.74 | 0.38 | 20 | 0.42 | 0.42 | 0.11 | 22 | 0.41 | 0.41 | 0.10 | 22 | 0.57 | yes | and outside a disjunction |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | - | - | - | 0.55 | 0.55 | 0.26 | 52 | 0.55 | 0.55 | 0.26 | 50 | - | yes | a rare guard outside a Since with a large left operand: frozen |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | 1.84 | 1.84 | 1.52 | 86 | 0.46 | 0.46 | 0.20 | 23 | 0.45 | 0.45 | 0.19 | 22 | 0.25 | yes | an interval without 0: the left operand restricts the right one, without a guard |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | 1.30 | 1.30 | 0.98 | 15 | 0.42 | 0.42 | 0.16 | 22 | 0.42 | 0.41 | 0.15 | 21 | 0.32 | yes | and its future dual |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 3.00 | 3.00 | 2.85 | 142 | 0.21 | 0.21 | 0.08 | 23 | 0.21 | 0.21 | 0.08 | 22 | 0.07 | yes | below a past window, a frequent guard outside |
| rst-since1-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y))` | 2.41 | 2.41 | 2.07 | 147 | 0.52 | 0.52 | 0.23 | 22 | 0.53 | 0.53 | 0.23 | 22 | 0.22 | yes | and a rare guard outside |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 2.44 | 2.43 | 2.28 | 126 | 0.24 | 0.24 | 0.11 | 22 | 0.23 | 0.23 | 0.10 | 21 | 0.10 | yes | an interval with 0: only distance 0 needs the frequent guard |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 2.20 | 2.20 | 1.86 | 156 | 0.46 | 0.46 | 0.17 | 22 | 0.46 | 0.46 | 0.16 | 21 | 0.21 | yes | and a rare guard outside |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 1.69 | 1.69 | 1.53 | 82 | 0.33 | 0.33 | 0.20 | 25 | 0.32 | 0.32 | 0.19 | 24 | 0.20 | yes | a comparison as the right operand |
| rst-since0-d | base | `D(x,x,y) AND ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] x > 100)` | 0.62 | 0.62 | 0.28 | 26 | 0.47 | 0.46 | 0.17 | 22 | 0.46 | 0.46 | 0.17 | 22 | 0.75 | yes | and directly under a rare guard, where the split gains nothing |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 2.41 | 2.41 | 2.25 | 138 | 0.25 | 0.25 | 0.12 | 22 | 0.25 | 0.25 | 0.12 | 21 | 0.10 | yes | rst-since0-o with Until |
| inf-since | base | `A(x,y) SINCE[0,*) B(x,y)` | 0.48 | 0.48 | 0.16 | 46 | 0.43 | 0.42 | 0.16 | 55 | 0.43 | 0.43 | 0.16 | 54 | 0.90 | yes | unbounded Since |
| inf-sincelb | base | `A(x,y) SINCE[5,*) B(x,y)` | 0.44 | 0.44 | 0.13 | 47 | 0.39 | 0.39 | 0.13 | 54 | 0.39 | 0.39 | 0.13 | 54 | 0.87 | yes | with a lower bound |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | 1.44 | 1.44 | 1.22 | 75 | 1.36 | 1.36 | 1.19 | 82 | 1.41 | 1.41 | 1.23 | 84 | 0.95 | yes | with a negated left operand |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.33 | 0.33 | 0.02 | 13 | 0.28 | 0.28 | 0.02 | 22 | 0.28 | 0.28 | 0.01 | 21 | 0.85 | yes | Prev with an unbounded interval |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | 1.20 | 1.20 | 0.97 | 86 | 1.09 | 1.09 | 0.92 | 93 | 1.10 | 1.10 | 0.93 | 97 | 0.91 | yes | an aggregation over the whole past |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 0.39 | 0.39 | 0.05 | 13 | 0.34 | 0.34 | 0.06 | 22 | 0.33 | 0.33 | 0.05 | 21 | 0.88 | yes | an implication under a guard |
| der-forall | base | `C(x) AND FORALL y. (A(x,y) IMPLIES y < 150)` | 0.32 | 0.32 | 0.10 | 13 | 0.26 | 0.26 | 0.09 | 22 | 0.26 | 0.26 | 0.08 | 21 | 0.81 | yes | a universal quantifier: an anti-join with a filter |
| der-true | base | `A(x,y) AND TRUE` | 0.27 | 0.27 | 0.03 | 13 | 0.21 | 0.21 | 0.04 | 22 | 0.21 | 0.21 | 0.04 | 21 | 0.80 | yes | a trivially true conjunct |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.34 | 0.34 | 0.03 | 13 | 0.29 | 0.29 | 0.03 | 22 | 0.29 | 0.29 | 0.02 | 21 | 0.86 | yes | a trivially false disjunct |
| der-guardhist | base | `C(x) AND HISTORICALLY[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.58 | 0.58 | 0.25 | 14 | 0.53 | 0.53 | 0.25 | 22 | 0.51 | 0.51 | 0.23 | 21 | 0.90 | yes | a guarded past Always |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.60 | 0.60 | 0.27 | 14 | 0.53 | 0.53 | 0.25 | 22 | 0.53 | 0.53 | 0.25 | 22 | 0.89 | yes | a guarded future Always |
| term-mul | base | `A(x,y) AND z = x * y` | 0.31 | 0.31 | 0.08 | 13 | 0.26 | 0.26 | 0.08 | 21 | 0.26 | 0.26 | 0.08 | 20 | 0.83 | yes | multiplication |
| term-mod | base | `A(x,y) AND z = x MOD 7` | 0.31 | 0.31 | 0.08 | 13 | 0.25 | 0.25 | 0.08 | 21 | 0.26 | 0.25 | 0.08 | 20 | 0.82 | yes | remainder |
| term-div | base | `A(x,y) AND z = x / 3` | 0.31 | 0.31 | 0.08 | 13 | 0.26 | 0.26 | 0.08 | 21 | 0.26 | 0.26 | 0.08 | 20 | 0.83 | yes | division |
| term-neg | base | `A(x,y) AND z = -x` | 0.31 | 0.31 | 0.08 | 13 | 0.25 | 0.25 | 0.08 | 21 | 0.25 | 0.25 | 0.07 | 20 | 0.82 | yes | negation |
| term-i2f | base | `A(x,y) AND z = i2f(x)` | 0.39 | 0.39 | 0.16 | 13 | 0.34 | 0.34 | 0.17 | 22 | 0.34 | 0.34 | 0.16 | 21 | 0.87 | yes | to a float |
| term-f2i | base | `A(x,y) AND z = f2i(i2f(x) + 0.5)` | 0.31 | 0.31 | 0.08 | 13 | 0.26 | 0.26 | 0.08 | 21 | 0.26 | 0.26 | 0.08 | 21 | 0.83 | yes | float arithmetic and back |
| term-modfilt | base | `A(x,y) AND x MOD 10 = 0` | 0.25 | 0.25 | 0.02 | 13 | 0.19 | 0.19 | 0.02 | 21 | 0.20 | 0.20 | 0.02 | 20 | 0.77 | yes | a constraint over a term |
| term-chain | base | `A(x,y) AND z = x + y AND w = z * 2 AND w < 300` | 0.36 | 0.36 | 0.13 | 13 | 0.30 | 0.30 | 0.13 | 22 | 0.31 | 0.31 | 0.13 | 21 | 0.84 | yes | assignments feeding assignments and a filter |
| term-tp | base | `A(x,y) AND tp(i)` | 0.31 | 0.31 | 0.08 | 13 | 0.26 | 0.26 | 0.08 | 22 | 0.26 | 0.26 | 0.08 | 21 | 0.82 | yes | the time point as a column |
| term-ts | base | `A(x,y) AND ts(t) AND t MOD 10 = 0` | 0.29 | 0.29 | 0.06 | 13 | 0.24 | 0.23 | 0.06 | 22 | 0.24 | 0.24 | 0.06 | 21 | 0.81 | yes | the timestamp as a column, filtered |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | 1.63 | 1.63 | 1.40 | 15 | 1.54 | 1.54 | 1.36 | 24 | 1.53 | 1.53 | 1.36 | 23 | 0.94 | yes | AVG over a past window |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | 2.33 | 2.32 | 2.09 | 17 | 2.20 | 2.20 | 2.02 | 26 | 2.23 | 2.23 | 2.05 | 25 | 0.95 | yes | MED over a wide one |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 0.68 | 0.68 | 0.37 | 14 | 0.63 | 0.63 | 0.37 | 23 | 0.63 | 0.63 | 0.36 | 22 | 0.92 | yes | over a Since |
| agg-until | base | `r <- SUM y; x (B(x,y) UNTIL[0,5] A(x,y))` | 0.67 | 0.67 | 0.36 | 14 | 0.61 | 0.61 | 0.35 | 23 | 0.62 | 0.62 | 0.36 | 22 | 0.91 | yes | over an Until |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | 1.73 | 1.73 | 1.50 | 15 | 1.66 | 1.66 | 1.49 | 24 | 1.71 | 1.70 | 1.53 | 23 | 0.96 | yes | AVG over a future window |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | 1.29 | 1.29 | 1.06 | 15 | 1.20 | 1.20 | 1.03 | 24 | 1.24 | 1.24 | 1.06 | 24 | 0.93 | yes | MIN over a future window |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | 0.85 | 0.84 | 0.61 | 14 | 0.75 | 0.75 | 0.57 | 23 | 0.77 | 0.77 | 0.59 | 22 | 0.89 | yes | an aggregation of an aggregation |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | 0.48 | 0.48 | 0.25 | 14 | 0.40 | 0.40 | 0.23 | 22 | 0.40 | 0.40 | 0.22 | 21 | 0.84 | yes | over a projected window |
| agg-empty | base | `r <- CNT y ONCE[0,5] (A(x,y) AND x < 0)` | 0.24 | 0.24 | 0.01 | 13 | 0.19 | 0.19 | 0.01 | 21 | 0.19 | 0.19 | 0.01 | 21 | 0.78 | yes | over an always empty table: the default value |
| agg-float | base | `r <- SUM z; x (A(x,y) AND z = i2f(y))` | 0.62 | 0.62 | 0.39 | 14 | 0.56 | 0.56 | 0.38 | 22 | 0.57 | 0.57 | 0.39 | 21 | 0.90 | yes | a sum of floats |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | 0.38 | 0.38 | 0.06 | 14 | 0.32 | 0.32 | 0.06 | 22 | 0.33 | 0.33 | 0.06 | 21 | 0.85 | yes | Trigger |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | 0.41 | 0.41 | 0.09 | 14 | 0.34 | 0.34 | 0.08 | 22 | 0.35 | 0.35 | 0.09 | 21 | 0.84 | yes | with a negated left operand |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | 0.40 | 0.40 | 0.15 | 34 | 0.33 | 0.33 | 0.13 | 41 | 0.33 | 0.33 | 0.14 | 41 | 0.83 | yes | over the unbounded past |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | 0.35 | 0.35 | 0.04 | 14 | 0.30 | 0.30 | 0.04 | 22 | 0.30 | 0.30 | 0.03 | 21 | 0.87 | yes | Release |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | 0.45 | 0.45 | 0.14 | 14 | 0.39 | 0.39 | 0.13 | 22 | 0.39 | 0.39 | 0.13 | 21 | 0.87 | yes | with a negated left operand |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | 0.28 | 0.28 | 0.06 | 13 | 0.23 | 0.23 | 0.06 | 22 | 0.23 | 0.23 | 0.04 | 21 | 0.82 | yes | recursion through the past: reachability along A |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | 0.29 | 0.28 | 0.06 | 13 | 0.23 | 0.23 | 0.06 | 22 | 0.22 | 0.22 | 0.04 | 21 | 0.82 | yes | with a bounded step |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | 0.44 | 0.44 | 0.22 | 14 | 0.40 | 0.40 | 0.23 | 22 | 0.39 | 0.39 | 0.20 | 21 | 0.90 | yes | through a window |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.40 | 0.40 | 0.15 | 13 | 0.35 | 0.35 | 0.15 | 22 | 0.34 | 0.34 | 0.14 | 21 | 0.87 | yes | a state kept until B resets it |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | 2.24 | 2.24 | 2.19 | 26 | 1.89 | 1.89 | 1.84 | 34 | 2.10 | 2.10 | 2.05 | 34 | 0.84 | yes | a binary state; on a short log, its cost grows faster than the log |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | 0.33 | 0.33 | 0.11 | 13 | 0.27 | 0.27 | 0.10 | 22 | 0.27 | 0.27 | 0.10 | 21 | 0.83 | yes | unguarded past Always |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | 0.17 | 0.17 | 0.01 | 13 | 0.11 | 0.11 | 0.01 | 21 | 0.11 | 0.11 | 0.01 | 21 | 0.66 | yes | over a wider window |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | 0.33 | 0.33 | 0.11 | 13 | 0.28 | 0.28 | 0.11 | 22 | 0.28 | 0.27 | 0.10 | 21 | 0.83 | yes | unguarded future Always |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | 0.40 | 0.40 | 0.18 | 13 | 0.31 | 0.31 | 0.14 | 22 | 0.30 | 0.30 | 0.12 | 21 | 0.79 | yes | an equivalence |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | 0.27 | 0.27 | 0.02 | 13 | 0.22 | 0.22 | 0.02 | 22 | 0.22 | 0.22 | 0.02 | 20 | 0.80 | yes | the rewriter's freeze into a trigger |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | 0.29 | 0.29 | 0.04 | 13 | 0.24 | 0.24 | 0.04 | 22 | 0.23 | 0.23 | 0.03 | 21 | 0.81 | yes | and into a release |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 0.27 | 0.27 | 0.22 | 17 | 0.24 | 0.24 | 0.20 | 24 | 0.27 | 0.27 | 0.23 | 24 | 0.87 | yes | unary guard, bounded window of about 2000 A tuples |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | 0.17 | 0.17 | 0.12 | 31 | 0.16 | 0.16 | 0.12 | 40 | 0.16 | 0.16 | 0.12 | 39 | 0.94 | yes | unary guard, unbounded window |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 0.20 | 0.20 | 0.14 | 34 | 0.19 | 0.19 | 0.14 | 40 | 0.20 | 0.20 | 0.15 | 40 | 0.98 | yes | the guard shares the window's second column |
| probe-once-eq | miss | `A(x,y) AND ONCE A(x,y)` | 0.14 | 0.14 | 0.10 | 27 | 0.13 | 0.13 | 0.10 | 35 | 0.13 | 0.13 | 0.10 | 34 | 0.96 | yes | control: the guard binds all of the window's columns |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.21 | 0.21 | 0.15 | 37 | 0.21 | 0.21 | 0.16 | 45 | 0.20 | 0.20 | 0.15 | 43 | 1.01 | yes | unary guard, unbounded SINCE |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.28 | 0.28 | 0.24 | 17 | 0.25 | 0.25 | 0.21 | 25 | 0.29 | 0.29 | 0.25 | 25 | 0.89 | yes | unary guard, bounded future window |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | 0.17 | 0.17 | 0.13 | 31 | 0.16 | 0.16 | 0.12 | 40 | 0.17 | 0.17 | 0.13 | 37 | 0.92 | yes | the window bound by LET |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.03 | 0.02 | 0.02 | 22 | 0.03 | 0.02 | 0.02 | 22 | - | yes | linear transitive closure, a chain of 100 edges: 100 rounds, 5050 pairs |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.08 | 0.08 | 0.07 | 29 | 0.08 | 0.08 | 0.08 | 29 | - | yes | 200 edges |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.35 | 0.35 | 0.34 | 60 | 0.37 | 0.37 | 0.37 | 61 | - | yes | 400 edges, 80200 pairs |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.04 | 24 | 0.04 | 0.04 | 0.04 | 23 | - | yes | a random graph, 300 edges over 200 nodes |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.27 | 0.27 | 0.26 | 47 | 0.29 | 0.29 | 0.28 | 49 | - | yes | the left-recursive mirror, also linear |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 24 | 0.04 | 0.04 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 22 | 0.02 | 0.02 | 0.02 | 22 | - | yes | the closure by squaring, which the preparation evaluates as the linear closure |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.04 | 24 | 0.04 | 0.04 | 0.04 | 23 | - | yes | on the random graph |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.34 | 0.34 | 0.33 | 60 | 0.36 | 0.36 | 0.35 | 62 | - | yes | 400 edges |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 22 | 0.02 | 0.02 | 0.02 | 22 | - | yes | both orders swapped |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 1.02 | 1.02 | 0.90 | 114 | 1.06 | 1.05 | 0.94 | 119 | - | yes | a chain of 100 edges beside 100 000 disjoint ones: the linear closure's 100 rounds each scan the large base relation |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error | - | - | - | 2.38 | 2.38 | 2.37 | 300 | 2.53 | 2.53 | 2.52 | 319 | - | yes | control: not a composition, stays naive |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error | - | - | - | 1.64 | 1.63 | 1.63 | 231 | 1.73 | 1.73 | 1.72 | 210 | - | yes | control: three factors, stays naive |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.34 | 0.34 | 0.33 | 56 | 0.36 | 0.36 | 0.35 | 56 | - | yes | a constant query: the whole closure is computed, then filtered |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.04 | 0.04 | 0.04 | 24 | 0.04 | 0.04 | 0.04 | 23 | - | yes | on the random graph |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.01 | 0.01 | 0.00 | 21 | 0.01 | 0.01 | 0.00 | 19 | - | yes | control: 3 edges per time point, the closure of each time point's own edges |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error | - | - | - | 0.65 | 0.65 | 0.64 | 40 | 0.66 | 0.66 | 0.66 | 38 | - | yes | reachability over all edges so far (600 by the end, over 600 nodes), recomputed at every time point |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error | - | - | - | 0.67 | 0.67 | 0.66 | 37 | 0.67 | 0.67 | 0.67 | 34 | - | yes | the same by squaring |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 23 | 0.04 | 0.04 | 0.03 | 22 | - | yes | single-source reachability on a chain of 4000 edges: 4000 rounds, each a one-tuple delta against the edge relation |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 23 | 0.04 | 0.04 | 0.03 | 23 | - | yes | the mirror: the edge relation is the first operand of the join |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error | - | - | - | 0.20 | 0.20 | 0.20 | 24 | 0.28 | 0.27 | 0.27 | 23 | - | yes | single-source reachability over a chain that grows by one edge per time point: the window is joined in every round |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error | - | - | - | 0.19 | 0.19 | 0.19 | 24 | 0.26 | 0.26 | 0.26 | 23 | - | yes | the same with the window bound by an outer LET |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | 3.01 | 3.01 | 2.78 | 17 | 1.25 | 1.25 | 1.07 | 23 | 1.33 | 1.32 | 1.15 | 22 | 0.42 | yes | the filter runs on each new A table, not on the window at every time point |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | 1.36 | 1.36 | 1.13 | 15 | 1.23 | 1.23 | 1.05 | 23 | 1.31 | 1.30 | 1.13 | 22 | 0.91 | yes | control: the comparison written inside by hand |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | 0.93 | 0.93 | 0.62 | 17 | 0.60 | 0.60 | 0.34 | 24 | 0.60 | 0.60 | 0.33 | 23 | 0.64 | yes | in a multiway conjunction |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 0.49 | 0.49 | 0.27 | 14 | 0.32 | 0.32 | 0.15 | 22 | 0.31 | 0.31 | 0.13 | 21 | 0.64 | yes | a unary left operand, a constant bound |
| cstr-until20 | base | `(C(x) UNTIL[0,20] A(x,y)) AND y < x` | 0.45 | 0.45 | 0.23 | 14 | 0.30 | 0.30 | 0.13 | 23 | 0.31 | 0.31 | 0.13 | 21 | 0.67 | yes | the future: filtered before it enters the Until's tables |
| cstr-burst-u5 | burst | `(A(x,y) UNTIL[0,5] B(x,y)) AND x < y` | 0.52 | 0.52 | 0.20 | 20 | 0.39 | 0.39 | 0.13 | 25 | 0.39 | 0.39 | 0.13 | 24 | 0.75 | yes | Until over many time points per timestamp |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.45 | 1.45 | 1.22 | 17 | 0.20 | 0.20 | 0.03 | 22 | 0.20 | 0.20 | 0.02 | 21 | 0.14 | yes | the constant instantiates A: the window holds only A(5,y) |
| ceq-once50-in | base | `ONCE[0,50] (A(x,y) AND x = 5)` | 0.26 | 0.26 | 0.03 | 13 | 0.20 | 0.20 | 0.02 | 22 | 0.19 | 0.19 | 0.02 | 21 | 0.77 | yes | control: the equality written inside by hand |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 0.44 | 0.44 | 0.27 | 14 | 0.13 | 0.13 | 0.01 | 21 | 0.13 | 0.13 | 0.01 | 20 | 0.29 | yes | two equalities instantiate one predicate |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 0.47 | 0.47 | 0.25 | 14 | 0.20 | 0.20 | 0.03 | 22 | 0.20 | 0.20 | 0.02 | 21 | 0.42 | yes | into the right operand of a Since |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 0.57 | 0.57 | 0.34 | 14 | 0.19 | 0.19 | 0.01 | 22 | 0.19 | 0.19 | 0.01 | 21 | 0.33 | yes | the future: instantiated before it enters the window |
| ceq-join | base | `A(x,y) AND B(y,z) AND x = 5` | 0.39 | 0.39 | 0.07 | 13 | 0.26 | 0.26 | 0.00 | 22 | 0.26 | 0.26 | -0.01 | 21 | 0.68 | yes | in a multiway conjunction, into the predicate binding x |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.69 | 1.69 | 1.46 | 17 | 0.20 | 0.20 | 0.03 | 22 | 0.20 | 0.20 | 0.02 | 21 | 0.12 | yes | an equality of two variables filters like x < y |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.16 | 1.16 | 1.14 | 25 | 0.09 | 0.09 | 0.07 | 31 | 1.14 | 1.14 | 1.12 | 33 | 0.08 | yes | the window itself: 10 of its 10000 tuples change per time point, 2 events probe it |
| state-flat-f | fast | `(ONCE[0,4] A(x,y)) AND B(y,z)` | 0.53 | 0.53 | 0.36 | 17 | 0.50 | 0.50 | 0.35 | 26 | 0.52 | 0.52 | 0.37 | 25 | 0.93 | yes | a fifth of 1500 tuples changes, 300 events probe |
| state-flat-m | mid | `(ONCE[0,39] A(x,y)) AND B(y,z)` | 0.48 | 0.48 | 0.43 | 20 | 0.39 | 0.39 | 0.34 | 29 | 0.48 | 0.48 | 0.44 | 28 | 0.81 | yes | in between: 100 of 4000 tuples change, 5 events probe |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 2.09 | 2.09 | 2.07 | 25 | 0.13 | 0.13 | 0.11 | 33 | 2.06 | 2.05 | 2.03 | 33 | 0.06 | yes | a LET whose two uses probe different columns |
| state-fraud-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.67 | 0.67 | 0.50 | 18 | 0.62 | 0.62 | 0.47 | 27 | 0.67 | 0.67 | 0.52 | 26 | 0.92 | yes | the same, changing fast |
| state-fraud-m | mid | `LET r(x,y) = ONCE[0,39] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.73 | 0.72 | 0.68 | 20 | 0.52 | 0.52 | 0.48 | 28 | 0.72 | 0.72 | 0.68 | 28 | 0.72 | yes | the same, in between |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | 1.11 | 1.11 | 1.09 | 37 | 0.13 | 0.13 | 0.11 | 36 | 1.08 | 1.08 | 1.06 | 45 | 0.11 | yes | a future window |
| state-since | slow | `((NOT C(x)) SINCE[0,1000] A(x,y)) AND B(y,z)` | 1.20 | 1.20 | 1.19 | 29 | 0.12 | 0.12 | 0.10 | 33 | 1.15 | 1.15 | 1.13 | 37 | 0.10 | yes | a window with removals by the left operand |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | 1.20 | 1.20 | 1.18 | 25 | 0.10 | 0.10 | 0.09 | 30 | 1.19 | 1.19 | 1.17 | 33 | 0.09 | yes | a union of the window with a few events |
| state-or-f | fast | `((ONCE[0,4] A(x,y)) OR A(y,x)) AND B(y,z)` | 0.64 | 0.64 | 0.46 | 18 | 0.60 | 0.60 | 0.45 | 27 | 0.63 | 0.63 | 0.48 | 26 | 0.94 | yes | the same, changing fast |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.17 | 1.17 | 1.15 | 25 | 0.09 | 0.09 | 0.07 | 31 | 1.12 | 1.12 | 1.10 | 33 | 0.08 | yes | the window of the previous time point |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.97 | 1.97 | 1.95 | 26 | 0.10 | 0.10 | 0.08 | 32 | 2.06 | 2.04 | 2.02 | 38 | 0.05 | yes | a comparison between the LET and the join |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | 1.06 | 1.06 | 1.04 | 25 | 0.09 | 0.09 | 0.07 | 31 | 1.03 | 1.03 | 1.02 | 33 | 0.09 | yes | a LET that permutes the window's columns |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 2.02 | 2.02 | 2.00 | 19 | 0.15 | 0.15 | 0.13 | 31 | 2.25 | 2.25 | 2.24 | 31 | 0.07 | yes | a use that permutes the LET's parameters: the bound variable is the first column |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 0.74 | 0.73 | 0.56 | 18 | 0.68 | 0.68 | 0.53 | 28 | 0.69 | 0.69 | 0.54 | 26 | 0.92 | yes | the same, changing fast |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | 1.53 | 1.53 | 1.52 | 17 | 0.18 | 0.18 | 0.16 | 30 | 1.65 | 1.65 | 1.64 | 29 | 0.12 | yes | uses in both orders |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.72 | 2.71 | 2.69 | 30 | 0.11 | 0.11 | 0.09 | 31 | 2.86 | 2.84 | 2.83 | 44 | 0.04 | yes | an anti-join that removes few tuples, in the LET's body |
| state-neg-f | fast | `LET r(x,y) = (ONCE[0,4] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 0.63 | 0.63 | 0.46 | 19 | 0.58 | 0.58 | 0.42 | 27 | 0.63 | 0.63 | 0.47 | 26 | 0.91 | yes | the same, changing fast |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 2.91 | 2.91 | 2.89 | 31 | 0.11 | 0.11 | 0.09 | 31 | 2.98 | 2.98 | 2.96 | 45 | 0.04 | yes | an anti-join with a small window |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | 1.15 | 1.15 | 1.13 | 24 | 0.09 | 0.09 | 0.07 | 31 | 1.13 | 1.13 | 1.11 | 33 | 0.08 | yes | the anti-join in the same conjunction as the join |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | 1.45 | 1.45 | 1.43 | 28 | 0.69 | 0.69 | 0.67 | 39 | 1.45 | 1.45 | 1.43 | 35 | 0.48 | yes | nested joins: two large windows in the LET's body |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | 1.50 | 1.50 | 1.48 | 18 | 0.97 | 0.97 | 0.95 | 28 | 1.48 | 1.48 | 1.47 | 26 | 0.65 | yes | two large windows joined: both sides are the result's size |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | 0.93 | 0.93 | 0.81 | 19 | 0.89 | 0.89 | 0.79 | 27 | 0.93 | 0.92 | 0.83 | 27 | 0.96 | yes | the same, changing fast |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 3.50 | 3.50 | 3.48 | 21 | 0.21 | 0.20 | 0.19 | 34 | 3.51 | 3.51 | 3.49 | 29 | 0.06 | yes | two large windows and a few events |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | 0.69 | 0.69 | 0.68 | 18 | 0.60 | 0.60 | 0.59 | 32 | 0.71 | 0.71 | 0.70 | 25 | 0.87 | yes | a triangle over windows: the closing step probes two of them |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.73 | 2.73 | 2.71 | 34 | 0.09 | 0.09 | 0.07 | 31 | 2.66 | 2.66 | 2.65 | 45 | 0.03 | yes | a state kept by a recursive definition |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | 2.57 | 2.57 | 2.52 | 61 | 0.26 | 0.26 | 0.22 | 51 | 2.54 | 2.54 | 2.50 | 75 | 0.10 | yes | the same with 100 insertions per time point |
| state-alt | alt | `(ONCE[0,49] A(x,y)) AND B(y,z)` | 1.20 | 1.20 | 1.11 | 30 | 1.02 | 1.02 | 0.94 | 38 | 1.17 | 1.17 | 1.08 | 37 | 0.85 | yes | 400 tuples enter at every second time point, none at the others |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.47 | 0.47 | 0.39 | 29 | 0.49 | 0.49 | 0.42 | 38 | 0.47 | 0.47 | 0.39 | 36 | 1.06 | yes | the same with two uses and no event that probes them: an index is a pure loss |
| state-jitter | jitter | `LET r(x,y) = ONCE[0,33] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.69 | 0.69 | 0.63 | 15 | 0.48 | 0.48 | 0.42 | 24 | 0.69 | 0.68 | 0.62 | 23 | 0.70 | yes | the change varies around the rate at which an index pays |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | 0.97 | 0.96 | 0.67 | 116 | 0.93 | 0.93 | 0.68 | 116 | 0.95 | 0.95 | 0.69 | 115 | 0.97 | yes | 300 tuples per time point that are nearly all in the window already |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | 0.82 | 0.82 | 0.54 | 103 | 0.81 | 0.81 | 0.56 | 121 | 0.84 | 0.83 | 0.57 | 120 | 0.98 | yes | the same, selected by an event |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.05 | 3.05 | 3.03 | 19 | 0.16 | 0.16 | 0.15 | 32 | 3.36 | 3.36 | 3.34 | 32 | 0.05 | yes | the first column of a window: 10 of 3000 tuples change |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.12 | 3.12 | 3.10 | 19 | 0.16 | 0.16 | 0.15 | 32 | 3.49 | 3.49 | 3.47 | 32 | 0.05 | yes | the same, negated |
| state-notex-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 0.83 | 0.83 | 0.66 | 18 | 0.81 | 0.81 | 0.66 | 27 | 0.80 | 0.80 | 0.64 | 25 | 0.97 | yes | the same, changing fast |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.76 | 2.76 | 2.74 | 18 | 0.17 | 0.17 | 0.15 | 33 | 3.12 | 3.12 | 3.10 | 31 | 0.06 | yes | the first column of the tuples that satisfy a comparison: a derived table of a derived table |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 2.02 | 2.02 | 2.00 | 20 | 0.15 | 0.15 | 0.13 | 31 | 2.32 | 2.32 | 2.30 | 34 | 0.07 | yes | an assignment between the LET and the join |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 3.28 | 3.27 | 3.26 | 28 | 0.16 | 0.16 | 0.14 | 39 | 3.13 | 3.13 | 3.12 | 39 | 0.05 | yes | the union of two large windows, which the joins only look into |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | 3.62 | 3.62 | 3.60 | 30 | 0.17 | 0.17 | 0.15 | 38 | 3.65 | 3.64 | 3.63 | 45 | 0.05 | yes | the same for the anti-join of two large windows |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | 2.80 | 2.80 | 2.78 | 19 | 0.16 | 0.16 | 0.15 | 31 | 3.00 | 3.00 | 2.98 | 31 | 0.06 | yes | nested LETs with unions of large selections |
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | 3.35 | 3.35 | 3.33 | 18 | 3.51 | 3.51 | 3.49 | 33 | 3.72 | 3.71 | 3.70 | 31 | 1.05 | yes | the union of two windows that an aggregation reads as a whole and a join looks into |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | - | - | - | 0.14 | 0.14 | 0.12 | 39 | timeout | - | - | - | - | yes | derived tables and no event that probes them |

## verimon against verimon/prev

| | verimon/prev | verimon |
|---|---|---|
| ok | 398 | 399 |
| timeout | 1 | 0 |
| refused | 0 | 0 |
| unmonitorable | 0 | 0 |
| error | 0 | 0 |

Over the 398 formulas both finish: geometric mean of verimon/verimon/prev = **0.87**, median 1.01, 110 where verimon is faster, 363 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/prev = **0.87**, median 1.01.
Peak RSS: geometric mean of verimon/verimon/prev = **1.02**, median 1.03, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: none

### By family

| family | n | both ok | geomean verimon/verimon/prev | min | max | CPU | RSS | verimon/prev timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 1.02 | 1.00 | 1.05 | 1.02 | 1.03 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 1.01 | 0.99 | 1.02 | 1.00 | 1.03 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.94 | 0.81 | 1.03 | 0.94 | 1.01 | 0 | 0 | 0 |
| andnot | 8 | 8 | 1.00 | 0.97 | 1.02 | 1.00 | 1.03 | 0 | 0 | 0 |
| rel | 8 | 8 | 1.01 | 0.99 | 1.03 | 1.01 | 1.03 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 1.02 | 0.99 | 1.05 | 1.02 | 1.03 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 1.02 | 0.98 | 1.05 | 1.02 | 1.03 | 0 | 0 | 0 |
| once | 16 | 16 | 1.02 | 0.98 | 1.05 | 1.02 | 1.01 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 1.03 | 1.00 | 1.05 | 1.03 | 1.02 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 1.02 | 1.01 | 1.03 | 1.02 | 1.02 | 0 | 0 | 0 |
| since | 13 | 13 | 1.02 | 0.98 | 1.05 | 1.02 | 1.02 | 0 | 0 | 0 |
| eventually | 8 | 8 | 1.02 | 1.00 | 1.03 | 1.02 | 1.02 | 0 | 0 | 0 |
| until | 6 | 6 | 1.02 | 0.99 | 1.04 | 1.02 | 1.03 | 0 | 0 | 0 |
| burst | 9 | 9 | 1.02 | 0.97 | 1.05 | 1.02 | 1.04 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.96 | 0.55 | 1.04 | 0.96 | 1.02 | 0 | 0 | 0 |
| agg | 8 | 8 | 1.01 | 0.99 | 1.04 | 1.01 | 1.03 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 1.01 | 0.97 | 1.05 | 1.01 | 1.02 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 1.02 | 1.00 | 1.05 | 1.02 | 1.03 | 0 | 0 | 0 |
| let | 4 | 4 | 1.02 | 1.01 | 1.03 | 1.02 | 1.03 | 0 | 0 | 0 |
| wide | 8 | 8 | 1.02 | 1.00 | 1.04 | 1.02 | 1.03 | 0 | 0 | 0 |
| long | 12 | 12 | 1.03 | 0.99 | 1.13 | 1.03 | 1.02 | 0 | 0 | 0 |
| policy | 10 | 10 | 1.02 | 0.96 | 1.03 | 1.01 | 1.02 | 0 | 0 | 0 |
| match | 11 | 11 | 1.02 | 0.98 | 1.04 | 1.02 | 1.03 | 0 | 0 | 0 |
| andtrigger | 6 | 6 | 1.01 | 0.99 | 1.04 | 1.01 | 1.03 | 0 | 0 | 0 |
| andrelease | 8 | 8 | 1.01 | 0.99 | 1.04 | 1.01 | 1.03 | 0 | 0 | 0 |
| frz | 30 | 30 | 1.01 | 0.74 | 1.09 | 1.01 | 1.03 | 0 | 0 | 0 |
| frz_rw | 11 | 11 | 1.01 | 0.99 | 1.03 | 1.01 | 1.03 | 0 | 0 | 0 |
| restrict | 9 | 9 | 1.02 | 1.00 | 1.04 | 1.02 | 1.03 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 1.02 | 1.01 | 1.04 | 1.02 | 1.01 | 0 | 0 | 0 |
| derived | 6 | 6 | 1.01 | 0.99 | 1.03 | 1.01 | 1.02 | 0 | 0 | 0 |
| terms | 10 | 10 | 1.01 | 0.98 | 1.04 | 1.01 | 1.02 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 1.01 | 1.00 | 1.03 | 1.01 | 1.02 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 1.02 | 0.99 | 1.07 | 1.02 | 1.02 | 0 | 0 | 0 |
| probe | 7 | 7 | 1.01 | 0.98 | 1.05 | 1.01 | 1.01 | 0 | 0 | 0 |
| letrec | 22 | 22 | 0.94 | 0.68 | 1.06 | 0.94 | 1.02 | 0 | 0 | 0 |
| cstr | 6 | 6 | 1.00 | 0.97 | 1.02 | 1.00 | 1.03 | 0 | 0 | 0 |
| ceq | 7 | 7 | 1.02 | 1.00 | 1.04 | 1.02 | 1.02 | 0 | 0 | 0 |
| state | 42 | 41 | 0.25 | 0.05 | 1.10 | 0.25 | 0.97 | 1 | 0 | 0 |

### Where verimon is slowest relative to verimon/prev

| name | log | formula | verimon/prev s | verimon s | ratio |
|---|---|---|---|---|---|
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 0.39 | 0.45 | 1.13 |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.45 | 0.49 | 1.10 |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 1.09 |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.14 | 0.15 | 1.07 |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.02 | 0.03 | 1.07 |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.33 | 0.35 | 1.07 |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | 0.07 | 0.07 | 1.06 |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | 0.30 | 0.31 | 1.06 |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | 0.07 | 0.07 | 1.06 |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.29 | 0.31 | 1.05 |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.25 | 0.26 | 1.05 |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 0.56 | 0.59 | 1.05 |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | 0.79 | 0.83 | 1.05 |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | 0.36 | 0.38 | 1.05 |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.04 | 0.04 | 1.05 |

### Where verimon is fastest relative to verimon/prev

| name | log | formula | verimon/prev s | verimon s | ratio |
|---|---|---|---|---|---|
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 1.92 | 0.09 | 0.05 |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | 3.26 | 0.15 | 0.05 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 2.21 | 0.11 | 0.05 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.42 | 0.17 | 0.05 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.37 | 0.16 | 0.05 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 1.97 | 0.10 | 0.05 |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.97 | 0.17 | 0.06 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.58 | 0.09 | 0.06 |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | 2.28 | 0.15 | 0.06 |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 2.05 | 0.14 | 0.07 |

### Timeouts, refusals and errors

| name | log | formula | verimon/prev | verimon |
|---|---|---|---|---|
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.14 s |

### All formulas against verimon/prev

The best of the repetitions of the runs that have both; ratio is that of the CPU times.

| name | verimon/prev s | CPU s | MB | verimon s | CPU s | MB | ratio | agree |
|---|---|---|---|---|---|---|---|---|
| join-both | 0.25 | 0.245 | 21 | 0.26 | 0.257 | 22 | 1.05 | yes |
| join-one | 0.32 | 0.320 | 21 | 0.33 | 0.333 | 22 | 1.04 | yes |
| join-swap | 0.31 | 0.311 | 21 | 0.32 | 0.319 | 22 | 1.02 | yes |
| join-first | 0.36 | 0.363 | 21 | 0.37 | 0.366 | 22 | 1.01 | yes |
| join-chain3 | 0.30 | 0.303 | 21 | 0.31 | 0.305 | 22 | 1.01 | yes |
| join-chain4 | 0.37 | 0.368 | 21 | 0.37 | 0.369 | 22 | 1.00 | yes |
| join-ternary | 0.22 | 0.224 | 21 | 0.23 | 0.227 | 22 | 1.01 | yes |
| join-self3 | 0.14 | 0.137 | 20 | 0.14 | 0.139 | 21 | 1.02 | yes |
| join-star | 0.27 | 0.269 | 21 | 0.28 | 0.280 | 22 | 1.04 | yes |
| join-rate10 | 0.08 | 0.084 | 20 | 0.08 | 0.084 | 21 | 1.00 | yes |
| join-rate40 | 0.32 | 0.315 | 21 | 0.32 | 0.317 | 22 | 1.00 | yes |
| join-rate80 | 0.67 | 0.673 | 21 | 0.69 | 0.685 | 22 | 1.02 | yes |
| join-dom50 | 0.34 | 0.344 | 21 | 0.35 | 0.347 | 22 | 1.01 | yes |
| join-dom1000 | 0.29 | 0.289 | 21 | 0.29 | 0.285 | 22 | 0.99 | yes |
| tri-base | 0.43 | 0.429 | 21 | 0.35 | 0.348 | 22 | 0.81 | yes |
| tri-dom50 | 0.44 | 0.437 | 21 | 0.37 | 0.372 | 22 | 0.85 | yes |
| tri-uni | 0.14 | 0.137 | 28 | 0.14 | 0.135 | 27 | 0.99 | yes |
| tri-skew | 0.26 | 0.260 | 30 | 0.25 | 0.251 | 29 | 0.97 | yes |
| cyc4-dom50 | 0.50 | 0.502 | 21 | 0.46 | 0.458 | 22 | 0.91 | yes |
| cyc4-uni | 0.55 | 0.545 | 32 | 0.53 | 0.530 | 32 | 0.97 | yes |
| order-cross | 0.05 | 0.052 | 21 | 0.05 | 0.054 | 21 | 1.03 | yes |
| order-window | 0.10 | 0.096 | 23 | 0.10 | 0.098 | 24 | 1.02 | yes |
| andnot-both | 0.29 | 0.287 | 21 | 0.28 | 0.285 | 22 | 0.99 | yes |
| andnot-one | 0.22 | 0.224 | 21 | 0.23 | 0.227 | 22 | 1.01 | yes |
| andnot-swap | 0.33 | 0.327 | 22 | 0.32 | 0.316 | 22 | 0.97 | yes |
| andnot-exists | 0.35 | 0.353 | 21 | 0.36 | 0.356 | 22 | 1.01 | yes |
| andnot-wide | 0.20 | 0.202 | 21 | 0.20 | 0.202 | 22 | 1.00 | yes |
| andnot-chain | 0.35 | 0.347 | 21 | 0.35 | 0.354 | 22 | 1.02 | yes |
| andnot-dom50 | 0.29 | 0.286 | 21 | 0.29 | 0.288 | 22 | 1.01 | yes |
| andnot-dom1000 | 0.29 | 0.289 | 22 | 0.30 | 0.296 | 22 | 1.02 | yes |
| rel-lt | 0.19 | 0.192 | 21 | 0.20 | 0.197 | 21 | 1.02 | yes |
| rel-eq | 0.17 | 0.172 | 21 | 0.17 | 0.174 | 21 | 1.01 | yes |
| rel-const | 0.17 | 0.172 | 21 | 0.18 | 0.177 | 21 | 1.03 | yes |
| rel-notlt | 0.20 | 0.198 | 21 | 0.20 | 0.200 | 21 | 1.01 | yes |
| rel-assign | 0.24 | 0.242 | 21 | 0.24 | 0.243 | 21 | 1.00 | yes |
| rel-assign2 | 0.32 | 0.315 | 21 | 0.32 | 0.319 | 22 | 1.01 | yes |
| rel-joinlt | 0.31 | 0.313 | 21 | 0.31 | 0.314 | 22 | 1.00 | yes |
| rel-two | 0.19 | 0.188 | 21 | 0.19 | 0.187 | 21 | 0.99 | yes |
| or-plain | 0.32 | 0.317 | 21 | 0.33 | 0.328 | 22 | 1.03 | yes |
| or-filtered | 0.29 | 0.292 | 21 | 0.31 | 0.308 | 22 | 1.05 | yes |
| exists-one | 0.24 | 0.237 | 21 | 0.24 | 0.237 | 21 | 1.00 | yes |
| exists-join | 0.29 | 0.287 | 21 | 0.29 | 0.290 | 22 | 1.01 | yes |
| exists-guard | 0.30 | 0.300 | 21 | 0.31 | 0.311 | 22 | 1.03 | yes |
| exists-wide | 0.21 | 0.213 | 21 | 0.21 | 0.211 | 22 | 0.99 | yes |
| prev-unary | 0.11 | 0.112 | 20 | 0.11 | 0.110 | 20 | 0.98 | yes |
| next-unary | 0.11 | 0.108 | 20 | 0.11 | 0.106 | 20 | 0.98 | yes |
| prev-join | 0.25 | 0.250 | 21 | 0.26 | 0.263 | 22 | 1.05 | yes |
| next-join | 0.25 | 0.251 | 21 | 0.26 | 0.261 | 22 | 1.04 | yes |
| prev-first | 0.22 | 0.221 | 21 | 0.22 | 0.219 | 22 | 0.99 | yes |
| prev-join3 | 0.27 | 0.273 | 21 | 0.28 | 0.281 | 22 | 1.03 | yes |
| prev-burst | 0.25 | 0.246 | 21 | 0.26 | 0.257 | 22 | 1.04 | yes |
| next-burst | 0.26 | 0.263 | 21 | 0.27 | 0.274 | 22 | 1.04 | yes |
| once-raw0 | 0.13 | 0.130 | 20 | 0.13 | 0.134 | 20 | 1.04 | yes |
| once-raw5 | 0.18 | 0.179 | 21 | 0.18 | 0.181 | 21 | 1.02 | yes |
| once-raw20 | 0.22 | 0.221 | 21 | 0.23 | 0.225 | 22 | 1.02 | yes |
| once-g1 | 0.46 | 0.463 | 21 | 0.45 | 0.453 | 22 | 0.98 | yes |
| once-g5 | 0.51 | 0.509 | 22 | 0.52 | 0.517 | 23 | 1.01 | yes |
| once-g50 | 0.84 | 0.837 | 24 | 0.83 | 0.833 | 25 | 0.99 | yes |
| once-g500 | 1.44 | 1.444 | 43 | 1.50 | 1.503 | 43 | 1.04 | yes |
| once-g2000 | 1.17 | 1.168 | 93 | 1.19 | 1.187 | 94 | 1.02 | yes |
| once-first5 | 0.47 | 0.469 | 22 | 0.47 | 0.474 | 22 | 1.01 | yes |
| once-first50 | 0.72 | 0.721 | 25 | 0.74 | 0.738 | 25 | 1.02 | yes |
| once-first500 | 1.25 | 1.252 | 45 | 1.27 | 1.266 | 44 | 1.01 | yes |
| once-lb5 | 0.79 | 0.786 | 23 | 0.83 | 0.828 | 24 | 1.05 | yes |
| once-lb500 | 0.73 | 0.726 | 34 | 0.75 | 0.747 | 35 | 1.03 | yes |
| once-inf | 0.87 | 0.874 | 93 | 0.88 | 0.884 | 93 | 1.01 | yes |
| once-infnot | 0.69 | 0.689 | 93 | 0.70 | 0.704 | 89 | 1.02 | yes |
| once-half | 0.78 | 0.780 | 25 | 0.79 | 0.789 | 25 | 1.01 | yes |
| onceex-5 | 0.38 | 0.378 | 22 | 0.39 | 0.389 | 22 | 1.03 | yes |
| onceex-20 | 0.36 | 0.362 | 22 | 0.38 | 0.380 | 23 | 1.05 | yes |
| onceex-50 | 0.38 | 0.384 | 22 | 0.39 | 0.390 | 23 | 1.02 | yes |
| onceex-not5 | 0.41 | 0.411 | 22 | 0.43 | 0.429 | 22 | 1.04 | yes |
| onceex-not50 | 0.39 | 0.390 | 23 | 0.39 | 0.389 | 23 | 1.00 | yes |
| once-rate10 | 0.15 | 0.154 | 22 | 0.16 | 0.159 | 22 | 1.03 | yes |
| once-rate80 | 1.50 | 1.498 | 25 | 1.54 | 1.541 | 25 | 1.03 | yes |
| once-dom50 | 0.63 | 0.628 | 23 | 0.64 | 0.637 | 24 | 1.01 | yes |
| once-dom1000 | 0.59 | 0.589 | 23 | 0.59 | 0.594 | 24 | 1.01 | yes |
| since-bb5 | 0.36 | 0.360 | 22 | 0.37 | 0.368 | 22 | 1.02 | yes |
| since-bb50 | 0.39 | 0.391 | 23 | 0.41 | 0.405 | 24 | 1.04 | yes |
| since-bb500 | 0.41 | 0.408 | 33 | 0.41 | 0.405 | 34 | 0.99 | yes |
| since-u5 | 0.42 | 0.418 | 22 | 0.43 | 0.432 | 22 | 1.03 | yes |
| since-u50 | 0.44 | 0.438 | 23 | 0.46 | 0.459 | 24 | 1.05 | yes |
| since-u500 | 0.45 | 0.452 | 33 | 0.46 | 0.456 | 34 | 1.01 | yes |
| since-nu5 | 0.72 | 0.713 | 23 | 0.72 | 0.718 | 23 | 1.01 | yes |
| since-nu50 | 0.80 | 0.799 | 24 | 0.81 | 0.807 | 25 | 1.01 | yes |
| since-nu500 | 0.82 | 0.817 | 34 | 0.84 | 0.836 | 35 | 1.02 | yes |
| since-nb5 | 0.64 | 0.640 | 22 | 0.65 | 0.650 | 23 | 1.02 | yes |
| since-nb20 | 1.00 | 1.000 | 23 | 1.02 | 1.023 | 24 | 1.02 | yes |
| since-lb | 0.46 | 0.462 | 36 | 0.45 | 0.455 | 36 | 0.98 | yes |
| since-inf | 0.35 | 0.346 | 54 | 0.35 | 0.347 | 55 | 1.00 | yes |
| ev-g1 | 0.42 | 0.424 | 21 | 0.43 | 0.426 | 22 | 1.01 | yes |
| ev-g20 | 0.69 | 0.687 | 24 | 0.71 | 0.705 | 25 | 1.03 | yes |
| ev-g500 | 1.48 | 1.481 | 55 | 1.49 | 1.485 | 56 | 1.00 | yes |
| ev-n1 | 0.46 | 0.460 | 22 | 0.48 | 0.475 | 22 | 1.03 | yes |
| ev-n20 | 0.74 | 0.738 | 24 | 0.75 | 0.750 | 25 | 1.02 | yes |
| ev-n500 | 1.48 | 1.480 | 55 | 1.52 | 1.520 | 56 | 1.03 | yes |
| ev-raw5 | 0.16 | 0.158 | 21 | 0.16 | 0.163 | 21 | 1.03 | yes |
| ev-exists20 | 0.38 | 0.377 | 22 | 0.38 | 0.376 | 23 | 1.00 | yes |
| until-bb5 | 0.37 | 0.372 | 21 | 0.39 | 0.385 | 23 | 1.04 | yes |
| until-bb50 | 0.42 | 0.415 | 24 | 0.43 | 0.425 | 24 | 1.02 | yes |
| until-bb500 | 0.41 | 0.410 | 38 | 0.41 | 0.407 | 38 | 0.99 | yes |
| until-u5 | 0.38 | 0.381 | 22 | 0.38 | 0.383 | 23 | 1.01 | yes |
| until-u50 | 0.43 | 0.433 | 25 | 0.44 | 0.437 | 25 | 1.01 | yes |
| until-nu20 | 0.81 | 0.808 | 24 | 0.83 | 0.829 | 25 | 1.03 | yes |
| burst-n0 | 0.66 | 0.662 | 26 | 0.69 | 0.693 | 26 | 1.05 | yes |
| burst-n2 | 0.93 | 0.930 | 29 | 0.95 | 0.949 | 33 | 1.02 | yes |
| burst-n10 | 1.31 | 1.313 | 47 | 1.28 | 1.275 | 52 | 0.97 | yes |
| burst-p2 | 0.27 | 0.265 | 25 | 0.26 | 0.262 | 25 | 0.99 | yes |
| burst-u1 | 0.40 | 0.398 | 24 | 0.40 | 0.403 | 25 | 1.01 | yes |
| burst-u5 | 0.39 | 0.394 | 29 | 0.40 | 0.404 | 29 | 1.02 | yes |
| burst-uu5 | 0.42 | 0.420 | 33 | 0.44 | 0.438 | 34 | 1.04 | yes |
| burst-once5 | 1.08 | 1.079 | 32 | 1.13 | 1.127 | 33 | 1.04 | yes |
| burst-p3 | 0.42 | 0.423 | 32 | 0.42 | 0.420 | 32 | 0.99 | yes |
| nest-oo5 | 0.49 | 0.493 | 22 | 0.51 | 0.512 | 22 | 1.04 | yes |
| nest-oo20 | 1.19 | 1.188 | 23 | 1.22 | 1.216 | 24 | 1.02 | yes |
| nest-oo50 | 2.00 | 1.997 | 24 | 2.05 | 2.047 | 25 | 1.03 | yes |
| nest-oo500 | 0.69 | 0.690 | 23 | 0.38 | 0.381 | 24 | 0.55 | yes |
| nest-eo | 1.22 | 1.219 | 23 | 1.25 | 1.245 | 24 | 1.02 | yes |
| nest-oe | 1.23 | 1.232 | 25 | 1.26 | 1.264 | 25 | 1.03 | yes |
| nest-so | 1.09 | 1.088 | 24 | 1.11 | 1.112 | 25 | 1.02 | yes |
| nest-notso | 0.57 | 0.571 | 23 | 0.58 | 0.580 | 23 | 1.02 | yes |
| nest-notsince | 0.54 | 0.541 | 23 | 0.54 | 0.544 | 23 | 1.01 | yes |
| nest-notuntil | 0.53 | 0.532 | 23 | 0.53 | 0.532 | 24 | 1.00 | yes |
| nest-pastfut | 1.23 | 1.231 | 28 | 1.22 | 1.216 | 28 | 0.99 | yes |
| agg-cnt | 0.28 | 0.282 | 21 | 0.28 | 0.283 | 22 | 1.00 | yes |
| agg-sum | 0.29 | 0.289 | 21 | 0.29 | 0.291 | 22 | 1.01 | yes |
| agg-min | 0.27 | 0.266 | 21 | 0.26 | 0.264 | 22 | 0.99 | yes |
| agg-max | 0.26 | 0.263 | 21 | 0.27 | 0.265 | 22 | 1.01 | yes |
| agg-avg | 0.37 | 0.368 | 22 | 0.38 | 0.375 | 22 | 1.02 | yes |
| agg-med | 0.40 | 0.399 | 22 | 0.40 | 0.403 | 23 | 1.01 | yes |
| agg-nogroup | 0.16 | 0.164 | 21 | 0.16 | 0.164 | 21 | 1.00 | yes |
| agg-join | 0.33 | 0.329 | 22 | 0.34 | 0.344 | 22 | 1.04 | yes |
| aggonce-cnt5 | 0.59 | 0.587 | 22 | 0.58 | 0.576 | 23 | 0.98 | yes |
| aggonce-cnt50 | 0.84 | 0.843 | 24 | 0.85 | 0.848 | 24 | 1.01 | yes |
| aggonce-cnt500 | 1.22 | 1.221 | 39 | 1.25 | 1.247 | 40 | 1.02 | yes |
| aggonce-sum5 | 0.59 | 0.588 | 22 | 0.60 | 0.599 | 23 | 1.02 | yes |
| aggonce-sum50 | 0.84 | 0.843 | 23 | 0.85 | 0.849 | 24 | 1.01 | yes |
| aggonce-sum500 | 1.27 | 1.270 | 39 | 1.23 | 1.233 | 40 | 0.97 | yes |
| aggonce-min5 | 0.74 | 0.743 | 23 | 0.75 | 0.747 | 23 | 1.01 | yes |
| aggonce-min50 | 1.12 | 1.117 | 25 | 1.09 | 1.090 | 26 | 0.98 | yes |
| aggonce-max50 | 1.06 | 1.056 | 25 | 1.03 | 1.026 | 26 | 0.97 | yes |
| aggonce-avg5 | 1.01 | 1.010 | 22 | 1.04 | 1.036 | 23 | 1.03 | yes |
| aggonce-avg50 | 1.42 | 1.416 | 25 | 1.49 | 1.485 | 25 | 1.05 | yes |
| aggonce-med5 | 1.15 | 1.147 | 23 | 1.16 | 1.155 | 24 | 1.01 | yes |
| aggonce-med20 | 1.60 | 1.602 | 24 | 1.64 | 1.641 | 24 | 1.02 | yes |
| aggonce-c5 | 0.12 | 0.123 | 21 | 0.13 | 0.126 | 21 | 1.02 | yes |
| aggonce-c50 | 0.14 | 0.139 | 22 | 0.14 | 0.141 | 22 | 1.01 | yes |
| aggonce-c500 | 0.14 | 0.137 | 23 | 0.14 | 0.139 | 24 | 1.01 | yes |
| aggonce-c2000 | 0.13 | 0.132 | 27 | 0.13 | 0.133 | 27 | 1.01 | yes |
| aggonce-wide | 0.26 | 0.258 | 22 | 0.25 | 0.254 | 22 | 0.99 | yes |
| aggonce-rate10 | 0.31 | 0.307 | 22 | 0.31 | 0.309 | 23 | 1.01 | yes |
| aggonce-rate80 | 1.26 | 1.255 | 24 | 1.27 | 1.265 | 25 | 1.01 | yes |
| aggonce-dom50 | 0.46 | 0.464 | 23 | 0.47 | 0.467 | 24 | 1.01 | yes |
| aggonce-dom1000 | 1.53 | 1.530 | 24 | 1.56 | 1.555 | 24 | 1.02 | yes |
| aggev-cnt5 | 0.72 | 0.716 | 22 | 0.72 | 0.718 | 23 | 1.00 | yes |
| aggev-sum20 | 0.88 | 0.878 | 23 | 0.89 | 0.891 | 24 | 1.02 | yes |
| aggguard-cnt | 0.39 | 0.394 | 22 | 0.41 | 0.413 | 22 | 1.05 | yes |
| aggguard-sum | 0.69 | 0.685 | 23 | 0.70 | 0.699 | 24 | 1.02 | yes |
| aggguard-not | 0.99 | 0.989 | 23 | 0.99 | 0.986 | 24 | 1.00 | yes |
| let-once | 0.30 | 0.303 | 22 | 0.31 | 0.310 | 22 | 1.02 | yes |
| let-twice | 0.32 | 0.317 | 22 | 0.33 | 0.328 | 22 | 1.03 | yes |
| let-neg | 0.36 | 0.362 | 21 | 0.37 | 0.369 | 22 | 1.02 | yes |
| let-nested | 0.38 | 0.384 | 21 | 0.39 | 0.386 | 22 | 1.01 | yes |
| wide-once5 | 0.20 | 0.198 | 22 | 0.20 | 0.202 | 22 | 1.02 | yes |
| wide-once50 | 0.25 | 0.251 | 23 | 0.26 | 0.257 | 23 | 1.03 | yes |
| wide-once500 | 0.38 | 0.379 | 28 | 0.39 | 0.386 | 29 | 1.02 | yes |
| wide-first | 0.25 | 0.251 | 22 | 0.26 | 0.255 | 23 | 1.02 | yes |
| wide-ev | 0.22 | 0.224 | 22 | 0.23 | 0.232 | 22 | 1.04 | yes |
| wide-since | 0.17 | 0.169 | 22 | 0.17 | 0.171 | 22 | 1.01 | yes |
| wide-until | 0.18 | 0.177 | 21 | 0.18 | 0.177 | 22 | 1.00 | yes |
| wide-oncejoin | 0.45 | 0.452 | 22 | 0.46 | 0.462 | 23 | 1.02 | yes |
| long-g10 | 0.56 | 0.557 | 21 | 0.59 | 0.586 | 22 | 1.05 | yes |
| long-g100 | 0.80 | 0.803 | 23 | 0.83 | 0.826 | 24 | 1.03 | yes |
| long-g1000 | 1.45 | 1.451 | 31 | 1.46 | 1.455 | 32 | 1.00 | yes |
| long-g10000 | 1.39 | 1.386 | 96 | 1.42 | 1.418 | 97 | 1.02 | yes |
| long-first100 | 0.78 | 0.778 | 23 | 0.79 | 0.792 | 24 | 1.02 | yes |
| long-first10000 | 1.22 | 1.219 | 95 | 1.23 | 1.226 | 94 | 1.01 | yes |
| long-ev100 | 0.92 | 0.919 | 23 | 0.94 | 0.941 | 24 | 1.02 | yes |
| long-ev1000 | 1.69 | 1.689 | 37 | 1.68 | 1.680 | 37 | 0.99 | yes |
| long-since100 | 0.39 | 0.394 | 23 | 0.45 | 0.447 | 23 | 1.13 | yes |
| long-cnt100 | 0.27 | 0.272 | 22 | 0.28 | 0.277 | 22 | 1.02 | yes |
| long-cnt10000 | 0.26 | 0.257 | 34 | 0.26 | 0.263 | 34 | 1.02 | yes |
| long-sum100 | 2.35 | 2.347 | 23 | 2.38 | 2.377 | 24 | 1.01 | yes |
| pol-p2 | 0.28 | 0.281 | 22 | 0.29 | 0.286 | 22 | 1.02 | yes |
| pol-p3 | 0.45 | 0.450 | 22 | 0.46 | 0.457 | 23 | 1.02 | yes |
| pol-unmatched | 1.09 | 1.086 | 24 | 1.11 | 1.105 | 25 | 1.02 | yes |
| pol-chain | 0.62 | 0.615 | 22 | 0.63 | 0.631 | 23 | 1.03 | yes |
| pol-threshold | 0.56 | 0.564 | 24 | 0.54 | 0.542 | 25 | 0.96 | yes |
| pol-sumfilter | 0.59 | 0.587 | 25 | 0.60 | 0.600 | 25 | 1.02 | yes |
| pol-repeat | 0.52 | 0.520 | 22 | 0.52 | 0.523 | 23 | 1.00 | yes |
| pol-sincefut | 1.07 | 1.071 | 28 | 1.11 | 1.107 | 28 | 1.03 | yes |
| pol-sincefutb | 1.27 | 1.268 | 45 | 1.30 | 1.303 | 44 | 1.03 | yes |
| pol-let | 0.32 | 0.318 | 22 | 0.33 | 0.325 | 22 | 1.02 | yes |
| match-p1 | 0.27 | 0.268 | 21 | 0.27 | 0.275 | 22 | 1.03 | yes |
| match-p50 | 0.30 | 0.304 | 21 | 0.32 | 0.316 | 22 | 1.04 | yes |
| match-palt | 0.37 | 0.366 | 22 | 0.38 | 0.376 | 22 | 1.03 | yes |
| match-pseq | 0.32 | 0.317 | 21 | 0.32 | 0.322 | 22 | 1.02 | yes |
| match-pstar | 0.40 | 0.400 | 21 | 0.41 | 0.409 | 22 | 1.02 | yes |
| match-f1 | 0.30 | 0.302 | 22 | 0.30 | 0.302 | 23 | 1.00 | yes |
| match-falt | 0.41 | 0.405 | 22 | 0.41 | 0.413 | 23 | 1.02 | yes |
| match-fseq | 0.32 | 0.316 | 22 | 0.32 | 0.324 | 23 | 1.03 | yes |
| match-fburst | 0.52 | 0.515 | 27 | 0.53 | 0.529 | 28 | 1.03 | yes |
| match-pnarrow | 0.26 | 0.264 | 22 | 0.26 | 0.258 | 22 | 0.98 | yes |
| match-pcnt | 0.12 | 0.118 | 20 | 0.12 | 0.120 | 21 | 1.02 | yes |
| atrig-5 | 0.36 | 0.363 | 21 | 0.37 | 0.366 | 22 | 1.01 | yes |
| atrig-50 | 0.38 | 0.382 | 23 | 0.38 | 0.383 | 24 | 1.00 | yes |
| atrig-lb | 0.57 | 0.566 | 22 | 0.57 | 0.573 | 23 | 1.01 | yes |
| atrig-inf | 0.37 | 0.374 | 55 | 0.37 | 0.370 | 56 | 0.99 | yes |
| atrig-narrow | 0.39 | 0.389 | 22 | 0.40 | 0.396 | 22 | 1.02 | yes |
| atrig-hist | 0.25 | 0.247 | 22 | 0.26 | 0.258 | 22 | 1.04 | yes |
| arel-5 | 0.37 | 0.373 | 22 | 0.38 | 0.380 | 23 | 1.02 | yes |
| arel-20 | 0.42 | 0.416 | 23 | 0.42 | 0.416 | 23 | 1.00 | yes |
| arel-lb | 0.58 | 0.577 | 23 | 0.60 | 0.599 | 24 | 1.04 | yes |
| arel-narrow | 0.45 | 0.445 | 22 | 0.44 | 0.442 | 23 | 0.99 | yes |
| arel-b5 | 0.35 | 0.350 | 22 | 0.36 | 0.355 | 23 | 1.01 | yes |
| arel-neg | 0.89 | 0.889 | 99 | 0.90 | 0.895 | 100 | 1.01 | yes |
| arel-alpha | 0.95 | 0.948 | 24 | 0.98 | 0.977 | 25 | 1.03 | yes |
| arel-always | 0.28 | 0.284 | 22 | 0.29 | 0.287 | 23 | 1.01 | yes |
| frz-now | 0.02 | 0.024 | 20 | 0.03 | 0.026 | 21 | 1.05 | yes |
| frz-once5 | 0.05 | 0.054 | 21 | 0.06 | 0.055 | 22 | 1.02 | yes |
| frz-once20 | 0.08 | 0.080 | 23 | 0.08 | 0.083 | 23 | 1.04 | yes |
| frz-once100 | 0.18 | 0.182 | 27 | 0.13 | 0.135 | 29 | 0.74 | yes |
| frz-onceinf | 0.14 | 0.137 | 32 | 0.13 | 0.130 | 31 | 0.94 | yes |
| frz-oncelb | 0.06 | 0.060 | 22 | 0.06 | 0.062 | 22 | 1.04 | yes |
| frz-prev | 0.02 | 0.024 | 20 | 0.02 | 0.025 | 21 | 1.03 | yes |
| frz-sincelb | 0.04 | 0.045 | 21 | 0.05 | 0.046 | 22 | 1.04 | yes |
| frz-evlb | 0.06 | 0.056 | 22 | 0.06 | 0.056 | 22 | 1.00 | yes |
| frz-untillb | 0.03 | 0.034 | 21 | 0.03 | 0.035 | 21 | 1.00 | yes |
| frz-lagphi | 0.08 | 0.080 | 24 | 0.08 | 0.082 | 25 | 1.02 | yes |
| frz-neglag | 0.18 | 0.177 | 27 | 0.18 | 0.180 | 28 | 1.02 | yes |
| frz-sincelag | 0.15 | 0.148 | 26 | 0.15 | 0.148 | 27 | 1.00 | yes |
| frz-neglag30 | 0.09 | 0.085 | 25 | 0.08 | 0.085 | 26 | 0.99 | yes |
| frz-sincelag30 | 0.18 | 0.175 | 27 | 0.18 | 0.179 | 27 | 1.02 | yes |
| frz-next | 0.02 | 0.024 | 20 | 0.03 | 0.025 | 21 | 1.06 | yes |
| frz-ev5 | 0.05 | 0.053 | 21 | 0.05 | 0.055 | 22 | 1.04 | yes |
| frz-since | 0.04 | 0.042 | 22 | 0.04 | 0.043 | 22 | 1.04 | yes |
| frz-until | 0.02 | 0.025 | 21 | 0.02 | 0.025 | 21 | 1.00 | yes |
| frz-tbody | 0.05 | 0.045 | 22 | 0.05 | 0.050 | 22 | 1.09 | yes |
| frz-nested | 0.03 | 0.034 | 21 | 0.04 | 0.035 | 22 | 1.04 | yes |
| frz-binary | 0.06 | 0.058 | 22 | 0.06 | 0.059 | 23 | 1.02 | yes |
| frz-agg | 0.07 | 0.070 | 22 | 0.07 | 0.075 | 23 | 1.06 | yes |
| frz-exists | 0.04 | 0.043 | 21 | 0.04 | 0.042 | 21 | 0.98 | yes |
| frz-outer | 0.04 | 0.043 | 21 | 0.04 | 0.044 | 22 | 1.02 | yes |
| frz-len250 | 0.04 | 0.042 | 22 | 0.04 | 0.043 | 22 | 1.04 | yes |
| frz-len1000 | 0.14 | 0.140 | 23 | 0.15 | 0.150 | 24 | 1.07 | yes |
| frz-now250 | 0.02 | 0.016 | 20 | 0.02 | 0.016 | 21 | 1.01 | yes |
| frz-now1000 | 0.04 | 0.039 | 20 | 0.04 | 0.041 | 21 | 1.05 | yes |
| frz-relnest | 0.60 | 0.600 | 33 | 0.62 | 0.616 | 33 | 1.03 | yes |
| frzrw-once | 0.20 | 0.202 | 21 | 0.20 | 0.201 | 22 | 0.99 | yes |
| frzrw-once20 | 0.20 | 0.195 | 21 | 0.20 | 0.195 | 22 | 1.00 | yes |
| frzrw-oncelb | 0.41 | 0.405 | 24 | 0.41 | 0.405 | 25 | 1.00 | yes |
| frzrw-once2 | 0.30 | 0.298 | 22 | 0.30 | 0.301 | 22 | 1.01 | yes |
| frzrw-sincer | 0.20 | 0.197 | 21 | 0.20 | 0.203 | 22 | 1.03 | yes |
| frzrw-sincelb | 0.78 | 0.777 | 22 | 0.79 | 0.786 | 22 | 1.01 | yes |
| frzrw-ev | 0.21 | 0.211 | 21 | 0.21 | 0.212 | 22 | 1.01 | yes |
| frzrw-untilr | 0.21 | 0.213 | 22 | 0.21 | 0.212 | 22 | 1.00 | yes |
| frzrw-negs | 0.48 | 0.475 | 22 | 0.48 | 0.479 | 22 | 1.01 | yes |
| frzrw-ors | 0.41 | 0.415 | 22 | 0.42 | 0.416 | 22 | 1.00 | yes |
| frzrw-large | 0.54 | 0.539 | 51 | 0.55 | 0.552 | 52 | 1.02 | yes |
| rst-since1 | 0.45 | 0.450 | 22 | 0.46 | 0.461 | 23 | 1.03 | yes |
| rst-until1 | 0.38 | 0.382 | 22 | 0.38 | 0.382 | 22 | 1.00 | yes |
| rst-since1-o | 0.21 | 0.210 | 22 | 0.21 | 0.210 | 23 | 1.00 | yes |
| rst-since1-r | 0.47 | 0.469 | 22 | 0.48 | 0.483 | 23 | 1.03 | yes |
| rst-since0-o | 0.21 | 0.214 | 22 | 0.22 | 0.216 | 22 | 1.01 | yes |
| rst-since0-r | 0.43 | 0.426 | 22 | 0.44 | 0.441 | 22 | 1.03 | yes |
| rst-since0-c | 0.32 | 0.315 | 24 | 0.32 | 0.322 | 25 | 1.02 | yes |
| rst-since0-d | 0.45 | 0.446 | 22 | 0.45 | 0.451 | 22 | 1.01 | yes |
| rst-until0-o | 0.24 | 0.240 | 22 | 0.25 | 0.246 | 22 | 1.03 | yes |
| inf-since | 0.41 | 0.409 | 55 | 0.41 | 0.412 | 55 | 1.01 | yes |
| inf-sincelb | 0.37 | 0.368 | 54 | 0.37 | 0.372 | 54 | 1.01 | yes |
| inf-negsince | 1.27 | 1.265 | 82 | 1.31 | 1.309 | 82 | 1.03 | yes |
| inf-prev | 0.27 | 0.270 | 21 | 0.28 | 0.280 | 22 | 1.03 | yes |
| inf-agg | 0.97 | 0.966 | 95 | 0.99 | 0.987 | 93 | 1.02 | yes |
| der-implies | 0.33 | 0.330 | 22 | 0.34 | 0.341 | 22 | 1.03 | yes |
| der-forall | 0.26 | 0.256 | 21 | 0.26 | 0.258 | 22 | 1.00 | yes |
| der-true | 0.21 | 0.209 | 21 | 0.21 | 0.210 | 22 | 1.01 | yes |
| der-false | 0.28 | 0.281 | 21 | 0.29 | 0.289 | 22 | 1.03 | yes |
| der-guardhist | 0.51 | 0.508 | 22 | 0.50 | 0.501 | 22 | 0.99 | yes |
| der-guardalw | 0.51 | 0.513 | 22 | 0.52 | 0.523 | 22 | 1.02 | yes |
| term-mul | 0.26 | 0.256 | 21 | 0.26 | 0.257 | 21 | 1.00 | yes |
| term-mod | 0.25 | 0.254 | 21 | 0.25 | 0.253 | 21 | 1.00 | yes |
| term-div | 0.25 | 0.250 | 21 | 0.25 | 0.245 | 21 | 0.98 | yes |
| term-neg | 0.24 | 0.243 | 21 | 0.24 | 0.242 | 21 | 1.00 | yes |
| term-i2f | 0.32 | 0.316 | 21 | 0.33 | 0.329 | 21 | 1.04 | yes |
| term-f2i | 0.24 | 0.241 | 21 | 0.24 | 0.241 | 21 | 1.00 | yes |
| term-modfilt | 0.18 | 0.182 | 21 | 0.18 | 0.184 | 21 | 1.01 | yes |
| term-chain | 0.29 | 0.288 | 21 | 0.30 | 0.296 | 22 | 1.03 | yes |
| term-tp | 0.24 | 0.243 | 21 | 0.25 | 0.249 | 22 | 1.03 | yes |
| term-ts | 0.23 | 0.227 | 21 | 0.23 | 0.230 | 22 | 1.01 | yes |
| agg-avgonce | 1.45 | 1.446 | 23 | 1.49 | 1.494 | 24 | 1.03 | yes |
| agg-medonce | 2.11 | 2.113 | 26 | 2.13 | 2.125 | 26 | 1.01 | yes |
| agg-since | 0.61 | 0.607 | 22 | 0.62 | 0.620 | 23 | 1.02 | yes |
| agg-until | 0.62 | 0.615 | 22 | 0.62 | 0.616 | 23 | 1.00 | yes |
| agg-avgev | 1.64 | 1.640 | 23 | 1.67 | 1.665 | 24 | 1.02 | yes |
| agg-minev | 1.18 | 1.165 | 24 | 1.17 | 1.170 | 24 | 1.00 | yes |
| agg-nested | 0.74 | 0.737 | 23 | 0.75 | 0.749 | 23 | 1.02 | yes |
| agg-exists | 0.39 | 0.388 | 22 | 0.40 | 0.396 | 22 | 1.02 | yes |
| agg-empty | 0.18 | 0.181 | 21 | 0.18 | 0.181 | 21 | 1.00 | yes |
| agg-float | 0.54 | 0.536 | 22 | 0.55 | 0.550 | 22 | 1.03 | yes |
| trig-plain | 0.31 | 0.313 | 21 | 0.32 | 0.319 | 22 | 1.02 | yes |
| trig-neg | 0.34 | 0.339 | 21 | 0.34 | 0.344 | 22 | 1.01 | yes |
| trig-inf | 0.33 | 0.325 | 41 | 0.32 | 0.324 | 41 | 1.00 | yes |
| rel-plain | 0.29 | 0.293 | 21 | 0.30 | 0.303 | 22 | 1.03 | yes |
| rel-neg | 0.38 | 0.382 | 22 | 0.39 | 0.386 | 22 | 1.01 | yes |
| lp-reach | 0.22 | 0.220 | 21 | 0.23 | 0.230 | 22 | 1.04 | yes |
| lp-reach5 | 0.21 | 0.213 | 21 | 0.22 | 0.223 | 22 | 1.04 | yes |
| lp-once | 0.36 | 0.363 | 22 | 0.38 | 0.377 | 22 | 1.04 | yes |
| lp-count | 0.33 | 0.325 | 22 | 0.35 | 0.342 | 22 | 1.05 | yes |
| lp-chain | 1.86 | 1.863 | 36 | 1.89 | 1.887 | 34 | 1.01 | yes |
| der-hist5 | 0.26 | 0.260 | 21 | 0.26 | 0.256 | 22 | 0.99 | yes |
| der-hist20 | 0.10 | 0.104 | 21 | 0.10 | 0.102 | 21 | 0.99 | yes |
| der-always5 | 0.26 | 0.260 | 21 | 0.26 | 0.262 | 22 | 1.01 | yes |
| der-equiv | 0.30 | 0.296 | 22 | 0.31 | 0.314 | 22 | 1.06 | yes |
| vm-frztrig | 0.21 | 0.208 | 21 | 0.21 | 0.210 | 22 | 1.01 | yes |
| vm-frzrel | 0.22 | 0.220 | 21 | 0.22 | 0.224 | 22 | 1.02 | yes |
| probe-once50-c | 0.23 | 0.228 | 25 | 0.23 | 0.232 | 24 | 1.02 | yes |
| probe-once-c | 0.15 | 0.149 | 40 | 0.15 | 0.150 | 40 | 1.00 | yes |
| probe-once-b | 0.18 | 0.178 | 40 | 0.18 | 0.177 | 40 | 1.00 | yes |
| probe-once-eq | 0.13 | 0.132 | 35 | 0.13 | 0.130 | 35 | 0.98 | yes |
| probe-since-c | 0.19 | 0.187 | 44 | 0.19 | 0.190 | 44 | 1.01 | yes |
| probe-ev50-c | 0.23 | 0.227 | 24 | 0.24 | 0.237 | 25 | 1.05 | yes |
| probe-let-c | 0.15 | 0.145 | 37 | 0.15 | 0.145 | 40 | 1.00 | yes |
| lr-tc-c100 | 0.02 | 0.021 | 22 | 0.02 | 0.020 | 22 | 0.93 | yes |
| lr-tc-c200 | 0.07 | 0.068 | 28 | 0.07 | 0.071 | 29 | 1.06 | yes |
| lr-tc-c400 | 0.32 | 0.318 | 59 | 0.31 | 0.314 | 60 | 0.99 | yes |
| lr-tc-rand | 0.04 | 0.040 | 24 | 0.04 | 0.039 | 24 | 0.97 | yes |
| lr-tcl-c400 | 0.25 | 0.251 | 46 | 0.25 | 0.254 | 47 | 1.01 | yes |
| lr-tcl-rand | 0.03 | 0.034 | 23 | 0.03 | 0.033 | 24 | 0.97 | yes |
| lr-tc2-c100 | 0.02 | 0.022 | 22 | 0.02 | 0.021 | 22 | 0.98 | yes |
| lr-tc2-rand | 0.04 | 0.039 | 24 | 0.04 | 0.039 | 24 | 1.00 | yes |
| lr-tc2-c400 | 0.31 | 0.313 | 59 | 0.31 | 0.311 | 60 | 1.00 | yes |
| lr-tc2r-c100 | 0.02 | 0.022 | 22 | 0.02 | 0.020 | 22 | 0.94 | yes |
| lr-tc2-iso | 0.89 | 0.894 | 113 | 0.89 | 0.892 | 114 | 1.00 | yes |
| lr-cosucc-c100 | 2.26 | 2.257 | 299 | 2.24 | 2.236 | 300 | 0.99 | yes |
| lr-tc3-c100 | 1.58 | 1.584 | 231 | 1.55 | 1.551 | 231 | 0.98 | yes |
| lr-const-c400 | 0.32 | 0.315 | 55 | 0.31 | 0.313 | 56 | 0.99 | yes |
| lr-const-rand | 0.04 | 0.039 | 23 | 0.04 | 0.039 | 24 | 0.99 | yes |
| lr-tc-grow | 0.01 | 0.009 | 20 | 0.01 | 0.009 | 21 | 1.02 | yes |
| lr-reach-grow | 0.64 | 0.644 | 38 | 0.64 | 0.637 | 40 | 0.99 | yes |
| lr-reach2-grow | 0.64 | 0.638 | 39 | 0.65 | 0.650 | 37 | 1.02 | yes |
| lr-reach1-c4000 | 0.04 | 0.035 | 23 | 0.03 | 0.027 | 23 | 0.77 | yes |
| lr-reach1l-c4000 | 0.03 | 0.034 | 23 | 0.03 | 0.027 | 23 | 0.80 | yes |
| lr-reach1-gchain | 0.29 | 0.290 | 23 | 0.20 | 0.202 | 24 | 0.70 | yes |
| lr-reach1-let | 0.28 | 0.282 | 23 | 0.19 | 0.193 | 24 | 0.68 | yes |
| cstr-once50 | 1.20 | 1.200 | 22 | 1.22 | 1.215 | 23 | 1.01 | yes |
| cstr-once50-in | 1.19 | 1.186 | 22 | 1.18 | 1.181 | 23 | 1.00 | yes |
| cstr-gonce50 | 0.59 | 0.585 | 23 | 0.59 | 0.587 | 24 | 1.00 | yes |
| cstr-since20 | 0.31 | 0.310 | 22 | 0.32 | 0.315 | 23 | 1.02 | yes |
| cstr-until20 | 0.30 | 0.303 | 22 | 0.30 | 0.295 | 23 | 0.97 | yes |
| cstr-burst-u5 | 0.38 | 0.379 | 25 | 0.39 | 0.385 | 25 | 1.02 | yes |
| ceq-once50 | 0.20 | 0.196 | 22 | 0.20 | 0.200 | 22 | 1.02 | yes |
| ceq-once50-in | 0.19 | 0.188 | 21 | 0.19 | 0.194 | 22 | 1.03 | yes |
| ceq-twice50 | 0.12 | 0.123 | 20 | 0.13 | 0.125 | 21 | 1.02 | yes |
| ceq-since20 | 0.18 | 0.184 | 21 | 0.19 | 0.192 | 22 | 1.04 | yes |
| ceq-ev5 | 0.18 | 0.178 | 21 | 0.18 | 0.182 | 22 | 1.03 | yes |
| ceq-join | 0.24 | 0.244 | 21 | 0.25 | 0.249 | 22 | 1.02 | yes |
| ceq-varvar50 | 0.19 | 0.189 | 21 | 0.19 | 0.189 | 22 | 1.00 | yes |
| state-flat | 0.73 | 0.731 | 33 | 0.09 | 0.086 | 31 | 0.12 | yes |
| state-flat-f | 0.47 | 0.470 | 25 | 0.48 | 0.481 | 26 | 1.02 | yes |
| state-flat-m | 0.37 | 0.372 | 28 | 0.38 | 0.375 | 29 | 1.01 | yes |
| state-fraud | 1.27 | 1.263 | 33 | 0.12 | 0.116 | 33 | 0.09 | yes |
| state-fraud-f | 0.59 | 0.593 | 26 | 0.60 | 0.599 | 26 | 1.01 | yes |
| state-fraud-m | 0.53 | 0.530 | 26 | 0.51 | 0.511 | 28 | 0.96 | yes |
| state-ev | 0.75 | 0.747 | 41 | 0.12 | 0.120 | 36 | 0.16 | yes |
| state-since | 0.79 | 0.791 | 37 | 0.11 | 0.110 | 33 | 0.14 | yes |
| state-or | 0.77 | 0.768 | 33 | 0.10 | 0.095 | 30 | 0.12 | yes |
| state-or-f | 0.58 | 0.581 | 25 | 0.57 | 0.567 | 27 | 0.98 | yes |
| state-prev | 0.77 | 0.766 | 33 | 0.09 | 0.086 | 31 | 0.11 | yes |
| state-sel | 1.58 | 1.582 | 39 | 0.09 | 0.093 | 32 | 0.06 | yes |
| state-swap | 0.62 | 0.624 | 33 | 0.09 | 0.087 | 31 | 0.14 | yes |
| state-perm | 2.01 | 2.014 | 32 | 0.14 | 0.142 | 31 | 0.07 | yes |
| state-perm-f | 0.65 | 0.645 | 26 | 0.65 | 0.654 | 28 | 1.01 | yes |
| state-both | 1.38 | 1.378 | 29 | 0.16 | 0.161 | 30 | 0.12 | yes |
| state-neg | 1.97 | 1.970 | 44 | 0.10 | 0.102 | 31 | 0.05 | yes |
| state-neg-f | 0.55 | 0.547 | 26 | 0.56 | 0.557 | 27 | 1.02 | yes |
| state-negwin | 2.21 | 2.207 | 44 | 0.11 | 0.105 | 31 | 0.05 | yes |
| state-negflat | 0.74 | 0.741 | 33 | 0.09 | 0.086 | 31 | 0.12 | yes |
| state-semi | 1.09 | 1.092 | 35 | 0.69 | 0.689 | 39 | 0.63 | yes |
| state-two | 1.37 | 1.372 | 26 | 0.97 | 0.967 | 28 | 0.70 | yes |
| state-two-f | 0.89 | 0.885 | 27 | 0.90 | 0.895 | 28 | 1.01 | yes |
| state-three | 0.41 | 0.405 | 27 | 0.20 | 0.203 | 34 | 0.50 | yes |
| state-tri | 1.26 | 1.257 | 26 | 0.62 | 0.616 | 32 | 0.49 | yes |
| state-letpast | 1.92 | 1.923 | 46 | 0.09 | 0.087 | 30 | 0.05 | yes |
| state-letpast-m | 1.80 | 1.798 | 64 | 0.26 | 0.261 | 51 | 0.15 | yes |
| state-alt | 0.96 | 0.959 | 38 | 0.98 | 0.978 | 38 | 1.02 | yes |
| state-alt-idle | 0.45 | 0.450 | 37 | 0.49 | 0.493 | 38 | 1.10 | yes |
| state-jitter | 0.49 | 0.487 | 24 | 0.49 | 0.493 | 24 | 1.01 | yes |
| state-sat | 0.95 | 0.943 | 115 | 0.95 | 0.946 | 116 | 1.00 | yes |
| state-sat-semi | 0.81 | 0.805 | 117 | 0.81 | 0.805 | 121 | 1.00 | yes |
| state-ex | 3.37 | 3.368 | 32 | 0.16 | 0.164 | 32 | 0.05 | yes |
| state-notex | 3.42 | 3.414 | 32 | 0.17 | 0.165 | 32 | 0.05 | yes |
| state-notex-f | 0.78 | 0.782 | 27 | 0.79 | 0.794 | 27 | 1.01 | yes |
| state-ex-sel | 2.97 | 2.968 | 31 | 0.17 | 0.170 | 33 | 0.06 | yes |
| state-assign | 2.05 | 2.047 | 33 | 0.14 | 0.140 | 31 | 0.07 | yes |
| state-orwins | 2.10 | 2.093 | 39 | 0.15 | 0.151 | 39 | 0.07 | yes |
| state-negwins | 3.26 | 3.259 | 46 | 0.15 | 0.154 | 37 | 0.05 | yes |
| state-ornest | 2.28 | 2.277 | 32 | 0.15 | 0.147 | 31 | 0.06 | yes |
| state-orwhole | 3.44 | 3.435 | 32 | 3.51 | 3.506 | 33 | 1.02 | yes |
| state-idle-key | timeout | - | - | 0.14 | 0.135 | 39 | - | yes |

## verimon against verimon/ix

| | verimon/ix | verimon |
|---|---|---|
| ok | 399 | 399 |
| timeout | 0 | 0 |
| refused | 0 | 0 |
| unmonitorable | 0 | 0 |
| error | 0 | 0 |

Over the 399 formulas both finish: geometric mean of verimon/verimon/ix = **0.99**, median 1.02, 95 where verimon is faster, 389 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/ix = **0.99**, median 1.02.
Peak RSS: geometric mean of verimon/verimon/ix = **1.02**, median 1.02, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: none

### By family

| family | n | both ok | geomean verimon/verimon/ix | min | max | CPU | RSS | verimon/ix timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 1.03 | 1.02 | 1.06 | 1.03 | 1.04 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 1.01 | 0.99 | 1.03 | 1.01 | 1.04 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 1.00 | 0.96 | 1.07 | 1.00 | 1.02 | 0 | 0 | 0 |
| andnot | 8 | 8 | 1.02 | 0.98 | 1.04 | 1.02 | 1.04 | 0 | 0 | 0 |
| rel | 8 | 8 | 1.02 | 0.99 | 1.05 | 1.02 | 1.03 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 1.02 | 1.01 | 1.05 | 1.02 | 1.03 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 1.04 | 0.98 | 1.12 | 1.04 | 1.03 | 0 | 0 | 0 |
| once | 16 | 16 | 1.01 | 0.99 | 1.04 | 1.01 | 1.01 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 1.04 | 1.00 | 1.06 | 1.04 | 1.02 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 1.03 | 1.02 | 1.05 | 1.03 | 1.02 | 0 | 0 | 0 |
| since | 13 | 13 | 1.02 | 0.98 | 1.05 | 1.02 | 1.02 | 0 | 0 | 0 |
| eventually | 8 | 8 | 1.02 | 1.01 | 1.04 | 1.02 | 1.02 | 0 | 0 | 0 |
| until | 6 | 6 | 1.03 | 1.00 | 1.05 | 1.03 | 1.03 | 0 | 0 | 0 |
| burst | 9 | 9 | 1.01 | 0.97 | 1.05 | 1.01 | 1.04 | 0 | 0 | 0 |
| nested | 11 | 11 | 1.02 | 1.00 | 1.04 | 1.02 | 1.02 | 0 | 0 | 0 |
| agg | 8 | 8 | 1.01 | 0.99 | 1.04 | 1.01 | 1.03 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 1.00 | 0.96 | 1.02 | 1.00 | 1.02 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 1.01 | 1.00 | 1.05 | 1.01 | 1.03 | 0 | 0 | 0 |
| let | 4 | 4 | 1.04 | 1.03 | 1.05 | 1.04 | 1.02 | 0 | 0 | 0 |
| wide | 8 | 8 | 1.03 | 1.00 | 1.04 | 1.03 | 1.02 | 0 | 0 | 0 |
| long | 12 | 12 | 1.02 | 1.00 | 1.06 | 1.02 | 1.01 | 0 | 0 | 0 |
| policy | 10 | 10 | 1.01 | 0.98 | 1.04 | 1.01 | 1.02 | 0 | 0 | 0 |
| match | 11 | 11 | 1.02 | 0.99 | 1.06 | 1.02 | 1.03 | 0 | 0 | 0 |
| andtrigger | 6 | 6 | 1.01 | 0.98 | 1.04 | 1.01 | 1.02 | 0 | 0 | 0 |
| andrelease | 8 | 8 | 1.02 | 1.01 | 1.03 | 1.02 | 1.02 | 0 | 0 | 0 |
| frz | 30 | 30 | 1.02 | 0.99 | 1.06 | 1.02 | 1.02 | 0 | 0 | 0 |
| frz_rw | 11 | 11 | 1.01 | 0.99 | 1.03 | 1.01 | 1.02 | 0 | 0 | 0 |
| restrict | 9 | 9 | 1.04 | 1.03 | 1.06 | 1.04 | 1.03 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 1.03 | 1.01 | 1.06 | 1.03 | 1.02 | 0 | 0 | 0 |
| derived | 6 | 6 | 1.03 | 1.01 | 1.06 | 1.03 | 1.02 | 0 | 0 | 0 |
| terms | 10 | 10 | 1.02 | 1.00 | 1.05 | 1.02 | 1.02 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 1.00 | 0.99 | 1.02 | 1.00 | 1.02 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 1.03 | 1.00 | 1.10 | 1.03 | 1.02 | 0 | 0 | 0 |
| probe | 7 | 7 | 1.01 | 0.99 | 1.04 | 1.01 | 1.01 | 0 | 0 | 0 |
| letrec | 22 | 22 | 1.00 | 0.94 | 1.12 | 1.00 | 1.02 | 0 | 0 | 0 |
| cstr | 6 | 6 | 1.01 | 0.99 | 1.03 | 1.01 | 1.02 | 0 | 0 | 0 |
| ceq | 7 | 7 | 1.03 | 1.01 | 1.05 | 1.03 | 1.02 | 0 | 0 | 0 |
| state | 42 | 42 | 0.80 | 0.04 | 1.10 | 0.80 | 0.99 | 0 | 0 | 0 |

### Where verimon is slowest relative to verimon/ix

| name | log | formula | verimon/ix s | verimon s | ratio |
|---|---|---|---|---|---|
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.23 | 0.26 | 1.12 |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | 0.18 | 0.20 | 1.12 |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | 0.63 | 0.69 | 1.10 |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | 0.29 | 0.31 | 1.10 |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.24 | 0.26 | 1.09 |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | 0.89 | 0.97 | 1.09 |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | 0.18 | 0.19 | 1.08 |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.05 | 0.05 | 1.07 |
| join-both | base | `A(x,y) AND B(x,y)` | 0.24 | 0.26 | 1.06 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 0.42 | 0.45 | 1.06 |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.26 | 0.27 | 1.06 |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 0.32 | 0.34 | 1.06 |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 0.20 | 0.21 | 1.06 |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.33 | 0.35 | 1.06 |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | 0.36 | 0.38 | 1.06 |

### Where verimon is fastest relative to verimon/ix

| name | log | formula | verimon/ix s | verimon s | ratio |
|---|---|---|---|---|---|
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | 3.75 | 0.15 | 0.04 |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 2.55 | 0.15 | 0.06 |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | 2.07 | 0.15 | 0.07 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 0.17 | 0.11 | 0.63 |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | 0.37 | 0.26 | 0.71 |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | 0.11 | 0.10 | 0.87 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 0.12 | 0.10 | 0.87 |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | 0.02 | 0.02 | 0.94 |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | 0.02 | 0.02 | 0.95 |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 0.26 | 0.25 | 0.96 |

### All formulas against verimon/ix

The best of the repetitions of the runs that have both; ratio is that of the CPU times.

| name | verimon/ix s | CPU s | MB | verimon s | CPU s | MB | ratio | agree |
|---|---|---|---|---|---|---|---|---|
| join-both | 0.24 | 0.241 | 21 | 0.26 | 0.257 | 22 | 1.06 | yes |
| join-one | 0.33 | 0.325 | 21 | 0.33 | 0.333 | 22 | 1.03 | yes |
| join-swap | 0.31 | 0.308 | 21 | 0.32 | 0.319 | 22 | 1.03 | yes |
| join-first | 0.36 | 0.358 | 21 | 0.37 | 0.366 | 22 | 1.02 | yes |
| join-chain3 | 0.29 | 0.293 | 21 | 0.31 | 0.305 | 22 | 1.04 | yes |
| join-chain4 | 0.36 | 0.357 | 21 | 0.37 | 0.369 | 22 | 1.03 | yes |
| join-ternary | 0.22 | 0.223 | 21 | 0.23 | 0.227 | 22 | 1.02 | yes |
| join-self3 | 0.13 | 0.134 | 20 | 0.14 | 0.139 | 21 | 1.04 | yes |
| join-star | 0.27 | 0.270 | 21 | 0.28 | 0.280 | 22 | 1.04 | yes |
| join-rate10 | 0.08 | 0.081 | 20 | 0.08 | 0.084 | 21 | 1.03 | yes |
| join-rate40 | 0.32 | 0.318 | 21 | 0.32 | 0.317 | 22 | 1.00 | yes |
| join-rate80 | 0.67 | 0.671 | 21 | 0.69 | 0.685 | 22 | 1.02 | yes |
| join-dom50 | 0.34 | 0.343 | 21 | 0.35 | 0.347 | 22 | 1.01 | yes |
| join-dom1000 | 0.29 | 0.289 | 21 | 0.29 | 0.285 | 22 | 0.99 | yes |
| tri-base | 0.36 | 0.358 | 21 | 0.35 | 0.348 | 22 | 0.97 | yes |
| tri-dom50 | 0.36 | 0.363 | 21 | 0.37 | 0.372 | 22 | 1.03 | yes |
| tri-uni | 0.14 | 0.137 | 27 | 0.14 | 0.135 | 27 | 0.99 | yes |
| tri-skew | 0.26 | 0.263 | 30 | 0.25 | 0.251 | 29 | 0.95 | yes |
| cyc4-dom50 | 0.46 | 0.460 | 21 | 0.46 | 0.458 | 22 | 1.00 | yes |
| cyc4-uni | 0.54 | 0.543 | 31 | 0.53 | 0.530 | 32 | 0.98 | yes |
| order-cross | 0.05 | 0.050 | 20 | 0.05 | 0.054 | 21 | 1.07 | yes |
| order-window | 0.10 | 0.096 | 24 | 0.10 | 0.098 | 24 | 1.03 | yes |
| andnot-both | 0.27 | 0.274 | 21 | 0.28 | 0.285 | 22 | 1.04 | yes |
| andnot-one | 0.22 | 0.223 | 21 | 0.23 | 0.227 | 22 | 1.02 | yes |
| andnot-swap | 0.32 | 0.321 | 21 | 0.32 | 0.316 | 22 | 0.98 | yes |
| andnot-exists | 0.35 | 0.353 | 21 | 0.36 | 0.356 | 22 | 1.01 | yes |
| andnot-wide | 0.20 | 0.199 | 21 | 0.20 | 0.202 | 22 | 1.01 | yes |
| andnot-chain | 0.35 | 0.349 | 21 | 0.35 | 0.354 | 22 | 1.01 | yes |
| andnot-dom50 | 0.28 | 0.283 | 21 | 0.29 | 0.288 | 22 | 1.02 | yes |
| andnot-dom1000 | 0.29 | 0.287 | 22 | 0.30 | 0.296 | 22 | 1.03 | yes |
| rel-lt | 0.19 | 0.193 | 21 | 0.20 | 0.197 | 21 | 1.02 | yes |
| rel-eq | 0.17 | 0.170 | 21 | 0.17 | 0.174 | 21 | 1.02 | yes |
| rel-const | 0.17 | 0.169 | 21 | 0.18 | 0.177 | 21 | 1.05 | yes |
| rel-notlt | 0.20 | 0.197 | 21 | 0.20 | 0.200 | 21 | 1.01 | yes |
| rel-assign | 0.24 | 0.244 | 21 | 0.24 | 0.243 | 21 | 1.00 | yes |
| rel-assign2 | 0.32 | 0.317 | 21 | 0.32 | 0.319 | 22 | 1.00 | yes |
| rel-joinlt | 0.30 | 0.302 | 21 | 0.31 | 0.314 | 22 | 1.04 | yes |
| rel-two | 0.19 | 0.189 | 21 | 0.19 | 0.187 | 21 | 0.99 | yes |
| or-plain | 0.32 | 0.322 | 21 | 0.33 | 0.328 | 22 | 1.02 | yes |
| or-filtered | 0.30 | 0.300 | 21 | 0.31 | 0.308 | 22 | 1.03 | yes |
| exists-one | 0.23 | 0.233 | 21 | 0.24 | 0.237 | 21 | 1.02 | yes |
| exists-join | 0.29 | 0.288 | 21 | 0.29 | 0.290 | 22 | 1.01 | yes |
| exists-guard | 0.30 | 0.296 | 21 | 0.31 | 0.311 | 22 | 1.05 | yes |
| exists-wide | 0.21 | 0.210 | 21 | 0.21 | 0.211 | 22 | 1.01 | yes |
| prev-unary | 0.11 | 0.110 | 20 | 0.11 | 0.110 | 20 | 1.00 | yes |
| next-unary | 0.11 | 0.108 | 19 | 0.11 | 0.106 | 20 | 0.98 | yes |
| prev-join | 0.23 | 0.234 | 21 | 0.26 | 0.263 | 22 | 1.12 | yes |
| next-join | 0.25 | 0.252 | 21 | 0.26 | 0.261 | 22 | 1.04 | yes |
| prev-first | 0.22 | 0.220 | 21 | 0.22 | 0.219 | 22 | 1.00 | yes |
| prev-join3 | 0.27 | 0.266 | 21 | 0.28 | 0.281 | 22 | 1.06 | yes |
| prev-burst | 0.24 | 0.235 | 21 | 0.26 | 0.257 | 22 | 1.09 | yes |
| next-burst | 0.26 | 0.258 | 21 | 0.27 | 0.274 | 22 | 1.06 | yes |
| once-raw0 | 0.13 | 0.131 | 20 | 0.13 | 0.134 | 20 | 1.02 | yes |
| once-raw5 | 0.18 | 0.178 | 21 | 0.18 | 0.181 | 21 | 1.02 | yes |
| once-raw20 | 0.22 | 0.221 | 21 | 0.23 | 0.225 | 22 | 1.02 | yes |
| once-g1 | 0.45 | 0.446 | 21 | 0.45 | 0.453 | 22 | 1.01 | yes |
| once-g5 | 0.51 | 0.506 | 22 | 0.52 | 0.517 | 23 | 1.02 | yes |
| once-g50 | 0.84 | 0.844 | 25 | 0.83 | 0.833 | 25 | 0.99 | yes |
| once-g500 | 1.45 | 1.451 | 43 | 1.50 | 1.503 | 43 | 1.04 | yes |
| once-g2000 | 1.17 | 1.165 | 93 | 1.19 | 1.187 | 94 | 1.02 | yes |
| once-first5 | 0.48 | 0.477 | 22 | 0.47 | 0.474 | 22 | 0.99 | yes |
| once-first50 | 0.73 | 0.727 | 25 | 0.74 | 0.738 | 25 | 1.02 | yes |
| once-first500 | 1.28 | 1.278 | 45 | 1.27 | 1.266 | 44 | 0.99 | yes |
| once-lb5 | 0.81 | 0.810 | 23 | 0.83 | 0.828 | 24 | 1.02 | yes |
| once-lb500 | 0.73 | 0.734 | 34 | 0.75 | 0.747 | 35 | 1.02 | yes |
| once-inf | 0.88 | 0.879 | 92 | 0.88 | 0.884 | 93 | 1.00 | yes |
| once-infnot | 0.71 | 0.707 | 90 | 0.70 | 0.704 | 89 | 1.00 | yes |
| once-half | 0.76 | 0.758 | 25 | 0.79 | 0.789 | 25 | 1.04 | yes |
| onceex-5 | 0.38 | 0.376 | 22 | 0.39 | 0.389 | 22 | 1.04 | yes |
| onceex-20 | 0.36 | 0.359 | 22 | 0.38 | 0.380 | 23 | 1.06 | yes |
| onceex-50 | 0.38 | 0.376 | 22 | 0.39 | 0.390 | 23 | 1.04 | yes |
| onceex-not5 | 0.41 | 0.405 | 22 | 0.43 | 0.429 | 22 | 1.06 | yes |
| onceex-not50 | 0.39 | 0.388 | 22 | 0.39 | 0.389 | 23 | 1.00 | yes |
| once-rate10 | 0.15 | 0.153 | 22 | 0.16 | 0.159 | 22 | 1.03 | yes |
| once-rate80 | 1.51 | 1.510 | 25 | 1.54 | 1.541 | 25 | 1.02 | yes |
| once-dom50 | 0.61 | 0.609 | 23 | 0.64 | 0.637 | 24 | 1.05 | yes |
| once-dom1000 | 0.58 | 0.582 | 23 | 0.59 | 0.594 | 24 | 1.02 | yes |
| since-bb5 | 0.36 | 0.361 | 21 | 0.37 | 0.368 | 22 | 1.02 | yes |
| since-bb50 | 0.40 | 0.396 | 23 | 0.41 | 0.405 | 24 | 1.02 | yes |
| since-bb500 | 0.40 | 0.400 | 33 | 0.41 | 0.405 | 34 | 1.01 | yes |
| since-u5 | 0.42 | 0.419 | 22 | 0.43 | 0.432 | 22 | 1.03 | yes |
| since-u50 | 0.44 | 0.442 | 23 | 0.46 | 0.459 | 24 | 1.04 | yes |
| since-u500 | 0.43 | 0.434 | 33 | 0.46 | 0.456 | 34 | 1.05 | yes |
| since-nu5 | 0.72 | 0.717 | 23 | 0.72 | 0.718 | 23 | 1.00 | yes |
| since-nu50 | 0.79 | 0.786 | 24 | 0.81 | 0.807 | 25 | 1.03 | yes |
| since-nu500 | 0.83 | 0.826 | 34 | 0.84 | 0.836 | 35 | 1.01 | yes |
| since-nb5 | 0.65 | 0.651 | 22 | 0.65 | 0.650 | 23 | 1.00 | yes |
| since-nb20 | 1.00 | 0.998 | 23 | 1.02 | 1.023 | 24 | 1.02 | yes |
| since-lb | 0.47 | 0.466 | 34 | 0.45 | 0.455 | 36 | 0.98 | yes |
| since-inf | 0.34 | 0.340 | 54 | 0.35 | 0.347 | 55 | 1.02 | yes |
| ev-g1 | 0.42 | 0.420 | 22 | 0.43 | 0.426 | 22 | 1.01 | yes |
| ev-g20 | 0.68 | 0.678 | 24 | 0.71 | 0.705 | 25 | 1.04 | yes |
| ev-g500 | 1.47 | 1.470 | 56 | 1.49 | 1.485 | 56 | 1.01 | yes |
| ev-n1 | 0.46 | 0.456 | 22 | 0.48 | 0.475 | 22 | 1.04 | yes |
| ev-n20 | 0.73 | 0.729 | 24 | 0.75 | 0.750 | 25 | 1.03 | yes |
| ev-n500 | 1.50 | 1.499 | 55 | 1.52 | 1.520 | 56 | 1.01 | yes |
| ev-raw5 | 0.16 | 0.161 | 21 | 0.16 | 0.163 | 21 | 1.01 | yes |
| ev-exists20 | 0.37 | 0.372 | 22 | 0.38 | 0.376 | 23 | 1.01 | yes |
| until-bb5 | 0.37 | 0.367 | 22 | 0.39 | 0.385 | 23 | 1.05 | yes |
| until-bb50 | 0.41 | 0.409 | 23 | 0.43 | 0.425 | 24 | 1.04 | yes |
| until-bb500 | 0.41 | 0.407 | 38 | 0.41 | 0.407 | 38 | 1.00 | yes |
| until-u5 | 0.38 | 0.375 | 22 | 0.38 | 0.383 | 23 | 1.02 | yes |
| until-u50 | 0.43 | 0.425 | 25 | 0.44 | 0.437 | 25 | 1.03 | yes |
| until-nu20 | 0.80 | 0.799 | 24 | 0.83 | 0.829 | 25 | 1.04 | yes |
| burst-n0 | 0.66 | 0.656 | 25 | 0.69 | 0.693 | 26 | 1.06 | yes |
| burst-n2 | 0.94 | 0.936 | 32 | 0.95 | 0.949 | 33 | 1.01 | yes |
| burst-n10 | 1.30 | 1.302 | 46 | 1.28 | 1.275 | 52 | 0.98 | yes |
| burst-p2 | 0.27 | 0.269 | 25 | 0.26 | 0.262 | 25 | 0.97 | yes |
| burst-u1 | 0.40 | 0.400 | 24 | 0.40 | 0.403 | 25 | 1.01 | yes |
| burst-u5 | 0.40 | 0.402 | 29 | 0.40 | 0.404 | 29 | 1.00 | yes |
| burst-uu5 | 0.42 | 0.424 | 33 | 0.44 | 0.438 | 34 | 1.03 | yes |
| burst-once5 | 1.10 | 1.096 | 32 | 1.13 | 1.127 | 33 | 1.03 | yes |
| burst-p3 | 0.42 | 0.424 | 32 | 0.42 | 0.420 | 32 | 0.99 | yes |
| nest-oo5 | 0.49 | 0.494 | 22 | 0.51 | 0.512 | 22 | 1.04 | yes |
| nest-oo20 | 1.18 | 1.183 | 23 | 1.22 | 1.216 | 24 | 1.03 | yes |
| nest-oo50 | 2.00 | 2.000 | 24 | 2.05 | 2.047 | 25 | 1.02 | yes |
| nest-oo500 | 0.38 | 0.376 | 24 | 0.38 | 0.381 | 24 | 1.01 | yes |
| nest-eo | 1.21 | 1.206 | 24 | 1.25 | 1.245 | 24 | 1.03 | yes |
| nest-oe | 1.24 | 1.240 | 24 | 1.26 | 1.264 | 25 | 1.02 | yes |
| nest-so | 1.09 | 1.088 | 24 | 1.11 | 1.112 | 25 | 1.02 | yes |
| nest-notso | 0.58 | 0.578 | 22 | 0.58 | 0.580 | 23 | 1.00 | yes |
| nest-notsince | 0.53 | 0.531 | 23 | 0.54 | 0.544 | 23 | 1.03 | yes |
| nest-notuntil | 0.53 | 0.526 | 23 | 0.53 | 0.532 | 24 | 1.01 | yes |
| nest-pastfut | 1.18 | 1.179 | 28 | 1.22 | 1.216 | 28 | 1.03 | yes |
| agg-cnt | 0.28 | 0.282 | 21 | 0.28 | 0.283 | 22 | 1.00 | yes |
| agg-sum | 0.29 | 0.286 | 21 | 0.29 | 0.291 | 22 | 1.02 | yes |
| agg-min | 0.27 | 0.266 | 21 | 0.26 | 0.264 | 22 | 0.99 | yes |
| agg-max | 0.26 | 0.261 | 21 | 0.27 | 0.265 | 22 | 1.02 | yes |
| agg-avg | 0.37 | 0.372 | 22 | 0.38 | 0.375 | 22 | 1.01 | yes |
| agg-med | 0.40 | 0.395 | 22 | 0.40 | 0.403 | 23 | 1.02 | yes |
| agg-nogroup | 0.17 | 0.165 | 21 | 0.16 | 0.164 | 21 | 0.99 | yes |
| agg-join | 0.33 | 0.332 | 22 | 0.34 | 0.344 | 22 | 1.04 | yes |
| aggonce-cnt5 | 0.59 | 0.589 | 22 | 0.58 | 0.576 | 23 | 0.98 | yes |
| aggonce-cnt50 | 0.85 | 0.849 | 24 | 0.85 | 0.848 | 24 | 1.00 | yes |
| aggonce-cnt500 | 1.24 | 1.236 | 39 | 1.25 | 1.247 | 40 | 1.01 | yes |
| aggonce-sum5 | 0.60 | 0.600 | 22 | 0.60 | 0.599 | 23 | 1.00 | yes |
| aggonce-sum50 | 0.85 | 0.846 | 24 | 0.85 | 0.849 | 24 | 1.00 | yes |
| aggonce-sum500 | 1.26 | 1.262 | 39 | 1.23 | 1.233 | 40 | 0.98 | yes |
| aggonce-min5 | 0.76 | 0.760 | 23 | 0.75 | 0.747 | 23 | 0.98 | yes |
| aggonce-min50 | 1.07 | 1.068 | 26 | 1.09 | 1.090 | 26 | 1.02 | yes |
| aggonce-max50 | 1.05 | 1.050 | 25 | 1.03 | 1.026 | 26 | 0.98 | yes |
| aggonce-avg5 | 1.04 | 1.042 | 22 | 1.04 | 1.036 | 23 | 0.99 | yes |
| aggonce-avg50 | 1.46 | 1.460 | 25 | 1.49 | 1.485 | 25 | 1.02 | yes |
| aggonce-med5 | 1.14 | 1.144 | 23 | 1.16 | 1.155 | 24 | 1.01 | yes |
| aggonce-med20 | 1.63 | 1.630 | 24 | 1.64 | 1.641 | 24 | 1.01 | yes |
| aggonce-c5 | 0.13 | 0.125 | 21 | 0.13 | 0.126 | 21 | 1.00 | yes |
| aggonce-c50 | 0.14 | 0.142 | 22 | 0.14 | 0.141 | 22 | 0.99 | yes |
| aggonce-c500 | 0.14 | 0.139 | 24 | 0.14 | 0.139 | 24 | 1.00 | yes |
| aggonce-c2000 | 0.13 | 0.133 | 27 | 0.13 | 0.133 | 27 | 1.00 | yes |
| aggonce-wide | 0.26 | 0.257 | 22 | 0.25 | 0.254 | 22 | 0.99 | yes |
| aggonce-rate10 | 0.32 | 0.322 | 22 | 0.31 | 0.309 | 23 | 0.96 | yes |
| aggonce-rate80 | 1.25 | 1.253 | 24 | 1.27 | 1.265 | 25 | 1.01 | yes |
| aggonce-dom50 | 0.46 | 0.459 | 23 | 0.47 | 0.467 | 24 | 1.02 | yes |
| aggonce-dom1000 | 1.60 | 1.600 | 24 | 1.56 | 1.555 | 24 | 0.97 | yes |
| aggev-cnt5 | 0.71 | 0.712 | 22 | 0.72 | 0.718 | 23 | 1.01 | yes |
| aggev-sum20 | 0.90 | 0.895 | 23 | 0.89 | 0.891 | 24 | 1.00 | yes |
| aggguard-cnt | 0.39 | 0.393 | 22 | 0.41 | 0.413 | 22 | 1.05 | yes |
| aggguard-sum | 0.69 | 0.692 | 23 | 0.70 | 0.699 | 24 | 1.01 | yes |
| aggguard-not | 0.99 | 0.988 | 23 | 0.99 | 0.986 | 24 | 1.00 | yes |
| let-once | 0.30 | 0.298 | 22 | 0.31 | 0.310 | 22 | 1.04 | yes |
| let-twice | 0.31 | 0.313 | 22 | 0.33 | 0.328 | 22 | 1.05 | yes |
| let-neg | 0.36 | 0.356 | 21 | 0.37 | 0.369 | 22 | 1.04 | yes |
| let-nested | 0.38 | 0.376 | 22 | 0.39 | 0.386 | 22 | 1.03 | yes |
| wide-once5 | 0.20 | 0.195 | 21 | 0.20 | 0.202 | 22 | 1.04 | yes |
| wide-once50 | 0.25 | 0.248 | 23 | 0.26 | 0.257 | 23 | 1.04 | yes |
| wide-once500 | 0.38 | 0.377 | 28 | 0.39 | 0.386 | 29 | 1.02 | yes |
| wide-first | 0.25 | 0.252 | 23 | 0.26 | 0.255 | 23 | 1.01 | yes |
| wide-ev | 0.22 | 0.223 | 22 | 0.23 | 0.232 | 22 | 1.04 | yes |
| wide-since | 0.17 | 0.169 | 22 | 0.17 | 0.171 | 22 | 1.01 | yes |
| wide-until | 0.18 | 0.176 | 22 | 0.18 | 0.177 | 22 | 1.00 | yes |
| wide-oncejoin | 0.45 | 0.445 | 22 | 0.46 | 0.462 | 23 | 1.04 | yes |
| long-g10 | 0.56 | 0.558 | 22 | 0.59 | 0.586 | 22 | 1.05 | yes |
| long-g100 | 0.79 | 0.789 | 23 | 0.83 | 0.826 | 24 | 1.05 | yes |
| long-g1000 | 1.43 | 1.427 | 31 | 1.46 | 1.455 | 32 | 1.02 | yes |
| long-g10000 | 1.40 | 1.401 | 96 | 1.42 | 1.418 | 97 | 1.01 | yes |
| long-first100 | 0.77 | 0.774 | 23 | 0.79 | 0.792 | 24 | 1.02 | yes |
| long-first10000 | 1.20 | 1.198 | 96 | 1.23 | 1.226 | 94 | 1.02 | yes |
| long-ev100 | 0.92 | 0.916 | 24 | 0.94 | 0.941 | 24 | 1.03 | yes |
| long-ev1000 | 1.67 | 1.672 | 38 | 1.68 | 1.680 | 37 | 1.00 | yes |
| long-since100 | 0.42 | 0.420 | 22 | 0.45 | 0.447 | 23 | 1.06 | yes |
| long-cnt100 | 0.28 | 0.276 | 22 | 0.28 | 0.277 | 22 | 1.01 | yes |
| long-cnt10000 | 0.26 | 0.260 | 34 | 0.26 | 0.263 | 34 | 1.01 | yes |
| long-sum100 | 2.37 | 2.369 | 23 | 2.38 | 2.377 | 24 | 1.00 | yes |
| pol-p2 | 0.28 | 0.278 | 22 | 0.29 | 0.286 | 22 | 1.03 | yes |
| pol-p3 | 0.45 | 0.447 | 23 | 0.46 | 0.457 | 23 | 1.02 | yes |
| pol-unmatched | 1.09 | 1.094 | 25 | 1.11 | 1.105 | 25 | 1.01 | yes |
| pol-chain | 0.61 | 0.611 | 22 | 0.63 | 0.631 | 23 | 1.03 | yes |
| pol-threshold | 0.55 | 0.548 | 25 | 0.54 | 0.542 | 25 | 0.99 | yes |
| pol-sumfilter | 0.61 | 0.607 | 24 | 0.60 | 0.600 | 25 | 0.99 | yes |
| pol-repeat | 0.51 | 0.506 | 23 | 0.52 | 0.523 | 23 | 1.03 | yes |
| pol-sincefut | 1.08 | 1.079 | 28 | 1.11 | 1.107 | 28 | 1.03 | yes |
| pol-sincefutb | 1.33 | 1.331 | 42 | 1.30 | 1.303 | 44 | 0.98 | yes |
| pol-let | 0.31 | 0.314 | 22 | 0.33 | 0.325 | 22 | 1.04 | yes |
| match-p1 | 0.26 | 0.260 | 22 | 0.27 | 0.275 | 22 | 1.06 | yes |
| match-p50 | 0.30 | 0.301 | 21 | 0.32 | 0.316 | 22 | 1.05 | yes |
| match-palt | 0.36 | 0.362 | 22 | 0.38 | 0.376 | 22 | 1.04 | yes |
| match-pseq | 0.32 | 0.317 | 21 | 0.32 | 0.322 | 22 | 1.01 | yes |
| match-pstar | 0.40 | 0.397 | 22 | 0.41 | 0.409 | 22 | 1.03 | yes |
| match-f1 | 0.30 | 0.302 | 22 | 0.30 | 0.302 | 23 | 1.00 | yes |
| match-falt | 0.40 | 0.402 | 23 | 0.41 | 0.413 | 23 | 1.03 | yes |
| match-fseq | 0.32 | 0.316 | 22 | 0.32 | 0.324 | 23 | 1.03 | yes |
| match-fburst | 0.52 | 0.519 | 29 | 0.53 | 0.529 | 28 | 1.02 | yes |
| match-pnarrow | 0.26 | 0.260 | 21 | 0.26 | 0.258 | 22 | 0.99 | yes |
| match-pcnt | 0.12 | 0.121 | 20 | 0.12 | 0.120 | 21 | 1.00 | yes |
| atrig-5 | 0.36 | 0.363 | 21 | 0.37 | 0.366 | 22 | 1.01 | yes |
| atrig-50 | 0.39 | 0.392 | 23 | 0.38 | 0.383 | 24 | 0.98 | yes |
| atrig-lb | 0.56 | 0.563 | 22 | 0.57 | 0.573 | 23 | 1.02 | yes |
| atrig-inf | 0.37 | 0.371 | 55 | 0.37 | 0.370 | 56 | 1.00 | yes |
| atrig-narrow | 0.39 | 0.391 | 21 | 0.40 | 0.396 | 22 | 1.01 | yes |
| atrig-hist | 0.25 | 0.248 | 22 | 0.26 | 0.258 | 22 | 1.04 | yes |
| arel-5 | 0.37 | 0.369 | 22 | 0.38 | 0.380 | 23 | 1.03 | yes |
| arel-20 | 0.41 | 0.413 | 23 | 0.42 | 0.416 | 23 | 1.01 | yes |
| arel-lb | 0.58 | 0.583 | 23 | 0.60 | 0.599 | 24 | 1.03 | yes |
| arel-narrow | 0.43 | 0.432 | 22 | 0.44 | 0.442 | 23 | 1.02 | yes |
| arel-b5 | 0.35 | 0.349 | 22 | 0.36 | 0.355 | 23 | 1.02 | yes |
| arel-neg | 0.88 | 0.883 | 99 | 0.90 | 0.895 | 100 | 1.01 | yes |
| arel-alpha | 0.95 | 0.953 | 24 | 0.98 | 0.977 | 25 | 1.03 | yes |
| arel-always | 0.28 | 0.281 | 22 | 0.29 | 0.287 | 23 | 1.02 | yes |
| frz-now | 0.03 | 0.025 | 20 | 0.03 | 0.026 | 21 | 1.00 | yes |
| frz-once5 | 0.05 | 0.055 | 22 | 0.06 | 0.055 | 22 | 1.02 | yes |
| frz-once20 | 0.08 | 0.084 | 23 | 0.08 | 0.083 | 23 | 1.00 | yes |
| frz-once100 | 0.14 | 0.136 | 28 | 0.13 | 0.135 | 29 | 0.99 | yes |
| frz-onceinf | 0.13 | 0.128 | 31 | 0.13 | 0.130 | 31 | 1.01 | yes |
| frz-oncelb | 0.06 | 0.061 | 22 | 0.06 | 0.062 | 22 | 1.02 | yes |
| frz-prev | 0.02 | 0.024 | 20 | 0.02 | 0.025 | 21 | 1.04 | yes |
| frz-sincelb | 0.05 | 0.046 | 22 | 0.05 | 0.046 | 22 | 1.02 | yes |
| frz-evlb | 0.06 | 0.055 | 22 | 0.06 | 0.056 | 22 | 1.02 | yes |
| frz-untillb | 0.03 | 0.034 | 21 | 0.03 | 0.035 | 21 | 1.02 | yes |
| frz-lagphi | 0.08 | 0.079 | 24 | 0.08 | 0.082 | 25 | 1.05 | yes |
| frz-neglag | 0.18 | 0.180 | 28 | 0.18 | 0.180 | 28 | 1.00 | yes |
| frz-sincelag | 0.15 | 0.149 | 26 | 0.15 | 0.148 | 27 | 0.99 | yes |
| frz-neglag30 | 0.08 | 0.084 | 25 | 0.08 | 0.085 | 26 | 1.00 | yes |
| frz-sincelag30 | 0.18 | 0.179 | 26 | 0.18 | 0.179 | 27 | 1.00 | yes |
| frz-next | 0.03 | 0.025 | 20 | 0.03 | 0.025 | 21 | 1.02 | yes |
| frz-ev5 | 0.05 | 0.054 | 21 | 0.05 | 0.055 | 22 | 1.02 | yes |
| frz-since | 0.04 | 0.043 | 22 | 0.04 | 0.043 | 22 | 1.01 | yes |
| frz-until | 0.02 | 0.025 | 21 | 0.02 | 0.025 | 21 | 1.01 | yes |
| frz-tbody | 0.05 | 0.047 | 22 | 0.05 | 0.050 | 22 | 1.05 | yes |
| frz-nested | 0.03 | 0.033 | 21 | 0.04 | 0.035 | 22 | 1.06 | yes |
| frz-binary | 0.06 | 0.058 | 22 | 0.06 | 0.059 | 23 | 1.01 | yes |
| frz-agg | 0.07 | 0.072 | 22 | 0.07 | 0.075 | 23 | 1.03 | yes |
| frz-exists | 0.04 | 0.043 | 21 | 0.04 | 0.042 | 21 | 0.99 | yes |
| frz-outer | 0.04 | 0.043 | 21 | 0.04 | 0.044 | 22 | 1.02 | yes |
| frz-len250 | 0.04 | 0.043 | 22 | 0.04 | 0.043 | 22 | 1.00 | yes |
| frz-len1000 | 0.14 | 0.142 | 23 | 0.15 | 0.150 | 24 | 1.05 | yes |
| frz-now250 | 0.02 | 0.016 | 20 | 0.02 | 0.016 | 21 | 1.03 | yes |
| frz-now1000 | 0.04 | 0.039 | 20 | 0.04 | 0.041 | 21 | 1.05 | yes |
| frz-relnest | 0.62 | 0.615 | 33 | 0.62 | 0.616 | 33 | 1.00 | yes |
| frzrw-once | 0.20 | 0.200 | 21 | 0.20 | 0.201 | 22 | 1.00 | yes |
| frzrw-once20 | 0.19 | 0.194 | 21 | 0.20 | 0.195 | 22 | 1.01 | yes |
| frzrw-oncelb | 0.41 | 0.410 | 24 | 0.41 | 0.405 | 25 | 0.99 | yes |
| frzrw-once2 | 0.29 | 0.293 | 22 | 0.30 | 0.301 | 22 | 1.03 | yes |
| frzrw-sincer | 0.20 | 0.203 | 21 | 0.20 | 0.203 | 22 | 1.00 | yes |
| frzrw-sincelb | 0.77 | 0.771 | 23 | 0.79 | 0.786 | 22 | 1.02 | yes |
| frzrw-ev | 0.21 | 0.206 | 22 | 0.21 | 0.212 | 22 | 1.03 | yes |
| frzrw-untilr | 0.21 | 0.210 | 22 | 0.21 | 0.212 | 22 | 1.01 | yes |
| frzrw-negs | 0.47 | 0.467 | 22 | 0.48 | 0.479 | 22 | 1.03 | yes |
| frzrw-ors | 0.41 | 0.406 | 22 | 0.42 | 0.416 | 22 | 1.02 | yes |
| frzrw-large | 0.54 | 0.541 | 51 | 0.55 | 0.552 | 52 | 1.02 | yes |
| rst-since1 | 0.45 | 0.447 | 22 | 0.46 | 0.461 | 23 | 1.03 | yes |
| rst-until1 | 0.37 | 0.365 | 22 | 0.38 | 0.382 | 22 | 1.05 | yes |
| rst-since1-o | 0.20 | 0.198 | 22 | 0.21 | 0.210 | 23 | 1.06 | yes |
| rst-since1-r | 0.47 | 0.466 | 22 | 0.48 | 0.483 | 23 | 1.04 | yes |
| rst-since0-o | 0.21 | 0.206 | 22 | 0.22 | 0.216 | 22 | 1.05 | yes |
| rst-since0-r | 0.42 | 0.421 | 22 | 0.44 | 0.441 | 22 | 1.05 | yes |
| rst-since0-c | 0.31 | 0.311 | 24 | 0.32 | 0.322 | 25 | 1.03 | yes |
| rst-since0-d | 0.43 | 0.428 | 22 | 0.45 | 0.451 | 22 | 1.05 | yes |
| rst-until0-o | 0.24 | 0.238 | 22 | 0.25 | 0.246 | 22 | 1.04 | yes |
| inf-since | 0.40 | 0.401 | 54 | 0.41 | 0.412 | 55 | 1.03 | yes |
| inf-sincelb | 0.36 | 0.364 | 54 | 0.37 | 0.372 | 54 | 1.02 | yes |
| inf-negsince | 1.28 | 1.275 | 81 | 1.31 | 1.309 | 82 | 1.03 | yes |
| inf-prev | 0.27 | 0.265 | 21 | 0.28 | 0.280 | 22 | 1.06 | yes |
| inf-agg | 0.98 | 0.977 | 89 | 0.99 | 0.987 | 93 | 1.01 | yes |
| der-implies | 0.32 | 0.321 | 22 | 0.34 | 0.341 | 22 | 1.06 | yes |
| der-forall | 0.26 | 0.255 | 21 | 0.26 | 0.258 | 22 | 1.01 | yes |
| der-true | 0.21 | 0.205 | 21 | 0.21 | 0.210 | 22 | 1.02 | yes |
| der-false | 0.28 | 0.278 | 21 | 0.29 | 0.289 | 22 | 1.04 | yes |
| der-guardhist | 0.50 | 0.499 | 22 | 0.50 | 0.501 | 22 | 1.01 | yes |
| der-guardalw | 0.51 | 0.513 | 22 | 0.52 | 0.523 | 22 | 1.02 | yes |
| term-mul | 0.26 | 0.256 | 21 | 0.26 | 0.257 | 21 | 1.00 | yes |
| term-mod | 0.25 | 0.252 | 21 | 0.25 | 0.253 | 21 | 1.00 | yes |
| term-div | 0.24 | 0.238 | 21 | 0.25 | 0.245 | 21 | 1.03 | yes |
| term-neg | 0.24 | 0.241 | 21 | 0.24 | 0.242 | 21 | 1.01 | yes |
| term-i2f | 0.32 | 0.316 | 21 | 0.33 | 0.329 | 21 | 1.04 | yes |
| term-f2i | 0.24 | 0.237 | 21 | 0.24 | 0.241 | 21 | 1.01 | yes |
| term-modfilt | 0.18 | 0.183 | 21 | 0.18 | 0.184 | 21 | 1.01 | yes |
| term-chain | 0.28 | 0.283 | 21 | 0.30 | 0.296 | 22 | 1.05 | yes |
| term-tp | 0.24 | 0.242 | 21 | 0.25 | 0.249 | 22 | 1.03 | yes |
| term-ts | 0.23 | 0.227 | 21 | 0.23 | 0.230 | 22 | 1.01 | yes |
| agg-avgonce | 1.48 | 1.483 | 23 | 1.49 | 1.494 | 24 | 1.01 | yes |
| agg-medonce | 2.15 | 2.153 | 26 | 2.13 | 2.125 | 26 | 0.99 | yes |
| agg-since | 0.62 | 0.620 | 22 | 0.62 | 0.620 | 23 | 1.00 | yes |
| agg-until | 0.62 | 0.614 | 22 | 0.62 | 0.616 | 23 | 1.00 | yes |
| agg-avgev | 1.64 | 1.644 | 23 | 1.67 | 1.665 | 24 | 1.01 | yes |
| agg-minev | 1.18 | 1.179 | 24 | 1.17 | 1.170 | 24 | 0.99 | yes |
| agg-nested | 0.75 | 0.753 | 23 | 0.75 | 0.749 | 23 | 0.99 | yes |
| agg-exists | 0.39 | 0.390 | 22 | 0.40 | 0.396 | 22 | 1.02 | yes |
| agg-empty | 0.18 | 0.179 | 21 | 0.18 | 0.181 | 21 | 1.01 | yes |
| agg-float | 0.55 | 0.547 | 22 | 0.55 | 0.550 | 22 | 1.01 | yes |
| trig-plain | 0.31 | 0.311 | 21 | 0.32 | 0.319 | 22 | 1.03 | yes |
| trig-neg | 0.34 | 0.338 | 21 | 0.34 | 0.344 | 22 | 1.02 | yes |
| trig-inf | 0.32 | 0.322 | 41 | 0.32 | 0.324 | 41 | 1.01 | yes |
| rel-plain | 0.29 | 0.290 | 22 | 0.30 | 0.303 | 22 | 1.04 | yes |
| rel-neg | 0.38 | 0.378 | 22 | 0.39 | 0.386 | 22 | 1.02 | yes |
| lp-reach | 0.22 | 0.221 | 22 | 0.23 | 0.230 | 22 | 1.04 | yes |
| lp-reach5 | 0.21 | 0.213 | 22 | 0.22 | 0.223 | 22 | 1.05 | yes |
| lp-once | 0.37 | 0.367 | 22 | 0.38 | 0.377 | 22 | 1.03 | yes |
| lp-count | 0.33 | 0.327 | 22 | 0.35 | 0.342 | 22 | 1.05 | yes |
| lp-chain | 1.88 | 1.882 | 34 | 1.89 | 1.887 | 34 | 1.00 | yes |
| der-hist5 | 0.26 | 0.255 | 21 | 0.26 | 0.256 | 22 | 1.01 | yes |
| der-hist20 | 0.10 | 0.102 | 21 | 0.10 | 0.102 | 21 | 1.01 | yes |
| der-always5 | 0.26 | 0.262 | 21 | 0.26 | 0.262 | 22 | 1.00 | yes |
| der-equiv | 0.29 | 0.286 | 22 | 0.31 | 0.314 | 22 | 1.10 | yes |
| vm-frztrig | 0.21 | 0.205 | 21 | 0.21 | 0.210 | 22 | 1.02 | yes |
| vm-frzrel | 0.21 | 0.213 | 22 | 0.22 | 0.224 | 22 | 1.05 | yes |
| probe-once50-c | 0.23 | 0.229 | 24 | 0.23 | 0.232 | 24 | 1.01 | yes |
| probe-once-c | 0.15 | 0.150 | 39 | 0.15 | 0.150 | 40 | 1.00 | yes |
| probe-once-b | 0.18 | 0.178 | 39 | 0.18 | 0.177 | 40 | 1.00 | yes |
| probe-once-eq | 0.13 | 0.125 | 35 | 0.13 | 0.130 | 35 | 1.04 | yes |
| probe-since-c | 0.19 | 0.189 | 44 | 0.19 | 0.190 | 44 | 1.00 | yes |
| probe-ev50-c | 0.23 | 0.234 | 25 | 0.24 | 0.237 | 25 | 1.01 | yes |
| probe-let-c | 0.14 | 0.142 | 39 | 0.15 | 0.145 | 40 | 1.02 | yes |
| lr-tc-c100 | 0.02 | 0.021 | 22 | 0.02 | 0.020 | 22 | 0.94 | yes |
| lr-tc-c200 | 0.07 | 0.072 | 29 | 0.07 | 0.071 | 29 | 1.00 | yes |
| lr-tc-c400 | 0.31 | 0.308 | 58 | 0.31 | 0.314 | 60 | 1.02 | yes |
| lr-tc-rand | 0.04 | 0.040 | 24 | 0.04 | 0.039 | 24 | 0.98 | yes |
| lr-tcl-c400 | 0.25 | 0.254 | 46 | 0.25 | 0.254 | 47 | 1.00 | yes |
| lr-tcl-rand | 0.03 | 0.033 | 23 | 0.03 | 0.033 | 24 | 0.98 | yes |
| lr-tc2-c100 | 0.02 | 0.022 | 22 | 0.02 | 0.021 | 22 | 0.97 | yes |
| lr-tc2-rand | 0.04 | 0.040 | 24 | 0.04 | 0.039 | 24 | 0.99 | yes |
| lr-tc2-c400 | 0.31 | 0.312 | 59 | 0.31 | 0.311 | 60 | 1.00 | yes |
| lr-tc2r-c100 | 0.02 | 0.021 | 22 | 0.02 | 0.020 | 22 | 0.95 | yes |
| lr-tc2-iso | 0.90 | 0.896 | 113 | 0.89 | 0.892 | 114 | 1.00 | yes |
| lr-cosucc-c100 | 2.33 | 2.328 | 299 | 2.24 | 2.236 | 300 | 0.96 | yes |
| lr-tc3-c100 | 1.61 | 1.608 | 231 | 1.55 | 1.551 | 231 | 0.96 | yes |
| lr-const-c400 | 0.32 | 0.316 | 55 | 0.31 | 0.313 | 56 | 0.99 | yes |
| lr-const-rand | 0.04 | 0.040 | 23 | 0.04 | 0.039 | 24 | 0.99 | yes |
| lr-tc-grow | 0.01 | 0.009 | 20 | 0.01 | 0.009 | 21 | 1.05 | yes |
| lr-reach-grow | 0.64 | 0.642 | 36 | 0.64 | 0.637 | 40 | 0.99 | yes |
| lr-reach2-grow | 0.64 | 0.643 | 39 | 0.65 | 0.650 | 37 | 1.01 | yes |
| lr-reach1-c4000 | 0.03 | 0.026 | 22 | 0.03 | 0.027 | 23 | 1.03 | yes |
| lr-reach1l-c4000 | 0.03 | 0.028 | 23 | 0.03 | 0.027 | 23 | 0.98 | yes |
| lr-reach1-gchain | 0.18 | 0.181 | 23 | 0.20 | 0.202 | 24 | 1.12 | yes |
| lr-reach1-let | 0.18 | 0.179 | 23 | 0.19 | 0.193 | 24 | 1.08 | yes |
| cstr-once50 | 1.19 | 1.194 | 23 | 1.22 | 1.215 | 23 | 1.02 | yes |
| cstr-once50-in | 1.15 | 1.150 | 22 | 1.18 | 1.181 | 23 | 1.03 | yes |
| cstr-gonce50 | 0.58 | 0.582 | 24 | 0.59 | 0.587 | 24 | 1.01 | yes |
| cstr-since20 | 0.31 | 0.309 | 22 | 0.32 | 0.315 | 23 | 1.02 | yes |
| cstr-until20 | 0.30 | 0.299 | 22 | 0.30 | 0.295 | 23 | 0.99 | yes |
| cstr-burst-u5 | 0.38 | 0.379 | 25 | 0.39 | 0.385 | 25 | 1.02 | yes |
| ceq-once50 | 0.19 | 0.194 | 22 | 0.20 | 0.200 | 22 | 1.03 | yes |
| ceq-once50-in | 0.18 | 0.184 | 21 | 0.19 | 0.194 | 22 | 1.05 | yes |
| ceq-twice50 | 0.12 | 0.121 | 20 | 0.13 | 0.125 | 21 | 1.03 | yes |
| ceq-since20 | 0.19 | 0.188 | 21 | 0.19 | 0.192 | 22 | 1.02 | yes |
| ceq-ev5 | 0.18 | 0.177 | 21 | 0.18 | 0.182 | 22 | 1.03 | yes |
| ceq-join | 0.24 | 0.242 | 22 | 0.25 | 0.249 | 22 | 1.03 | yes |
| ceq-varvar50 | 0.19 | 0.188 | 21 | 0.19 | 0.189 | 22 | 1.01 | yes |
| state-flat | 0.08 | 0.084 | 30 | 0.09 | 0.086 | 31 | 1.02 | yes |
| state-flat-f | 0.49 | 0.485 | 26 | 0.48 | 0.481 | 26 | 0.99 | yes |
| state-flat-m | 0.37 | 0.367 | 28 | 0.38 | 0.375 | 29 | 1.02 | yes |
| state-fraud | 0.12 | 0.116 | 33 | 0.12 | 0.116 | 33 | 1.00 | yes |
| state-fraud-f | 0.59 | 0.586 | 26 | 0.60 | 0.599 | 26 | 1.02 | yes |
| state-fraud-m | 0.51 | 0.507 | 28 | 0.51 | 0.511 | 28 | 1.01 | yes |
| state-ev | 0.12 | 0.116 | 35 | 0.12 | 0.120 | 36 | 1.03 | yes |
| state-since | 0.12 | 0.115 | 34 | 0.11 | 0.110 | 33 | 0.96 | yes |
| state-or | 0.11 | 0.109 | 30 | 0.10 | 0.095 | 30 | 0.87 | yes |
| state-or-f | 0.58 | 0.575 | 26 | 0.57 | 0.567 | 27 | 0.99 | yes |
| state-prev | 0.08 | 0.082 | 31 | 0.09 | 0.086 | 31 | 1.06 | yes |
| state-sel | 0.09 | 0.094 | 32 | 0.09 | 0.093 | 32 | 0.99 | yes |
| state-swap | 0.09 | 0.085 | 31 | 0.09 | 0.087 | 31 | 1.02 | yes |
| state-perm | 0.14 | 0.141 | 29 | 0.14 | 0.142 | 31 | 1.01 | yes |
| state-perm-f | 0.66 | 0.659 | 26 | 0.65 | 0.654 | 28 | 0.99 | yes |
| state-both | 0.17 | 0.165 | 30 | 0.16 | 0.161 | 30 | 0.98 | yes |
| state-neg | 0.12 | 0.117 | 33 | 0.10 | 0.102 | 31 | 0.87 | yes |
| state-neg-f | 0.56 | 0.556 | 27 | 0.56 | 0.557 | 27 | 1.00 | yes |
| state-negwin | 0.17 | 0.166 | 37 | 0.11 | 0.105 | 31 | 0.63 | yes |
| state-negflat | 0.09 | 0.087 | 31 | 0.09 | 0.086 | 31 | 0.98 | yes |
| state-semi | 0.63 | 0.626 | 39 | 0.69 | 0.689 | 39 | 1.10 | yes |
| state-two | 0.89 | 0.890 | 28 | 0.97 | 0.967 | 28 | 1.09 | yes |
| state-two-f | 0.87 | 0.869 | 28 | 0.90 | 0.895 | 28 | 1.03 | yes |
| state-three | 0.20 | 0.203 | 34 | 0.20 | 0.203 | 34 | 1.00 | yes |
| state-tri | 0.60 | 0.596 | 31 | 0.62 | 0.616 | 32 | 1.03 | yes |
| state-letpast | 0.09 | 0.085 | 30 | 0.09 | 0.087 | 30 | 1.02 | yes |
| state-letpast-m | 0.37 | 0.371 | 58 | 0.26 | 0.261 | 51 | 0.70 | yes |
| state-alt | 0.95 | 0.948 | 37 | 0.98 | 0.978 | 38 | 1.03 | yes |
| state-alt-idle | 0.50 | 0.501 | 37 | 0.49 | 0.493 | 38 | 0.98 | yes |
| state-jitter | 0.49 | 0.490 | 24 | 0.49 | 0.493 | 24 | 1.01 | yes |
| state-sat | 0.95 | 0.945 | 116 | 0.95 | 0.946 | 116 | 1.00 | yes |
| state-sat-semi | 0.81 | 0.810 | 120 | 0.81 | 0.805 | 121 | 0.99 | yes |
| state-ex | 0.16 | 0.159 | 32 | 0.16 | 0.164 | 32 | 1.03 | yes |
| state-notex | 0.16 | 0.164 | 31 | 0.17 | 0.165 | 32 | 1.01 | yes |
| state-notex-f | 0.79 | 0.792 | 26 | 0.79 | 0.794 | 27 | 1.00 | yes |
| state-ex-sel | 0.17 | 0.166 | 33 | 0.17 | 0.170 | 33 | 1.03 | yes |
| state-assign | 0.14 | 0.137 | 30 | 0.14 | 0.140 | 31 | 1.02 | yes |
| state-orwins | 2.55 | 2.546 | 50 | 0.15 | 0.151 | 39 | 0.06 | yes |
| state-negwins | 3.75 | 3.747 | 48 | 0.15 | 0.154 | 37 | 0.04 | yes |
| state-ornest | 2.07 | 2.067 | 40 | 0.15 | 0.147 | 31 | 0.07 | yes |
| state-orwhole | 3.62 | 3.616 | 33 | 3.51 | 3.506 | 33 | 0.97 | yes |
| state-idle-key | 0.13 | 0.131 | 38 | 0.14 | 0.135 | 39 | 1.03 | yes |
