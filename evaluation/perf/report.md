# Performance suite: verimon/old vs verimon vs verimon/main

395 formulas, 38 families; two interleaved runs of 3 repetitions each (best of), and 15 further repetitions of 12 formulas, timeout 5 s per run, one worker; wall time 4657 s together. The version `verimon/prev` ran interleaved with `verimon` alone, also in two runs (2467 s); its comparison is the last part.

## Floors and net times

A formula's floor is the CPU time of a formula that reads the same log and the events of the same predicates and outputs nothing; net = CPU time - floor is what its operators cost (net times below 0.05 s are mostly noise).

| floor | formula | verimon/old CPU s | verimon CPU s | verimon/main CPU s | formulas |
|---|---|---|---|---|---|
| floor~altidle~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.079 | 0.072 | 0.073 | 1 |
| floor~altidle~none | `FALSE` | 0.030 | 0.022 | 0.023 | 0 |
| floor~alt~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.080 | 0.073 | 0.075 | 1 |
| floor~alt~none | `FALSE` | 0.031 | 0.024 | 0.024 | 0 |
| floor~base~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.213 | 0.164 | 0.166 | 60 |
| floor~base~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.293 | 0.239 | 0.246 | 79 |
| floor~base~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.309 | 0.254 | 0.261 | 35 |
| floor~base~A+B+C+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.333 | 0.283 | 0.293 | 1 |
| floor~base~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.316 | 0.266 | 0.271 | 6 |
| floor~base~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.229 | 0.178 | 0.180 | 26 |
| floor~base~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.236 | 0.187 | 0.189 | 3 |
| floor~base~B | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.214 | 0.164 | 0.167 | 1 |
| floor~base~B+C | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.231 | 0.179 | 0.181 | 10 |
| floor~base~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.151 | 0.102 | 0.102 | 12 |
| floor~base~D | `(EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.157 | 0.111 | 0.112 | 10 |
| floor~base~none | `FALSE` | 0.132 | 0.087 | 0.086 | 0 |
| floor~burst~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.295 | 0.239 | 0.244 | 11 |
| floor~burst~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.311 | 0.254 | 0.259 | 2 |
| floor~burst~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.236 | 0.181 | 0.183 | 1 |
| floor~burst~none | `FALSE` | 0.137 | 0.090 | 0.089 | 0 |
| floor~chain100~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 0.005 | 5 |
| floor~chain100~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~chain200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.006 | 0.005 | 1 |
| floor~chain200~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~chain4000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.007 | 0.010 | 0.009 | 2 |
| floor~chain4000~none | `FALSE` | 0.004 | 0.006 | 0.006 | 0 |
| floor~chain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.005 | 4 |
| floor~chain400~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~dom1000~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.211 | 0.159 | 0.162 | 1 |
| floor~dom1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.288 | 0.231 | 0.240 | 3 |
| floor~dom1000~none | `FALSE` | 0.129 | 0.085 | 0.084 | 0 |
| floor~dom50~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.204 | 0.156 | 0.159 | 3 |
| floor~dom50~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.281 | 0.231 | 0.238 | 5 |
| floor~dom50~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.143 | 0.096 | 0.095 | 1 |
| floor~dom50~none | `FALSE` | 0.123 | 0.078 | 0.078 | 0 |
| floor~fast~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.107 | 0.086 | 0.088 | 1 |
| floor~fast~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.159 | 0.137 | 0.141 | 5 |
| floor~fast~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.162 | 0.141 | 0.146 | 1 |
| floor~fast~none | `FALSE` | 0.057 | 0.040 | 0.040 | 0 |
| floor~gchain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 2 |
| floor~gchain400~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~grow~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 3 |
| floor~grow~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~iso100k~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.113 | 0.099 | 0.105 | 1 |
| floor~iso100k~none | `FALSE` | 0.026 | 0.021 | 0.020 | 0 |
| floor~jitter~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.064 | 0.055 | 0.055 | 1 |
| floor~jitter~none | `FALSE` | 0.029 | 0.023 | 0.022 | 0 |
| floor~long~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.259 | 0.198 | 0.198 | 3 |
| floor~long~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.339 | 0.282 | 0.282 | 6 |
| floor~long~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.296 | 0.234 | 0.232 | 1 |
| floor~long~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.214 | 0.150 | 0.149 | 2 |
| floor~long~none | `FALSE` | 0.177 | 0.116 | 0.116 | 0 |
| floor~mid~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.043 | 0.038 | 0.039 | 2 |
| floor~mid~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.043 | 0.039 | 0.039 | 1 |
| floor~mid~none | `FALSE` | 0.019 | 0.016 | 0.017 | 0 |
| floor~miss~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.040 | 0.034 | 0.034 | 1 |
| floor~miss~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.053 | 0.045 | 0.047 | 1 |
| floor~miss~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.056 | 0.048 | 0.050 | 1 |
| floor~miss~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.042 | 0.035 | 0.037 | 4 |
| floor~miss~none | `FALSE` | 0.025 | 0.019 | 0.019 | 0 |
| floor~rand200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 0.005 | 4 |
| floor~rand200~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~rate10~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.062 | 0.050 | 0.051 | 1 |
| floor~rate10~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.082 | 0.071 | 0.072 | 2 |
| floor~rate10~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.088 | 0.077 | 0.078 | 1 |
| floor~rate10~none | `FALSE` | 0.042 | 0.030 | 0.030 | 0 |
| floor~rate20~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.151 | 0.125 | 0.127 | 4 |
| floor~rate20~none | `FALSE` | 0.073 | 0.049 | 0.048 | 0 |
| floor~rate80~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.418 | 0.322 | 0.328 | 1 |
| floor~rate80~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.582 | 0.481 | 0.493 | 2 |
| floor~rate80~none | `FALSE` | 0.251 | 0.162 | 0.161 | 0 |
| floor~satur~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.270 | 0.237 | 0.244 | 1 |
| floor~satur~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.270 | 0.234 | 0.243 | 1 |
| floor~satur~none | `FALSE` | 0.092 | 0.062 | 0.062 | 0 |
| floor~skew2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.025 | 0.026 | 0.026 | 1 |
| floor~skew2000~none | `FALSE` | 0.012 | 0.011 | 0.011 | 0 |
| floor~slow~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.016 | 0.015 | 0.016 | 1 |
| floor~slow~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.016 | 0.017 | 0.017 | 15 |
| floor~slow~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.018 | 0.019 | 0.018 | 6 |
| floor~slow~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.016 | 0.016 | 0.016 | 1 |
| floor~slow~none | `FALSE` | 0.009 | 0.011 | 0.010 | 0 |
| floor~tp1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.054 | 0.047 | 0.048 | 1 |
| floor~tp1000~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.057 | 0.051 | 0.052 | 1 |
| floor~tp1000~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.043 | 0.036 | 0.036 | 2 |
| floor~tp1000~none | `FALSE` | 0.026 | 0.019 | 0.020 | 0 |
| floor~tp250~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.018 | 0.019 | 0.018 | 2 |
| floor~tp250~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.014 | 0.014 | 0.014 | 4 |
| floor~tp250~none | `FALSE` | 0.010 | 0.010 | 0.010 | 0 |
| floor~tp500~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.030 | 0.028 | 0.028 | 1 |
| floor~tp500~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.031 | 0.029 | 0.030 | 3 |
| floor~tp500~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.024 | 0.022 | 0.022 | 18 |
| floor~tp500~none | `FALSE` | 0.015 | 0.013 | 0.013 | 0 |
| floor~uni2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.026 | 0.026 | 0.026 | 2 |
| floor~uni2000~none | `FALSE` | 0.012 | 0.011 | 0.011 | 0 |

verimon/old: the floor is a median 52% of a formula's CPU time; more than half on 189 of 365 formulas, more than 80% on 68; the net time is at least 0.05 s on 296.

verimon: the floor is a median 50% of a formula's CPU time; more than half on 196 of 395 formulas, more than 80% on 71; the net time is at least 0.05 s on 305.

verimon/main: the floor is a median 49% of a formula's CPU time; more than half on 194 of 394 formulas, more than 80% on 70; the net time is at least 0.05 s on 306.

verimon/verimon/old: geometric mean of the net CPU times 0.69 over the 286 formulas with a net time of at least 0.05 s for both (median 0.96); of the floors, 0.91.

verimon/main/verimon/old: geometric mean of the net CPU times 0.87 over the 288 formulas with a net time of at least 0.05 s for both (median 0.99); of the floors, 0.91.

## verimon against verimon/old

| | verimon/old | verimon |
|---|---|---|
| ok | 365 | 395 |
| timeout | 6 | 0 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 365 formulas both finish: geometric mean of verimon/verimon/old = **0.69**, median 0.86, 357 where verimon is faster, 112 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/old = **0.69**, median 0.86.
Peak RSS: geometric mean of verimon/verimon/old = **1.43**, median 1.59, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.81 | 0.73 | 0.86 | 0.81 | 1.65 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.86 | 0.83 | 0.90 | 0.86 | 1.63 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.44 | 0.10 | 0.91 | 0.44 | 1.17 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.84 | 0.80 | 0.86 | 0.84 | 1.66 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.80 | 0.77 | 0.85 | 0.80 | 1.60 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.83 | 0.81 | 0.85 | 0.83 | 1.64 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.79 | 0.68 | 0.84 | 0.79 | 1.63 | 0 | 0 | 0 |
| once | 16 | 16 | 0.88 | 0.70 | 0.96 | 0.88 | 1.42 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.87 | 0.85 | 0.89 | 0.87 | 1.60 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.93 | 0.91 | 0.95 | 0.93 | 1.58 | 0 | 0 | 0 |
| since | 13 | 13 | 0.91 | 0.84 | 0.97 | 0.91 | 1.46 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.90 | 0.75 | 0.98 | 0.90 | 1.47 | 0 | 0 | 0 |
| until | 6 | 6 | 0.89 | 0.86 | 0.96 | 0.89 | 1.52 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.91 | 0.82 | 1.02 | 0.91 | 1.39 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.84 | 0.40 | 0.97 | 0.84 | 1.56 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.84 | 0.77 | 0.87 | 0.84 | 1.65 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.88 | 0.71 | 0.97 | 0.88 | 1.54 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.91 | 0.87 | 0.94 | 0.91 | 1.62 | 0 | 0 | 0 |
| let | 4 | 4 | 0.84 | 0.82 | 0.85 | 0.84 | 1.64 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.80 | 0.74 | 0.89 | 0.80 | 1.59 | 0 | 0 | 0 |
| long | 12 | 12 | 0.90 | 0.75 | 1.00 | 0.90 | 1.43 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.89 | 0.82 | 0.98 | 0.90 | 1.52 | 0 | 0 | 0 |
| match | 11 | 11 | 0.82 | 0.69 | 0.89 | 0.82 | 1.59 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.87 | 0.85 | 0.91 | 0.87 | 1.49 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.11 | 0.08 | 0.20 | 0.11 | 1.33 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.90 | 0.44 | 1.01 | 0.90 | 1.54 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.76 | 0.55 | 0.92 | 0.76 | 1.14 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.19 | 0.07 | 0.73 | 0.19 | 0.28 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.88 | 0.83 | 0.92 | 0.88 | 1.21 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.84 | 0.79 | 0.88 | 0.84 | 1.64 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.82 | 0.77 | 0.85 | 0.82 | 1.60 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.90 | 0.75 | 0.95 | 0.89 | 1.60 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.81 | 0.66 | 0.86 | 0.81 | 1.57 | 0 | 0 | 0 |
| probe | 7 | 7 | 1.00 | 0.87 | 1.14 | 1.00 | 1.31 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.64 | 0.41 | 0.88 | 0.64 | 1.43 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.32 | 0.12 | 0.76 | 0.32 | 1.48 | 0 | 0 | 0 |
| state | 38 | 37 | 0.24 | 0.03 | 1.02 | 0.24 | 1.38 | 1 | 0 | 0 |

### Where verimon is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.18 | 0.21 | 1.14 |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 0.17 | 0.19 | 1.10 |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | 0.15 | 0.16 | 1.06 |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | 0.15 | 0.16 | 1.03 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.35 | 1.37 | 1.02 |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | 0.76 | 0.77 | 1.02 |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.45 | 0.46 | 1.02 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 1.01 |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.02 | 0.02 | 1.00 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.46 | 1.45 | 1.00 |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | 0.89 | 0.88 | 0.99 |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.03 | 0.03 | 0.99 |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.60 | 1.57 | 0.98 |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 1.11 | 1.08 | 0.98 |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.98 |

### Where verimon is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.45 | 0.08 | 0.03 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.47 | 0.13 | 0.05 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.74 | 0.10 | 0.06 |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 3.24 | 0.19 | 0.06 |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 1.90 | 0.12 | 0.06 |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 2.95 | 0.20 | 0.07 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 2.60 | 0.18 | 0.07 |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | 1.04 | 0.08 | 0.08 |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.02 | 0.08 | 0.08 |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.03 | 0.08 | 0.08 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.25 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.40 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.57 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.83 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.86 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.26 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.50 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.07 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.30 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.23 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.30 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.85 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 2.17 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.48 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.29 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.61 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.61 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.19 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.18 s |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.19 s |

## verimon/main against verimon/old

| | verimon/old | verimon/main |
|---|---|---|
| ok | 365 | 394 |
| timeout | 6 | 1 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 365 formulas both finish: geometric mean of verimon/main/verimon/old = **0.83**, median 0.89, 332 where verimon/main is faster, 170 within 10%, 0 where verimon/main is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/main/verimon/old = **0.83**, median 0.89.
Peak RSS: geometric mean of verimon/main/verimon/old = **1.40**, median 1.54, 0 formulas where verimon/main needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/main/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon/main timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.84 | 0.72 | 0.88 | 0.84 | 1.59 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.88 | 0.85 | 0.89 | 0.88 | 1.56 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.99 | 0.87 | 1.08 | 0.99 | 1.38 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.85 | 0.81 | 0.88 | 0.85 | 1.59 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.81 | 0.78 | 0.87 | 0.81 | 1.55 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.84 | 0.82 | 0.86 | 0.84 | 1.57 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.79 | 0.68 | 0.86 | 0.79 | 1.58 | 0 | 0 | 0 |
| once | 16 | 16 | 0.92 | 0.70 | 1.00 | 0.92 | 1.38 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.88 | 0.86 | 0.90 | 0.88 | 1.55 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.95 | 0.93 | 0.98 | 0.95 | 1.52 | 0 | 0 | 0 |
| since | 13 | 13 | 0.92 | 0.88 | 0.97 | 0.92 | 1.41 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.92 | 0.76 | 1.00 | 0.92 | 1.43 | 0 | 0 | 0 |
| until | 6 | 6 | 0.91 | 0.88 | 0.98 | 0.91 | 1.47 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.93 | 0.84 | 1.05 | 0.93 | 1.36 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.97 | 0.92 | 1.03 | 0.97 | 1.51 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.85 | 0.78 | 0.88 | 0.85 | 1.59 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.89 | 0.71 | 0.98 | 0.89 | 1.50 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.94 | 0.89 | 0.98 | 0.94 | 1.57 | 0 | 0 | 0 |
| let | 4 | 4 | 0.85 | 0.84 | 0.87 | 0.85 | 1.58 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.81 | 0.74 | 0.92 | 0.81 | 1.55 | 0 | 0 | 0 |
| long | 12 | 12 | 0.90 | 0.74 | 1.00 | 0.91 | 1.40 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.90 | 0.84 | 0.99 | 0.90 | 1.49 | 0 | 0 | 0 |
| match | 11 | 11 | 0.84 | 0.70 | 0.88 | 0.84 | 1.54 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.89 | 0.87 | 0.93 | 0.89 | 1.45 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.12 | 0.09 | 0.20 | 0.12 | 1.29 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.95 | 0.43 | 1.05 | 0.95 | 1.49 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.76 | 0.56 | 0.89 | 0.76 | 1.10 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.19 | 0.07 | 0.75 | 0.19 | 0.27 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.91 | 0.84 | 0.97 | 0.91 | 1.19 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.85 | 0.80 | 0.89 | 0.85 | 1.58 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.82 | 0.78 | 0.86 | 0.82 | 1.55 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.91 | 0.77 | 0.97 | 0.91 | 1.56 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.83 | 0.66 | 0.98 | 0.82 | 1.52 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.97 | 0.94 | 1.01 | 0.97 | 1.28 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.67 | 0.44 | 0.95 | 0.67 | 1.38 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.32 | 0.12 | 0.76 | 0.32 | 1.44 | 0 | 0 | 0 |
| state | 38 | 37 | 1.00 | 0.94 | 1.13 | 1.00 | 1.40 | 1 | 1 | 0 |

### Where verimon/main is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon/main s | ratio |
|---|---|---|---|---|---|
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 1.83 | 2.07 | 1.13 |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 1.87 | 2.11 | 1.13 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 2.79 | 3.14 | 1.13 |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.51 | 2.81 | 1.12 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 2.81 | 3.07 | 1.09 |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.54 | 0.58 | 1.08 |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 1.04 | 1.11 | 1.06 |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | 0.96 | 1.02 | 1.06 |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | 1.40 | 1.47 | 1.05 |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 1.05 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.35 | 1.41 | 1.05 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 2.60 | 2.71 | 1.04 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.47 | 2.54 | 1.03 |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | 1.38 | 1.41 | 1.03 |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.03 | 0.04 | 1.03 |

### Where verimon/main is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon/main s | ratio |
|---|---|---|---|---|---|
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 2.95 | 0.20 | 0.07 |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.02 | 0.35 | 0.09 |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.08 | 0.37 | 0.09 |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 2.16 | 0.21 | 0.10 |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 2.18 | 0.23 | 0.10 |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.56 | 0.19 | 0.12 |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.32 | 0.19 | 0.14 |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 1.52 | 0.28 | 0.19 |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.08 | 0.42 | 0.20 |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 1.94 | 0.41 | 0.21 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon/main |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.25 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.41 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.59 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.84 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.89 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.27 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.51 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.07 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.32 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.25 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.32 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.89 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 2.29 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.56 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.30 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.60 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.61 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.27 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.26 s |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | timeout |

## All formulas

Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.

| name | log | formula | verimon/old s | verimon/old CPU s | verimon/old net s | verimon/old MB | verimon s | verimon CPU s | verimon net s | verimon MB | verimon/main s | verimon/main CPU s | verimon/main net s | verimon/main MB | ratio | agree | why |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| join-both | base | `A(x,y) AND B(x,y)` | 0.30 | 0.30 | 0.01 | 13 | 0.25 | 0.25 | 0.01 | 22 | 0.25 | 0.25 | 0.01 | 21 | 0.83 | yes | equi-join on both columns: a set intersection |
| join-one | base | `A(x,y) AND B(y,z)` | 0.36 | 0.36 | 0.07 | 13 | 0.31 | 0.31 | 0.07 | 22 | 0.32 | 0.32 | 0.07 | 21 | 0.85 | yes | one shared column, the common case |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.34 | 0.34 | 0.05 | 13 | 0.29 | 0.29 | 0.05 | 22 | 0.29 | 0.29 | 0.04 | 21 | 0.85 | yes | both columns shared, permuted: the index must reorder |
| join-first | base | `A(x,y) AND B(z,x)` | 0.39 | 0.39 | 0.10 | 13 | 0.34 | 0.34 | 0.10 | 22 | 0.34 | 0.34 | 0.10 | 21 | 0.86 | yes | shared column in different positions |
| join-chain3 | base | `A(x,y) AND B(y,z) AND C(z)` | 0.37 | 0.37 | 0.06 | 13 | 0.27 | 0.27 | 0.02 | 22 | 0.33 | 0.33 | 0.06 | 21 | 0.74 | yes | a chain closed by a unary filter |
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | 0.39 | 0.39 | 0.09 | 13 | 0.34 | 0.33 | 0.10 | 22 | 0.34 | 0.34 | 0.09 | 21 | 0.86 | yes | four-way chain: the multi-way join |
| join-ternary | base | `A(x,y) AND D(y,z,w)` | 0.26 | 0.26 | 0.03 | 13 | 0.21 | 0.21 | 0.02 | 21 | 0.21 | 0.21 | 0.02 | 21 | 0.81 | yes | binary with ternary |
| join-self3 | base | `D(x,y,z) AND D(z,y,x)` | 0.18 | 0.18 | 0.02 | 13 | 0.13 | 0.13 | 0.02 | 21 | 0.13 | 0.13 | 0.01 | 20 | 0.73 | yes | ternary self-join, all columns permuted |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.31 | 0.31 | 0.00 | 13 | 0.26 | 0.26 | 0.01 | 22 | 0.27 | 0.27 | 0.00 | 21 | 0.83 | yes | intersection with unary filters on both columns |
| join-rate10 | rate10 | `A(x,y) AND B(y,z)` | 0.09 | 0.09 | 0.01 | 13 | 0.08 | 0.08 | 0.01 | 21 | 0.08 | 0.08 | 0.01 | 20 | 0.90 | yes | 10 events per predicate per time point |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 0.36 | 0.36 | 0.07 | 13 | 0.31 | 0.31 | 0.07 | 22 | 0.31 | 0.31 | 0.07 | 21 | 0.85 | yes | 40 (the base log) |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 0.77 | 0.76 | 0.18 | 14 | 0.65 | 0.65 | 0.17 | 22 | 0.68 | 0.68 | 0.19 | 21 | 0.86 | yes | 80: result size grows with the square of the rate |
| join-dom50 | dom50 | `A(x,y) AND B(y,z)` | 0.39 | 0.39 | 0.11 | 13 | 0.33 | 0.33 | 0.10 | 22 | 0.34 | 0.34 | 0.11 | 21 | 0.86 | yes | small domain: many matches per key |
| join-dom1000 | dom1000 | `A(x,y) AND B(y,z)` | 0.35 | 0.35 | 0.06 | 13 | 0.29 | 0.29 | 0.06 | 22 | 0.30 | 0.30 | 0.06 | 21 | 0.83 | yes | large domain: few matches, more distinct keys |
| tri-base | base | `A(x,y) AND B(y,z) AND A(z,x)` | 0.39 | 0.39 | 0.10 | 13 | 0.35 | 0.35 | 0.11 | 22 | 0.34 | 0.34 | 0.10 | 21 | 0.88 | yes | a triangle over 40 tuples per operand: almost no result |
| tri-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,x)` | 0.42 | 0.42 | 0.14 | 13 | 0.38 | 0.38 | 0.15 | 22 | 0.37 | 0.37 | 0.14 | 21 | 0.90 | yes | a small domain: more partial results |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 0.19 | 0.19 | 0.16 | 25 | 0.14 | 0.13 | 0.11 | 27 | 0.19 | 0.19 | 0.16 | 30 | 0.73 | yes | uniform: the pairwise join has five times the tuples of an operand |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 1.04 | 1.04 | 1.02 | 57 | 0.26 | 0.26 | 0.24 | 30 | 1.11 | 1.11 | 1.08 | 54 | 0.25 | yes | skewed: a few nodes with most of the edges make the pairwise join large |
| cyc4-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,x)` | 0.49 | 0.49 | 0.21 | 13 | 0.45 | 0.45 | 0.21 | 22 | 0.45 | 0.45 | 0.21 | 21 | 0.91 | yes | a cycle of four over small tables |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | 0.96 | 0.95 | 0.93 | 45 | 0.53 | 0.53 | 0.50 | 32 | 1.02 | 1.01 | 0.99 | 58 | 0.55 | yes | a cycle of four: two joins grow before the last operand closes it |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.54 | 0.53 | 0.48 | 15 | 0.05 | 0.05 | 0.00 | 21 | 0.58 | 0.58 | 0.53 | 23 | 0.10 | yes | the first two operands share no column: a cross product in the order of the formula |
| order-window | tp250 | `(ONCE[0,20] A(x,y)) AND (ONCE[0,20] B(y,z)) AND C(x)` | 0.47 | 0.47 | 0.45 | 17 | 0.09 | 0.09 | 0.08 | 24 | 0.48 | 0.48 | 0.46 | 26 | 0.20 | yes | two windows are joined before the small table that restricts them |
| andnot-both | base | `A(x,y) AND NOT B(x,y)` | 0.34 | 0.34 | 0.05 | 13 | 0.29 | 0.29 | 0.05 | 22 | 0.30 | 0.30 | 0.05 | 21 | 0.85 | yes | difference on both columns |
| andnot-one | base | `A(x,y) AND NOT C(x)` | 0.28 | 0.28 | 0.05 | 13 | 0.22 | 0.22 | 0.04 | 21 | 0.23 | 0.23 | 0.05 | 21 | 0.80 | yes | anti-join on one column |
| andnot-swap | base | `A(x,y) AND NOT B(y,x)` | 0.38 | 0.38 | 0.09 | 13 | 0.33 | 0.33 | 0.09 | 22 | 0.33 | 0.33 | 0.08 | 21 | 0.86 | yes | permuted |
| andnot-exists | base | `A(x,y) AND NOT (EXISTS z. B(x,z))` | 0.41 | 0.41 | 0.11 | 13 | 0.35 | 0.35 | 0.11 | 22 | 0.35 | 0.35 | 0.11 | 21 | 0.85 | yes | projection, then anti-join |
| andnot-wide | base | `D(x,y,z) AND NOT A(x,y)` | 0.25 | 0.25 | 0.01 | 13 | 0.20 | 0.20 | 0.01 | 21 | 0.20 | 0.20 | 0.01 | 20 | 0.81 | yes | ternary minus binary |
| andnot-chain | base | `A(x,y) AND B(y,z) AND NOT A(z,x)` | 0.41 | 0.41 | 0.11 | 13 | 0.35 | 0.35 | 0.11 | 22 | 0.36 | 0.36 | 0.11 | 21 | 0.86 | yes | anti-join after a join |
| andnot-dom50 | dom50 | `A(x,y) AND NOT B(x,y)` | 0.33 | 0.33 | 0.05 | 13 | 0.28 | 0.28 | 0.05 | 22 | 0.29 | 0.29 | 0.05 | 21 | 0.86 | yes | small domain: most tuples are removed |
| andnot-dom1000 | dom1000 | `A(x,y) AND NOT B(x,y)` | 0.33 | 0.33 | 0.04 | 13 | 0.28 | 0.28 | 0.05 | 22 | 0.28 | 0.28 | 0.04 | 21 | 0.84 | yes | large domain: almost nothing is removed |
| rel-lt | base | `A(x,y) AND x < y` | 0.24 | 0.24 | 0.03 | 13 | 0.19 | 0.19 | 0.03 | 21 | 0.19 | 0.19 | 0.03 | 20 | 0.78 | yes | a filter that keeps half |
| rel-eq | base | `A(x,y) AND x = y` | 0.22 | 0.22 | 0.00 | 13 | 0.17 | 0.17 | 0.00 | 21 | 0.17 | 0.17 | 0.00 | 20 | 0.77 | yes | a filter that keeps almost nothing |
| rel-const | base | `A(x,y) AND x < 20` | 0.22 | 0.22 | 0.01 | 13 | 0.17 | 0.17 | 0.01 | 21 | 0.17 | 0.17 | 0.01 | 20 | 0.77 | yes | constant bound |
| rel-notlt | base | `A(x,y) AND NOT x < y` | 0.24 | 0.24 | 0.03 | 13 | 0.19 | 0.19 | 0.03 | 21 | 0.19 | 0.19 | 0.03 | 20 | 0.78 | yes | negated constraint |
| rel-assign | base | `A(x,y) AND z = x + y` | 0.29 | 0.29 | 0.07 | 13 | 0.24 | 0.23 | 0.07 | 21 | 0.24 | 0.24 | 0.07 | 20 | 0.82 | yes | an assignment adds a column |
| rel-assign2 | base | `A(x,y) AND B(y,z) AND w = x + z` | 0.37 | 0.37 | 0.08 | 13 | 0.32 | 0.32 | 0.08 | 22 | 0.32 | 0.32 | 0.08 | 21 | 0.85 | yes | assignment after a join |
| rel-joinlt | base | `A(x,y) AND B(y,z) AND x < z` | 0.36 | 0.36 | 0.07 | 13 | 0.31 | 0.31 | 0.07 | 22 | 0.32 | 0.32 | 0.07 | 21 | 0.85 | yes | constraint across a join |
| rel-two | base | `A(x,y) AND x < y AND y < 100` | 0.24 | 0.24 | 0.03 | 13 | 0.19 | 0.19 | 0.02 | 21 | 0.19 | 0.19 | 0.02 | 20 | 0.77 | yes | two constraints |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.38 | 0.38 | 0.08 | 13 | 0.32 | 0.32 | 0.08 | 22 | 0.32 | 0.32 | 0.07 | 21 | 0.84 | yes | union |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.36 | 0.36 | 0.06 | 13 | 0.30 | 0.30 | 0.06 | 22 | 0.30 | 0.30 | 0.06 | 21 | 0.83 | yes | union of filtered operands |
| exists-one | base | `EXISTS y. A(x,y)` | 0.29 | 0.29 | 0.08 | 13 | 0.24 | 0.24 | 0.08 | 21 | 0.24 | 0.24 | 0.07 | 20 | 0.81 | yes | projection |
| exists-join | base | `(EXISTS x. A(x,y)) AND B(y,z)` | 0.34 | 0.34 | 0.05 | 13 | 0.29 | 0.29 | 0.05 | 22 | 0.29 | 0.29 | 0.04 | 21 | 0.84 | yes | projection feeding a join |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.35 | 0.35 | 0.04 | 13 | 0.30 | 0.30 | 0.05 | 22 | 0.31 | 0.30 | 0.04 | 21 | 0.85 | yes | quantifier over a join, guarded |
| exists-wide | base | `(EXISTS z. D(x,y,z)) AND NOT A(x,y)` | 0.26 | 0.26 | 0.02 | 13 | 0.21 | 0.21 | 0.03 | 22 | 0.21 | 0.21 | 0.03 | 21 | 0.82 | yes | projection of a ternary, then anti-join |
| prev-unary | base | `PREV[0,1] C(x)` | 0.16 | 0.16 | 0.01 | 13 | 0.11 | 0.11 | 0.01 | 20 | 0.11 | 0.11 | 0.01 | 19 | 0.68 | yes | one time point back |
| next-unary | base | `NEXT[0,1] C(x)` | 0.16 | 0.16 | 0.01 | 13 | 0.11 | 0.11 | 0.01 | 20 | 0.11 | 0.11 | 0.01 | 19 | 0.68 | yes | one time point ahead: a one-step buffer |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.30 | 0.30 | 0.01 | 13 | 0.25 | 0.25 | 0.01 | 22 | 0.25 | 0.25 | 0.01 | 21 | 0.83 | yes | joined with the previous table |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.30 | 0.30 | 0.01 | 13 | 0.25 | 0.25 | 0.01 | 22 | 0.25 | 0.25 | 0.01 | 21 | 0.83 | yes | joined with the next table |
| prev-first | base | `A(x,y) AND NOT PREV[0,1] A(x,y)` | 0.27 | 0.27 | 0.06 | 13 | 0.22 | 0.22 | 0.06 | 22 | 0.22 | 0.22 | 0.06 | 21 | 0.81 | yes | tuples new since the previous time point |
| prev-join3 | base | `A(x,y) AND PREV[0,1] (B(x,z) AND C(z))` | 0.32 | 0.32 | 0.02 | 13 | 0.27 | 0.27 | 0.02 | 22 | 0.28 | 0.28 | 0.02 | 21 | 0.84 | yes | Prev of a join |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.30 | 0.30 | 0.01 | 13 | 0.25 | 0.25 | 0.01 | 22 | 0.25 | 0.25 | 0.01 | 21 | 0.83 | yes | previous time point with the same timestamp |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.30 | 0.30 | 0.01 | 13 | 0.25 | 0.25 | 0.01 | 22 | 0.25 | 0.25 | 0.01 | 21 | 0.82 | yes | next time point with the same timestamp |
| once-raw0 | base | `ONCE[0,0] C(x)` | 0.18 | 0.18 | 0.02 | 13 | 0.12 | 0.12 | 0.02 | 20 | 0.12 | 0.12 | 0.02 | 20 | 0.70 | yes | the current time point only |
| once-raw5 | base | `ONCE[0,5] C(x)` | 0.22 | 0.22 | 0.07 | 13 | 0.17 | 0.17 | 0.06 | 21 | 0.17 | 0.17 | 0.07 | 21 | 0.74 | yes | unguarded, small predicate: the verdict is the window |
| once-raw20 | base | `ONCE[0,20] C(x)` | 0.27 | 0.27 | 0.12 | 13 | 0.20 | 0.20 | 0.10 | 22 | 0.22 | 0.21 | 0.11 | 21 | 0.75 | yes | window of 200 tuples, at most 200 distinct |
| once-g1 | base | `A(x,y) AND ONCE[0,1] B(x,y)` | 0.48 | 0.48 | 0.19 | 14 | 0.43 | 0.43 | 0.19 | 22 | 0.44 | 0.44 | 0.19 | 21 | 0.90 | yes | guarded: the window is probed, not printed |
| once-g5 | base | `A(x,y) AND ONCE[0,5] B(x,y)` | 0.58 | 0.58 | 0.29 | 14 | 0.53 | 0.53 | 0.30 | 22 | 0.55 | 0.55 | 0.30 | 22 | 0.92 | yes | 240 tuples in the window |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.86 | 0.85 | 0.56 | 17 | 0.82 | 0.82 | 0.58 | 25 | 0.83 | 0.83 | 0.59 | 23 | 0.96 | yes | 2000 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.48 | 1.48 | 1.18 | 35 | 1.40 | 1.40 | 1.17 | 44 | 1.45 | 1.45 | 1.20 | 43 | 0.95 | yes | 20000: half of the 40000 possible tuples |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | 1.28 | 1.28 | 0.98 | 85 | 1.21 | 1.21 | 0.98 | 94 | 1.25 | 1.25 | 1.00 | 92 | 0.95 | yes | the window saturates: every tuple has been seen |
| once-first5 | base | `A(x,y) AND NOT ONCE[1,5] A(x,y)` | 0.55 | 0.55 | 0.33 | 14 | 0.50 | 0.50 | 0.33 | 22 | 0.51 | 0.51 | 0.34 | 22 | 0.91 | yes | first occurrence within the window |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | 0.79 | 0.79 | 0.58 | 16 | 0.74 | 0.74 | 0.58 | 25 | 0.76 | 0.76 | 0.59 | 24 | 0.93 | yes |  |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | 1.30 | 1.30 | 1.08 | 36 | 1.23 | 1.23 | 1.06 | 45 | 1.30 | 1.30 | 1.13 | 44 | 0.95 | yes |  |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | 0.95 | 0.95 | 0.72 | 15 | 0.83 | 0.83 | 0.65 | 24 | 0.91 | 0.91 | 0.73 | 23 | 0.87 | yes | positive lower bound: entries wait before they count |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | 0.87 | 0.87 | 0.64 | 26 | 0.76 | 0.76 | 0.59 | 34 | 0.85 | 0.85 | 0.67 | 34 | 0.88 | yes | a long wait, a short window |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | 1.00 | 0.99 | 0.70 | 88 | 0.95 | 0.95 | 0.71 | 93 | 0.97 | 0.97 | 0.73 | 92 | 0.95 | yes | unbounded: the window only grows |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | 0.77 | 0.77 | 0.56 | 79 | 0.71 | 0.71 | 0.54 | 91 | 0.73 | 0.73 | 0.56 | 89 | 0.92 | yes | first occurrence ever |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | 0.84 | 0.84 | 0.55 | 16 | 0.79 | 0.79 | 0.55 | 25 | 0.80 | 0.80 | 0.56 | 24 | 0.94 | yes | half-open interval |
| onceex-5 | base | `C(x) AND (EXISTS y. ONCE[0,5] A(x,y))` | 0.45 | 0.45 | 0.22 | 13 | 0.40 | 0.40 | 0.22 | 22 | 0.41 | 0.41 | 0.23 | 21 | 0.89 | yes | the window is projected before the guard applies |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | 0.44 | 0.44 | 0.21 | 14 | 0.39 | 0.39 | 0.21 | 23 | 0.39 | 0.39 | 0.21 | 22 | 0.87 | yes |  |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | 0.43 | 0.43 | 0.20 | 14 | 0.38 | 0.38 | 0.20 | 23 | 0.38 | 0.38 | 0.20 | 22 | 0.86 | yes |  |
| onceex-not5 | base | `C(x) AND NOT (EXISTS y. ONCE[1,5] A(x,y))` | 0.45 | 0.45 | 0.22 | 14 | 0.39 | 0.39 | 0.22 | 22 | 0.40 | 0.40 | 0.22 | 21 | 0.87 | yes | negated |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | 0.43 | 0.43 | 0.20 | 15 | 0.37 | 0.37 | 0.19 | 23 | 0.37 | 0.37 | 0.19 | 22 | 0.85 | yes |  |
| once-rate10 | rate10 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.16 | 0.16 | 0.07 | 14 | 0.15 | 0.14 | 0.07 | 22 | 0.15 | 0.15 | 0.07 | 21 | 0.93 | yes | 200 tuples in the window |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | 1.58 | 1.57 | 0.99 | 16 | 1.50 | 1.50 | 1.02 | 25 | 1.54 | 1.54 | 1.04 | 24 | 0.95 | yes | 1600 |
| once-dom50 | dom50 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.69 | 0.69 | 0.40 | 15 | 0.64 | 0.64 | 0.41 | 23 | 0.66 | 0.66 | 0.42 | 23 | 0.93 | yes | 2500 possible tuples: the window nearly saturates |
| once-dom1000 | dom1000 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.67 | 0.67 | 0.38 | 15 | 0.61 | 0.61 | 0.38 | 24 | 0.63 | 0.63 | 0.39 | 22 | 0.91 | yes | a million possible: every tuple new |
| since-bb5 | base | `A(x,y) SINCE[0,5] B(x,y)` | 0.43 | 0.43 | 0.14 | 14 | 0.38 | 0.37 | 0.14 | 22 | 0.38 | 0.38 | 0.14 | 21 | 0.87 | yes | both binary: the left operand must hold at every time point |
| since-bb50 | base | `A(x,y) SINCE[0,50] B(x,y)` | 0.46 | 0.46 | 0.17 | 15 | 0.40 | 0.40 | 0.16 | 24 | 0.41 | 0.41 | 0.17 | 23 | 0.88 | yes |  |
| since-bb500 | base | `A(x,y) SINCE[0,500] B(x,y)` | 0.46 | 0.46 | 0.17 | 26 | 0.41 | 0.41 | 0.17 | 34 | 0.41 | 0.41 | 0.17 | 33 | 0.89 | yes |  |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 0.50 | 0.50 | 0.19 | 14 | 0.43 | 0.43 | 0.18 | 22 | 0.44 | 0.44 | 0.18 | 21 | 0.87 | yes | unary left operand |
| since-u50 | base | `B(x,y) AND (C(x) SINCE[0,50] A(x,y))` | 0.52 | 0.52 | 0.21 | 15 | 0.45 | 0.45 | 0.20 | 23 | 0.46 | 0.46 | 0.20 | 23 | 0.87 | yes |  |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 0.53 | 0.52 | 0.22 | 26 | 0.46 | 0.46 | 0.21 | 34 | 0.48 | 0.47 | 0.21 | 33 | 0.88 | yes |  |
| since-nu5 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,5] A(x,y))` | 0.78 | 0.78 | 0.47 | 14 | 0.73 | 0.73 | 0.48 | 23 | 0.74 | 0.74 | 0.48 | 22 | 0.95 | yes | negated unary left operand |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 0.84 | 0.84 | 0.53 | 16 | 0.81 | 0.81 | 0.55 | 24 | 0.80 | 0.80 | 0.54 | 24 | 0.96 | yes |  |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | 0.87 | 0.87 | 0.56 | 26 | 0.83 | 0.83 | 0.58 | 34 | 0.85 | 0.85 | 0.59 | 34 | 0.95 | yes |  |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | 0.72 | 0.72 | 0.42 | 14 | 0.70 | 0.70 | 0.45 | 23 | 0.69 | 0.69 | 0.43 | 22 | 0.97 | yes | negated binary left operand |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | 1.12 | 1.12 | 0.82 | 15 | 1.06 | 1.06 | 0.81 | 24 | 1.09 | 1.09 | 0.83 | 23 | 0.95 | yes |  |
| since-lb | base | `A(x,y) SINCE[2,500] B(x,y)` | 0.52 | 0.52 | 0.23 | 26 | 0.47 | 0.47 | 0.23 | 34 | 0.48 | 0.48 | 0.24 | 33 | 0.90 | yes | positive lower bound |
| since-inf | base | `C(x) SINCE[5,*) A(x,y)` | 0.42 | 0.42 | 0.19 | 46 | 0.36 | 0.36 | 0.18 | 55 | 0.37 | 0.37 | 0.19 | 54 | 0.84 | yes | unbounded |
| ev-g1 | base | `A(x,y) AND EVENTUALLY[0,1] B(x,y)` | 0.49 | 0.49 | 0.19 | 14 | 0.44 | 0.44 | 0.20 | 22 | 0.44 | 0.44 | 0.20 | 21 | 0.90 | yes | one time point of delay |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 0.75 | 0.75 | 0.46 | 16 | 0.71 | 0.71 | 0.47 | 24 | 0.72 | 0.72 | 0.48 | 24 | 0.94 | yes | verdicts delayed by 20 time points |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.60 | 1.60 | 1.31 | 47 | 1.57 | 1.57 | 1.33 | 57 | 1.60 | 1.60 | 1.35 | 55 | 0.98 | yes | 500 time points buffered |
| ev-n1 | base | `A(x,y) AND NOT EVENTUALLY[0,1] B(x,y)` | 0.53 | 0.53 | 0.24 | 14 | 0.48 | 0.48 | 0.24 | 22 | 0.49 | 0.49 | 0.25 | 21 | 0.90 | yes | negated (the P2 shape) |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 0.79 | 0.79 | 0.50 | 16 | 0.75 | 0.75 | 0.51 | 25 | 0.77 | 0.77 | 0.53 | 24 | 0.95 | yes |  |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | 1.59 | 1.59 | 1.29 | 48 | 1.54 | 1.54 | 1.30 | 56 | 1.57 | 1.57 | 1.32 | 56 | 0.97 | yes |  |
| ev-raw5 | base | `EVENTUALLY[0,5] C(x)` | 0.22 | 0.22 | 0.07 | 13 | 0.17 | 0.17 | 0.06 | 21 | 0.17 | 0.17 | 0.07 | 21 | 0.75 | yes | unguarded, small predicate |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | 0.45 | 0.45 | 0.22 | 14 | 0.39 | 0.39 | 0.21 | 22 | 0.39 | 0.39 | 0.21 | 22 | 0.86 | yes | quantifier over the future window |
| until-bb5 | base | `A(x,y) UNTIL[0,5] B(x,y)` | 0.44 | 0.44 | 0.15 | 14 | 0.39 | 0.39 | 0.15 | 22 | 0.40 | 0.40 | 0.15 | 22 | 0.87 | yes | both binary |
| until-bb50 | base | `A(x,y) UNTIL[0,50] B(x,y)` | 0.48 | 0.48 | 0.19 | 16 | 0.42 | 0.42 | 0.18 | 24 | 0.43 | 0.43 | 0.18 | 23 | 0.86 | yes |  |
| until-bb500 | base | `A(x,y) UNTIL[0,500] B(x,y)` | 0.49 | 0.49 | 0.19 | 30 | 0.43 | 0.43 | 0.19 | 38 | 0.44 | 0.44 | 0.19 | 37 | 0.88 | yes |  |
| until-u5 | base | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.45 | 0.45 | 0.14 | 14 | 0.39 | 0.39 | 0.14 | 22 | 0.40 | 0.40 | 0.14 | 22 | 0.88 | yes | unary left operand |
| until-u50 | base | `B(x,y) AND (C(x) UNTIL[0,50] A(x,y))` | 0.49 | 0.49 | 0.18 | 16 | 0.44 | 0.44 | 0.19 | 25 | 0.45 | 0.45 | 0.19 | 24 | 0.89 | yes |  |
| until-nu20 | base | `B(x,y) AND ((NOT C(x)) UNTIL[0,20] A(x,y))` | 0.86 | 0.86 | 0.55 | 16 | 0.83 | 0.83 | 0.57 | 25 | 0.84 | 0.84 | 0.58 | 24 | 0.96 | yes | negated unary left operand |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 0.72 | 0.72 | 0.43 | 17 | 0.68 | 0.68 | 0.44 | 26 | 0.70 | 0.70 | 0.46 | 26 | 0.94 | yes | the same timestamp only: 60 time points |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | 0.99 | 0.99 | 0.70 | 23 | 0.94 | 0.94 | 0.71 | 32 | 0.96 | 0.96 | 0.72 | 30 | 0.95 | yes | 180 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.35 | 1.35 | 1.05 | 43 | 1.37 | 1.37 | 1.13 | 46 | 1.41 | 1.41 | 1.16 | 46 | 1.02 | yes | 660 time points buffered under the conjunction |
| burst-p2 | burst | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,5] C(y)` | 0.32 | 0.32 | 0.08 | 17 | 0.26 | 0.26 | 0.08 | 25 | 0.27 | 0.27 | 0.09 | 25 | 0.82 | yes | the P2 policy shape |
| burst-u1 | burst | `A(x,y) UNTIL[0,1] B(x,y)` | 0.47 | 0.47 | 0.17 | 16 | 0.41 | 0.41 | 0.17 | 25 | 0.42 | 0.42 | 0.18 | 23 | 0.87 | yes | Until over 120 time points |
| burst-u5 | burst | `A(x,y) UNTIL[0,5] B(x,y)` | 0.47 | 0.47 | 0.17 | 20 | 0.41 | 0.41 | 0.17 | 28 | 0.42 | 0.41 | 0.17 | 28 | 0.87 | yes |  |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.49 | 0.49 | 0.18 | 24 | 0.43 | 0.43 | 0.18 | 34 | 0.45 | 0.45 | 0.19 | 33 | 0.89 | yes | unary left operand |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | 1.17 | 1.17 | 0.88 | 22 | 1.09 | 1.09 | 0.85 | 33 | 1.10 | 1.10 | 0.86 | 32 | 0.93 | yes | the past on the same log, for comparison |
| burst-p3 | burst | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.47 | 0.47 | 0.17 | 24 | 0.41 | 0.41 | 0.17 | 32 | 0.42 | 0.42 | 0.17 | 31 | 0.87 | yes | the P3 policy shape |
| nest-oo5 | base | `A(x,y) AND ONCE[0,5] (B(y,z) AND ONCE[0,5] C(z))` | 0.53 | 0.53 | 0.22 | 14 | 0.47 | 0.47 | 0.21 | 22 | 0.49 | 0.49 | 0.23 | 21 | 0.88 | yes | a window over a window |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | 1.22 | 1.22 | 0.91 | 15 | 1.09 | 1.09 | 0.83 | 23 | 1.22 | 1.22 | 0.95 | 23 | 0.89 | yes |  |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | 2.12 | 2.12 | 1.81 | 16 | 1.82 | 1.82 | 1.57 | 24 | 2.14 | 2.14 | 1.88 | 24 | 0.86 | yes |  |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | 0.86 | 0.86 | 0.77 | 16 | 0.35 | 0.34 | 0.27 | 24 | 0.88 | 0.88 | 0.80 | 23 | 0.40 | yes | a long outer window, on the thin log |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | 1.25 | 1.25 | 0.94 | 15 | 1.11 | 1.11 | 0.86 | 24 | 1.24 | 1.24 | 0.97 | 23 | 0.89 | yes | future over past |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | 1.26 | 1.25 | 0.95 | 16 | 1.13 | 1.13 | 0.88 | 25 | 1.27 | 1.27 | 1.01 | 24 | 0.90 | yes | past over future |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | 1.05 | 1.05 | 0.74 | 16 | 1.00 | 1.00 | 0.75 | 25 | 1.03 | 1.03 | 0.76 | 24 | 0.96 | yes | a window as the left operand of Since |
| nest-notso | base | `A(x,y) AND NOT ((B(x,y) SINCE[0,20] A(x,y)) AND ONCE[0,20] C(y))` | 0.58 | 0.58 | 0.28 | 14 | 0.53 | 0.53 | 0.28 | 23 | 0.54 | 0.54 | 0.28 | 22 | 0.91 | yes | negated Since |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 0.57 | 0.57 | 0.26 | 14 | 0.50 | 0.50 | 0.25 | 23 | 0.52 | 0.52 | 0.26 | 22 | 0.88 | yes | anti-join with a Since |
| nest-notuntil | base | `A(x,y) AND NOT (C(x) UNTIL[0,20] B(x,y))` | 0.55 | 0.55 | 0.24 | 16 | 0.50 | 0.50 | 0.25 | 24 | 0.51 | 0.51 | 0.25 | 23 | 0.91 | yes | anti-join with an Until |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | 1.24 | 1.24 | 0.95 | 19 | 1.20 | 1.20 | 0.96 | 28 | 1.20 | 1.20 | 0.95 | 28 | 0.97 | yes | last occurrence: past and future together |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 0.35 | 0.35 | 0.14 | 13 | 0.30 | 0.30 | 0.14 | 22 | 0.31 | 0.30 | 0.14 | 21 | 0.85 | yes | grouped count, about 200 groups |
| agg-sum | base | `r <- SUM y; x A(x,y)` | 0.36 | 0.36 | 0.14 | 13 | 0.30 | 0.30 | 0.13 | 22 | 0.30 | 0.30 | 0.14 | 21 | 0.84 | yes |  |
| agg-min | base | `r <- MIN y; x A(x,y)` | 0.34 | 0.34 | 0.13 | 13 | 0.28 | 0.28 | 0.12 | 22 | 0.29 | 0.29 | 0.12 | 21 | 0.82 | yes |  |
| agg-max | base | `r <- MAX y; x A(x,y)` | 0.34 | 0.34 | 0.13 | 13 | 0.28 | 0.28 | 0.12 | 22 | 0.29 | 0.29 | 0.12 | 21 | 0.83 | yes |  |
| agg-avg | base | `r <- AVG y; x A(x,y)` | 0.46 | 0.46 | 0.24 | 13 | 0.40 | 0.40 | 0.23 | 22 | 0.40 | 0.40 | 0.23 | 21 | 0.87 | yes |  |
| agg-med | base | `r <- MED y; x A(x,y)` | 0.48 | 0.48 | 0.26 | 14 | 0.41 | 0.41 | 0.25 | 22 | 0.42 | 0.42 | 0.25 | 22 | 0.87 | yes | the median needs the whole group |
| agg-nogroup | base | `r <- CNT y A(x,y)` | 0.23 | 0.23 | 0.02 | 13 | 0.18 | 0.18 | 0.01 | 21 | 0.18 | 0.18 | 0.01 | 20 | 0.77 | yes | one group |
| agg-join | base | `r <- CNT z; x (A(x,y) AND B(y,z))` | 0.40 | 0.40 | 0.11 | 13 | 0.34 | 0.34 | 0.11 | 22 | 0.35 | 0.35 | 0.11 | 21 | 0.86 | yes | aggregation of a join |
| aggonce-cnt5 | base | `r <- CNT y; x ONCE[0,5] A(x,y)` | 0.68 | 0.68 | 0.46 | 14 | 0.61 | 0.61 | 0.44 | 23 | 0.63 | 0.62 | 0.46 | 22 | 0.90 | yes | grouped count of the window |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | 0.95 | 0.95 | 0.73 | 16 | 0.88 | 0.88 | 0.71 | 24 | 0.89 | 0.89 | 0.72 | 23 | 0.92 | yes |  |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | 1.34 | 1.34 | 1.13 | 31 | 1.23 | 1.23 | 1.07 | 39 | 1.28 | 1.28 | 1.12 | 39 | 0.92 | yes |  |
| aggonce-sum5 | base | `r <- SUM y; x ONCE[0,5] A(x,y)` | 0.69 | 0.69 | 0.48 | 14 | 0.62 | 0.62 | 0.46 | 23 | 0.63 | 0.63 | 0.47 | 22 | 0.90 | yes |  |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | 0.98 | 0.98 | 0.76 | 16 | 0.91 | 0.90 | 0.74 | 24 | 0.91 | 0.91 | 0.74 | 24 | 0.93 | yes |  |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | 1.46 | 1.46 | 1.25 | 31 | 1.36 | 1.35 | 1.19 | 40 | 1.38 | 1.38 | 1.21 | 39 | 0.93 | yes |  |
| aggonce-min5 | base | `r <- MIN y; x ONCE[0,5] A(x,y)` | 0.85 | 0.85 | 0.63 | 14 | 0.81 | 0.80 | 0.63 | 23 | 0.82 | 0.81 | 0.65 | 22 | 0.95 | yes | the extremum leaves with its tuple: an order per group |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | 1.16 | 1.15 | 0.94 | 17 | 1.10 | 1.10 | 0.93 | 26 | 1.12 | 1.11 | 0.94 | 25 | 0.94 | yes |  |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | 1.13 | 1.13 | 0.91 | 17 | 1.10 | 1.08 | 0.92 | 26 | 1.11 | 1.10 | 0.93 | 25 | 0.97 | yes |  |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | 1.11 | 1.10 | 0.89 | 14 | 1.03 | 1.03 | 0.86 | 23 | 1.02 | 1.02 | 0.85 | 22 | 0.93 | yes |  |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | 1.64 | 1.63 | 1.42 | 16 | 1.53 | 1.53 | 1.37 | 25 | 1.52 | 1.52 | 1.35 | 24 | 0.94 | yes |  |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | 1.37 | 1.37 | 1.15 | 15 | 1.27 | 1.27 | 1.10 | 23 | 1.30 | 1.29 | 1.12 | 23 | 0.92 | yes |  |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | 1.92 | 1.92 | 1.70 | 16 | 1.79 | 1.78 | 1.62 | 24 | 1.84 | 1.84 | 1.67 | 24 | 0.93 | yes |  |
| aggonce-c5 | base | `r <- CNT x ONCE[0,5] C(x)` | 0.19 | 0.19 | 0.04 | 13 | 0.14 | 0.14 | 0.04 | 21 | 0.14 | 0.14 | 0.04 | 21 | 0.71 | yes | closed left operand, no group: the fused window |
| aggonce-c50 | base | `r <- CNT x ONCE[0,50] C(x)` | 0.22 | 0.22 | 0.07 | 14 | 0.16 | 0.16 | 0.05 | 22 | 0.16 | 0.15 | 0.05 | 21 | 0.71 | yes |  |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.21 | 0.21 | 0.06 | 16 | 0.15 | 0.15 | 0.05 | 24 | 0.15 | 0.15 | 0.05 | 23 | 0.71 | yes |  |
| aggonce-c2000 | base | `r <- CNT x ONCE[0,2000] C(x)` | 0.21 | 0.21 | 0.06 | 19 | 0.15 | 0.15 | 0.05 | 27 | 0.15 | 0.15 | 0.05 | 26 | 0.71 | yes |  |
| aggonce-wide | base | `r <- CNT z; x,y ONCE[0,5] D(x,y,z)` | 0.33 | 0.33 | 0.17 | 13 | 0.28 | 0.28 | 0.17 | 22 | 0.28 | 0.28 | 0.17 | 21 | 0.85 | yes | two group columns over a ternary window |
| aggonce-rate10 | rate10 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.36 | 0.36 | 0.30 | 14 | 0.34 | 0.34 | 0.29 | 23 | 0.34 | 0.34 | 0.29 | 21 | 0.93 | yes | the same sum as the rate and the domain grow |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.52 | 1.51 | 1.09 | 16 | 1.35 | 1.35 | 1.02 | 25 | 1.38 | 1.37 | 1.04 | 24 | 0.89 | yes |  |
| aggonce-dom50 | dom50 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.56 | 0.56 | 0.36 | 15 | 0.49 | 0.49 | 0.33 | 23 | 0.50 | 0.50 | 0.34 | 23 | 0.87 | yes | 50 groups, many tuples each |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.78 | 1.77 | 1.56 | 15 | 1.64 | 1.63 | 1.47 | 24 | 1.68 | 1.68 | 1.52 | 23 | 0.92 | yes | up to 840 groups of one or two tuples |
| aggev-cnt5 | base | `r <- CNT y; x EVENTUALLY[0,5] A(x,y)` | 0.83 | 0.82 | 0.61 | 14 | 0.76 | 0.76 | 0.60 | 22 | 0.81 | 0.80 | 0.63 | 22 | 0.92 | yes | the window completes late |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | 1.02 | 1.02 | 0.80 | 15 | 0.96 | 0.95 | 0.79 | 24 | 0.98 | 0.98 | 0.81 | 23 | 0.94 | yes |  |
| aggguard-cnt | base | `A(x,y) AND (r <- CNT z; y B(y,z)) AND r < 3` | 0.48 | 0.48 | 0.19 | 13 | 0.42 | 0.42 | 0.18 | 22 | 0.43 | 0.43 | 0.18 | 21 | 0.87 | yes | aggregate joined and filtered |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | 0.75 | 0.75 | 0.52 | 15 | 0.68 | 0.67 | 0.49 | 24 | 0.69 | 0.68 | 0.50 | 23 | 0.90 | yes | aggregate of a window, guarded |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | 1.03 | 1.03 | 0.80 | 15 | 0.92 | 0.92 | 0.74 | 24 | 0.98 | 0.98 | 0.80 | 23 | 0.89 | yes | aggregate of a window, anti-joined |
| let-once | base | `LET P(x) = ONCE[0,50] C(x) IN A(x,y) AND P(x)` | 0.35 | 0.35 | 0.12 | 14 | 0.29 | 0.29 | 0.11 | 22 | 0.30 | 0.30 | 0.12 | 21 | 0.82 | yes | a window bound once, used as a predicate |
| let-twice | base | `LET Q(x,y) = A(x,y) AND B(y,x) IN Q(x,y) AND ONCE[0,50] Q(y,x)` | 0.36 | 0.36 | 0.06 | 13 | 0.30 | 0.30 | 0.06 | 22 | 0.30 | 0.30 | 0.05 | 21 | 0.84 | yes | one definition used twice, permuted |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.40 | 0.40 | 0.09 | 13 | 0.34 | 0.34 | 0.09 | 22 | 0.35 | 0.35 | 0.09 | 21 | 0.85 | yes | a negated definition |
| let-nested | base | `LET P(x,y) = A(x,y) AND NOT B(x,y) IN LET Q(x) = EXISTS y. P(x,y) IN C(x) AND Q(x)` | 0.43 | 0.43 | 0.12 | 13 | 0.36 | 0.36 | 0.11 | 22 | 0.36 | 0.36 | 0.10 | 21 | 0.85 | yes | two levels |
| wide-once5 | base | `D(x,y,z) AND ONCE[0,5] D(x,y,z)` | 0.25 | 0.24 | 0.08 | 13 | 0.19 | 0.19 | 0.08 | 22 | 0.19 | 0.19 | 0.08 | 21 | 0.77 | yes | three-column tuples in the window |
| wide-once50 | base | `D(x,y,z) AND ONCE[0,50] D(x,y,z)` | 0.30 | 0.30 | 0.14 | 14 | 0.24 | 0.24 | 0.13 | 23 | 0.24 | 0.24 | 0.13 | 22 | 0.80 | yes |  |
| wide-once500 | base | `D(x,y,z) AND ONCE[0,500] D(x,y,z)` | 0.44 | 0.43 | 0.28 | 20 | 0.37 | 0.37 | 0.26 | 29 | 0.37 | 0.37 | 0.26 | 28 | 0.86 | yes |  |
| wide-first | base | `D(x,y,z) AND NOT ONCE[1,50] D(x,y,z)` | 0.30 | 0.30 | 0.14 | 14 | 0.24 | 0.24 | 0.13 | 23 | 0.24 | 0.24 | 0.13 | 22 | 0.82 | yes | first occurrence of a ternary tuple |
| wide-ev | base | `D(x,y,z) AND EVENTUALLY[0,20] D(x,y,z)` | 0.27 | 0.27 | 0.11 | 14 | 0.21 | 0.21 | 0.10 | 22 | 0.22 | 0.22 | 0.11 | 21 | 0.79 | yes |  |
| wide-since | base | `D(x,y,z) SINCE[0,20] D(z,y,x)` | 0.22 | 0.22 | 0.06 | 13 | 0.17 | 0.16 | 0.05 | 22 | 0.17 | 0.16 | 0.05 | 21 | 0.76 | yes | Since with permuted ternary operands |
| wide-until | base | `D(x,y,z) UNTIL[0,20] D(z,y,x)` | 0.23 | 0.23 | 0.07 | 13 | 0.17 | 0.17 | 0.06 | 22 | 0.17 | 0.17 | 0.06 | 21 | 0.74 | yes |  |
| wide-oncejoin | base | `D(x,y,z) AND ONCE[0,50] (A(x,y) AND B(y,z))` | 0.49 | 0.48 | 0.17 | 14 | 0.43 | 0.43 | 0.16 | 22 | 0.45 | 0.44 | 0.17 | 22 | 0.89 | yes | a join inside the window |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 0.59 | 0.58 | 0.25 | 13 | 0.53 | 0.53 | 0.25 | 22 | 0.53 | 0.53 | 0.25 | 21 | 0.91 | yes | 88 tuples in the window |
| long-g100 | long | `A(x,y) AND ONCE[0,100] B(x,y)` | 0.83 | 0.82 | 0.48 | 15 | 0.79 | 0.78 | 0.49 | 23 | 0.79 | 0.78 | 0.49 | 23 | 0.95 | yes | 808 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | 1.45 | 1.44 | 1.11 | 23 | 1.38 | 1.38 | 1.10 | 32 | 1.42 | 1.42 | 1.14 | 31 | 0.95 | yes | 8008 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.46 | 1.46 | 1.12 | 88 | 1.45 | 1.44 | 1.16 | 97 | 1.47 | 1.46 | 1.18 | 96 | 1.00 | yes | 80008: twice the 40000 possible tuples |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | 0.80 | 0.80 | 0.54 | 15 | 0.75 | 0.74 | 0.54 | 23 | 0.75 | 0.75 | 0.55 | 23 | 0.93 | yes |  |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | 1.29 | 1.28 | 1.02 | 86 | 1.21 | 1.21 | 1.01 | 96 | 1.24 | 1.23 | 1.04 | 96 | 0.94 | yes |  |
| long-ev100 | long | `A(x,y) AND NOT EVENTUALLY[0,100] B(x,y)` | 0.94 | 0.93 | 0.60 | 15 | 0.88 | 0.88 | 0.59 | 24 | 0.88 | 0.88 | 0.59 | 23 | 0.93 | yes | 100 time points buffered |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | 1.68 | 1.67 | 1.33 | 28 | 1.63 | 1.63 | 1.35 | 38 | 1.62 | 1.61 | 1.33 | 37 | 0.97 | yes | 1000 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 0.48 | 0.48 | 0.18 | 14 | 0.40 | 0.40 | 0.17 | 22 | 0.40 | 0.40 | 0.17 | 22 | 0.84 | yes |  |
| long-cnt100 | long | `r <- CNT x ONCE[0,100] C(x)` | 0.36 | 0.36 | 0.15 | 14 | 0.27 | 0.27 | 0.12 | 22 | 0.27 | 0.27 | 0.12 | 21 | 0.75 | yes | the fused count over 400 tuples |
| long-cnt10000 | long | `r <- CNT x ONCE[0,10000] C(x)` | 0.33 | 0.33 | 0.12 | 28 | 0.25 | 0.25 | 0.10 | 35 | 0.25 | 0.25 | 0.10 | 35 | 0.76 | yes | over 40000 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | 2.46 | 2.43 | 2.17 | 15 | 2.29 | 2.28 | 2.09 | 24 | 2.32 | 2.31 | 2.11 | 23 | 0.93 | yes | grouped sum over 800 tuples |
| pol-p2 | base | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,6] C(y)` | 0.34 | 0.33 | 0.10 | 14 | 0.28 | 0.27 | 0.09 | 22 | 0.29 | 0.28 | 0.10 | 21 | 0.82 | yes | P2: no report within six seconds |
| pol-p3 | base | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.52 | 0.50 | 0.21 | 14 | 0.45 | 0.44 | 0.20 | 23 | 0.46 | 0.45 | 0.20 | 22 | 0.87 | yes | P3: no earlier authorisation |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | 1.09 | 1.09 | 0.78 | 17 | 1.04 | 1.03 | 0.78 | 25 | 1.08 | 1.07 | 0.80 | 24 | 0.95 | yes | an A without a matching B in the window |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | 0.67 | 0.66 | 0.35 | 14 | 0.59 | 0.58 | 0.33 | 22 | 0.61 | 0.60 | 0.34 | 22 | 0.88 | yes | a nested chain of conditions |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | 0.63 | 0.61 | 0.40 | 16 | 0.54 | 0.53 | 0.36 | 25 | 0.54 | 0.53 | 0.37 | 25 | 0.87 | yes | a count over a window against a threshold |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.66 | 0.65 | 0.42 | 16 | 0.59 | 0.59 | 0.42 | 25 | 0.60 | 0.59 | 0.41 | 24 | 0.90 | yes | a sum over a window, anti-joined and thresholded |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | 0.55 | 0.55 | 0.26 | 15 | 0.50 | 0.49 | 0.25 | 23 | 0.52 | 0.52 | 0.27 | 22 | 0.90 | yes | first occurrence of a joined pair |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 1.11 | 1.08 | 0.77 | 19 | 1.08 | 1.07 | 0.81 | 28 | 1.05 | 1.03 | 0.77 | 27 | 0.98 | yes | past and future conditions together |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 1.36 | 1.36 | 1.04 | 34 | 1.30 | 1.30 | 1.05 | 42 | 1.22 | 1.22 | 0.96 | 45 | 0.96 | yes | the same on the bursty log |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 0.36 | 0.36 | 0.13 | 14 | 0.30 | 0.30 | 0.12 | 22 | 0.31 | 0.31 | 0.13 | 21 | 0.82 | yes | a Let-bound condition used positively and negatively |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.32 | 0.32 | 0.02 | 13 | 0.26 | 0.26 | 0.02 | 22 | 0.26 | 0.26 | 0.02 | 21 | 0.82 | yes | a one-test past regex, guarded |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.35 | 0.35 | 0.06 | 14 | 0.29 | 0.29 | 0.05 | 22 | 0.30 | 0.30 | 0.05 | 21 | 0.83 | yes | the same over a longer window |
| match-palt | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? + B(x,y)?)` | 0.40 | 0.39 | 0.10 | 14 | 0.34 | 0.34 | 0.10 | 22 | 0.35 | 0.35 | 0.10 | 21 | 0.85 | yes | a choice: two tables per step |
| match-pseq | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? . B(x,y)?)` | 0.36 | 0.36 | 0.06 | 13 | 0.29 | 0.29 | 0.06 | 22 | 0.31 | 0.31 | 0.06 | 21 | 0.82 | yes | a concatenation: the derivative walks two states |
| match-pstar | base | `A(x,y) AND MATCHP[0,10] (B(x,y)? . (A(x,y)? . B(x,y)?)*)` | 0.45 | 0.45 | 0.16 | 13 | 0.38 | 0.38 | 0.14 | 22 | 0.38 | 0.38 | 0.14 | 21 | 0.83 | yes | a star: the derivative set grows |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.34 | 0.34 | 0.05 | 14 | 0.28 | 0.28 | 0.05 | 22 | 0.29 | 0.29 | 0.04 | 22 | 0.83 | yes | the future twin, which buffers the window |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 0.45 | 0.45 | 0.16 | 15 | 0.40 | 0.40 | 0.16 | 23 | 0.40 | 0.40 | 0.15 | 22 | 0.89 | yes | a choice in the future |
| match-fseq | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? . B(x,y)?)` | 0.36 | 0.36 | 0.07 | 14 | 0.30 | 0.30 | 0.07 | 23 | 0.31 | 0.31 | 0.06 | 22 | 0.84 | yes | a concatenation in the future |
| match-fburst | burst | `A(x,y) AND MATCHF[0,3] B(x,y)?` | 0.66 | 0.66 | 0.37 | 20 | 0.52 | 0.52 | 0.28 | 28 | 0.58 | 0.58 | 0.33 | 27 | 0.78 | yes | the future regex on the bursty log |
| match-pnarrow | base | `C(x) AND MATCHP[0,20] (EXISTS y. A(x,y))?` | 0.33 | 0.33 | 0.10 | 13 | 0.27 | 0.27 | 0.10 | 22 | 0.27 | 0.27 | 0.09 | 21 | 0.83 | yes | the operand is narrower than the node's frame |
| match-pcnt | base | `r <- CNT x MATCHP[0,20] C(x)?` | 0.19 | 0.18 | 0.03 | 13 | 0.13 | 0.13 | 0.03 | 21 | 0.13 | 0.13 | 0.03 | 20 | 0.69 | yes | an aggregate over a past regex |
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | 0.42 | 0.42 | 0.13 | 14 | 0.36 | 0.36 | 0.12 | 22 | 0.37 | 0.37 | 0.12 | 21 | 0.85 | yes | a short window, the trigger at the conjunct's frame |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | 0.44 | 0.44 | 0.15 | 15 | 0.38 | 0.38 | 0.14 | 24 | 0.39 | 0.38 | 0.14 | 22 | 0.87 | yes | a longer window |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | 0.62 | 0.62 | 0.33 | 14 | 0.56 | 0.56 | 0.33 | 23 | 0.58 | 0.58 | 0.33 | 22 | 0.91 | yes | a positive lower bound: the window starts empty |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | 0.43 | 0.43 | 0.14 | 47 | 0.37 | 0.37 | 0.13 | 55 | 0.38 | 0.38 | 0.13 | 55 | 0.86 | yes | unbounded |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | 0.45 | 0.45 | 0.14 | 14 | 0.38 | 0.38 | 0.13 | 22 | 0.39 | 0.39 | 0.13 | 21 | 0.85 | yes | the trigger narrower than the conjunct |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.25 | 0.25 | 0.01 | 22 | 0.25 | 0.25 | 0.01 | 21 | - | yes | PAST_ALWAYS as a conjunct: the left operand B(x,y) AND FALSE |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.08 | 4.08 | 3.78 | 17 | 0.36 | 0.36 | 0.12 | 22 | 0.37 | 0.37 | 0.13 | 21 | 0.09 | NO | the release twin of atrig-5 |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | - | - | - | 0.40 | 0.40 | 0.16 | 23 | 0.41 | 0.41 | 0.17 | 23 | - | yes | a longer window |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | - | - | - | 0.57 | 0.57 | 0.33 | 23 | 0.59 | 0.59 | 0.34 | 22 | - | yes | a positive lower bound |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.08 | 2.07 | 1.76 | 17 | 0.42 | 0.41 | 0.16 | 23 | 0.42 | 0.42 | 0.16 | 22 | 0.20 | NO | the release narrower than the conjunct |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.02 | 4.01 | 3.72 | 17 | 0.33 | 0.33 | 0.09 | 22 | 0.35 | 0.35 | 0.10 | 22 | 0.08 | NO | releases that decide the verdict |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | - | - | - | 0.83 | 0.82 | 0.59 | 99 | 0.84 | 0.84 | 0.59 | 98 | - | yes | a negated left operand through the freeze rewrite |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.86 | 0.86 | 0.62 | 24 | 0.89 | 0.89 | 0.65 | 24 | - | yes | a temporal conjunct |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.26 | 0.26 | 0.02 | 23 | 0.27 | 0.27 | 0.02 | 22 | - | yes | ALWAYS as a conjunct: the left operand B(x,y) AND FALSE (Rewriting.thy) |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 20 | 0.02 | 0.02 | 0.00 | 20 | 0.90 | yes | no temporal operator under the freeze: the cost of FRZ itself |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.05 | 0.05 | 0.03 | 21 | 0.95 | yes | a past window over the frozen predicate |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.08 | 0.08 | 0.06 | 14 | 0.08 | 0.08 | 0.05 | 23 | 0.08 | 0.08 | 0.06 | 22 | 0.90 | yes | a wider one |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | 0.22 | 0.22 | 0.19 | 18 | 0.14 | 0.14 | 0.11 | 27 | 0.22 | 0.22 | 0.19 | 27 | 0.63 | yes | wider still |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 0.16 | 0.16 | 0.13 | 24 | 0.13 | 0.13 | 0.11 | 33 | 0.13 | 0.13 | 0.11 | 32 | 0.85 | yes | the unbounded past |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.04 | 14 | 0.06 | 0.06 | 0.03 | 22 | 0.06 | 0.06 | 0.04 | 21 | 0.93 | yes | a window that misses the current time point |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 21 | 0.02 | 0.02 | 0.00 | 20 | 0.88 | yes | the previous time point |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.01 | 14 | 0.04 | 0.04 | 0.01 | 22 | 0.04 | 0.04 | 0.01 | 21 | 0.94 | yes | a Since whose interval misses the current time point |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.06 | 0.05 | 0.03 | 21 | 0.92 | yes | the future dual of frz-oncelb |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 21 | 0.03 | 0.03 | 0.00 | 20 | 0.96 | yes | and of frz-sincelb |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.08 | 0.08 | 0.06 | 16 | 0.08 | 0.08 | 0.05 | 25 | 0.08 | 0.08 | 0.06 | 24 | 0.95 | yes | a frozen formula that lags: the window is replayed |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.17 | 0.17 | 0.15 | 19 | 0.17 | 0.17 | 0.15 | 28 | 0.18 | 0.18 | 0.15 | 27 | 0.97 | yes | it lags, and the frozen predicate is negated: nothing to hoist |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.14 | 0.14 | 0.12 | 18 | 0.14 | 0.14 | 0.12 | 26 | 0.14 | 0.14 | 0.12 | 26 | 0.96 | yes | it lags, and the frozen predicate is the left operand of a Since |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.08 | 0.08 | 0.06 | 18 | 0.08 | 0.08 | 0.06 | 26 | 0.08 | 0.08 | 0.06 | 24 | 0.93 | yes | frz-neglag with a lag of 30 time points: many pending verdicts |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.17 | 0.17 | 0.15 | 19 | 0.17 | 0.17 | 0.14 | 27 | 0.17 | 0.17 | 0.15 | 27 | 0.97 | yes | and frz-sincelag |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 20 | 0.02 | 0.02 | 0.00 | 20 | 0.92 | yes | the next time point |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.05 | 0.05 | 0.03 | 21 | 0.96 | yes | a future window |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.01 | 14 | 0.04 | 0.04 | 0.01 | 22 | 0.04 | 0.04 | 0.01 | 21 | 0.98 | yes | the frozen predicate in Since's right operand |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.02 | 0.02 | 0.01 | 13 | 0.02 | 0.02 | 0.01 | 21 | 0.03 | 0.03 | 0.01 | 20 | 1.00 | yes | and in Until's |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.04 | 0.04 | 0.03 | 22 | 0.05 | 0.05 | 0.03 | 21 | 0.95 | yes | a temporal formula frozen |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.03 | 0.03 | 0.02 | 13 | 0.03 | 0.03 | 0.02 | 21 | 0.04 | 0.03 | 0.02 | 21 | 0.99 | yes | two freezes, nested |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 0.06 | 0.06 | 0.03 | 14 | 0.06 | 0.06 | 0.03 | 22 | 0.06 | 0.06 | 0.03 | 22 | 0.96 | yes | a binary frozen predicate |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | 0.07 | 0.07 | 0.05 | 14 | 0.07 | 0.07 | 0.05 | 22 | 0.07 | 0.07 | 0.05 | 22 | 0.93 | yes | an aggregation over the frozen window |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 22 | 0.04 | 0.04 | 0.02 | 21 | 0.94 | yes | a projection over it |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 22 | 0.04 | 0.04 | 0.02 | 21 | 0.98 | yes | the freeze under a conjunction |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.03 | 14 | 0.04 | 0.04 | 0.03 | 22 | 0.05 | 0.05 | 0.03 | 21 | 0.95 | yes | frz-once20 on 250 time points |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.16 | 0.16 | 0.12 | 15 | 0.14 | 0.14 | 0.11 | 23 | 0.16 | 0.16 | 0.12 | 23 | 0.89 | yes | and on 1000 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 20 | 0.02 | 0.02 | 0.00 | 20 | 1.01 | yes | frz-now on 250 time points |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.00 | 13 | 0.04 | 0.04 | 0.00 | 21 | 0.04 | 0.04 | 0.00 | 20 | 0.85 | yes | and on 1000 |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | 1.31 | 1.30 | 1.15 | 38 | 0.58 | 0.58 | 0.48 | 33 | 0.56 | 0.55 | 0.45 | 32 | 0.44 | yes | nested releases with 0 in their intervals below a freeze: the right operands are shared |
| frzrw-once | base | `C(x) AND ONCE[0,5] NOT B(x,x)` | 0.24 | 0.24 | 0.01 | 13 | 0.19 | 0.19 | 0.01 | 22 | 0.19 | 0.19 | 0.01 | 21 | 0.79 | yes | the guard frozen into a past window |
| frzrw-once20 | base | `C(x) AND ONCE[0,20] NOT B(x,x)` | 0.24 | 0.24 | 0.01 | 13 | 0.19 | 0.19 | 0.01 | 21 | 0.19 | 0.19 | 0.01 | 21 | 0.78 | yes | a wider one |
| frzrw-oncelb | base | `C(x) AND ONCE[2,10] NOT B(x,x)` | 0.42 | 0.42 | 0.19 | 22 | 0.38 | 0.38 | 0.21 | 24 | 0.37 | 0.37 | 0.19 | 24 | 0.92 | yes | a window that misses the current time point |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | 0.34 | 0.34 | 0.04 | 14 | 0.29 | 0.29 | 0.05 | 22 | 0.29 | 0.28 | 0.04 | 21 | 0.85 | yes | a binary guard |
| frzrw-sincer | base | `C(x) AND (C(x) SINCE[0,5] NOT B(x,x))` | 0.24 | 0.24 | 0.01 | 13 | 0.19 | 0.19 | 0.01 | 22 | 0.19 | 0.19 | 0.01 | 21 | 0.80 | yes | into Since's right operand |
| frzrw-sincelb | base | `C(x) AND ((EXISTS y. A(x,y)) SINCE[1,5] NOT B(x,x))` | 0.85 | 0.85 | 0.54 | 52 | 0.72 | 0.72 | 0.46 | 23 | 0.74 | 0.74 | 0.47 | 22 | 0.84 | yes | and with an interval that misses the current time point |
| frzrw-ev | base | `C(x) AND EVENTUALLY[0,5] NOT B(x,x)` | 0.25 | 0.25 | 0.02 | 13 | 0.20 | 0.20 | 0.02 | 22 | 0.20 | 0.20 | 0.02 | 21 | 0.79 | yes | into a future window |
| frzrw-untilr | base | `C(x) AND (C(x) UNTIL[0,5] NOT B(x,x))` | 0.25 | 0.25 | 0.02 | 13 | 0.20 | 0.20 | 0.02 | 22 | 0.20 | 0.20 | 0.02 | 21 | 0.79 | yes | into Until's right operand |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | 0.75 | 0.75 | 0.44 | 62 | 0.44 | 0.44 | 0.17 | 22 | 0.45 | 0.45 | 0.18 | 22 | 0.58 | yes | a rare guard outside a negated Since, whose left operand restricts the right one by NEXT |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | 0.69 | 0.69 | 0.35 | 20 | 0.38 | 0.38 | 0.10 | 22 | 0.39 | 0.38 | 0.09 | 22 | 0.55 | yes | and outside a disjunction |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | - | - | - | 0.50 | 0.50 | 0.23 | 52 | 0.51 | 0.51 | 0.24 | 51 | - | yes | a rare guard outside a Since with a large left operand: frozen |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | 1.69 | 1.69 | 1.40 | 86 | 0.41 | 0.41 | 0.17 | 22 | 0.42 | 0.42 | 0.17 | 22 | 0.24 | yes | an interval without 0: the left operand restricts the right one, without a guard |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | 1.19 | 1.19 | 0.89 | 15 | 0.38 | 0.38 | 0.14 | 22 | 0.39 | 0.39 | 0.14 | 21 | 0.32 | yes | and its future dual |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 2.95 | 2.95 | 2.80 | 142 | 0.20 | 0.20 | 0.08 | 22 | 0.20 | 0.20 | 0.08 | 22 | 0.07 | yes | below a past window, a frequent guard outside |
| rst-since1-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y))` | 2.18 | 2.18 | 1.87 | 147 | 0.46 | 0.46 | 0.20 | 22 | 0.47 | 0.47 | 0.20 | 22 | 0.21 | yes | and a rare guard outside |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 2.16 | 2.16 | 2.00 | 126 | 0.21 | 0.21 | 0.08 | 22 | 0.21 | 0.21 | 0.08 | 21 | 0.10 | yes | an interval with 0: only distance 0 needs the frequent guard |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 1.94 | 1.94 | 1.62 | 155 | 0.40 | 0.40 | 0.13 | 22 | 0.41 | 0.41 | 0.14 | 21 | 0.21 | yes | and a rare guard outside |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 1.52 | 1.52 | 1.37 | 83 | 0.29 | 0.29 | 0.16 | 25 | 0.28 | 0.28 | 0.16 | 24 | 0.19 | yes | a comparison as the right operand |
| rst-since0-d | base | `D(x,x,y) AND ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] x > 100)` | 0.56 | 0.56 | 0.25 | 26 | 0.41 | 0.41 | 0.14 | 22 | 0.42 | 0.42 | 0.15 | 22 | 0.73 | yes | and directly under a rare guard, where the split gains nothing |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 2.18 | 2.18 | 2.03 | 138 | 0.22 | 0.22 | 0.10 | 22 | 0.23 | 0.22 | 0.10 | 21 | 0.10 | yes | rst-since0-o with Until |
| inf-since | base | `A(x,y) SINCE[0,*) B(x,y)` | 0.43 | 0.43 | 0.14 | 46 | 0.38 | 0.38 | 0.14 | 55 | 0.39 | 0.39 | 0.14 | 54 | 0.88 | yes | unbounded Since |
| inf-sincelb | base | `A(x,y) SINCE[5,*) B(x,y)` | 0.41 | 0.41 | 0.12 | 47 | 0.35 | 0.35 | 0.11 | 55 | 0.37 | 0.37 | 0.12 | 54 | 0.86 | yes | with a lower bound |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | 1.32 | 1.32 | 1.09 | 81 | 1.21 | 1.21 | 1.03 | 81 | 1.28 | 1.27 | 1.09 | 84 | 0.92 | yes | with a negated left operand |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.30 | 0.30 | 0.01 | 13 | 0.25 | 0.25 | 0.01 | 22 | 0.25 | 0.25 | 0.01 | 21 | 0.83 | yes | Prev with an unbounded interval |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | 1.03 | 1.03 | 0.82 | 86 | 0.93 | 0.93 | 0.76 | 97 | 0.97 | 0.97 | 0.80 | 94 | 0.90 | yes | an aggregation over the whole past |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 0.37 | 0.37 | 0.06 | 13 | 0.31 | 0.31 | 0.06 | 22 | 0.32 | 0.32 | 0.06 | 21 | 0.85 | yes | an implication under a guard |
| der-forall | base | `C(x) AND FORALL y. (A(x,y) IMPLIES y < 150)` | 0.29 | 0.29 | 0.06 | 13 | 0.23 | 0.23 | 0.05 | 22 | 0.24 | 0.23 | 0.05 | 21 | 0.80 | yes | a universal quantifier: an anti-join with a filter |
| der-true | base | `A(x,y) AND TRUE` | 0.24 | 0.24 | 0.03 | 13 | 0.19 | 0.19 | 0.03 | 21 | 0.19 | 0.19 | 0.03 | 21 | 0.79 | yes | a trivially true conjunct |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.31 | 0.31 | 0.02 | 13 | 0.26 | 0.26 | 0.02 | 22 | 0.26 | 0.26 | 0.02 | 21 | 0.83 | yes | a trivially false disjunct |
| der-guardhist | base | `C(x) AND HISTORICALLY[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.53 | 0.53 | 0.22 | 14 | 0.46 | 0.46 | 0.21 | 22 | 0.46 | 0.46 | 0.20 | 21 | 0.88 | yes | a guarded past Always |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.54 | 0.54 | 0.23 | 14 | 0.47 | 0.47 | 0.22 | 22 | 0.48 | 0.48 | 0.22 | 22 | 0.88 | yes | a guarded future Always |
| term-mul | base | `A(x,y) AND z = x * y` | 0.29 | 0.29 | 0.08 | 13 | 0.24 | 0.24 | 0.07 | 21 | 0.24 | 0.24 | 0.07 | 20 | 0.82 | yes | multiplication |
| term-mod | base | `A(x,y) AND z = x MOD 7` | 0.29 | 0.29 | 0.07 | 13 | 0.23 | 0.23 | 0.07 | 21 | 0.24 | 0.24 | 0.07 | 20 | 0.82 | yes | remainder |
| term-div | base | `A(x,y) AND z = x / 3` | 0.28 | 0.28 | 0.07 | 13 | 0.23 | 0.23 | 0.07 | 21 | 0.23 | 0.23 | 0.07 | 20 | 0.82 | yes | division |
| term-neg | base | `A(x,y) AND z = -x` | 0.28 | 0.28 | 0.07 | 13 | 0.23 | 0.23 | 0.06 | 21 | 0.23 | 0.23 | 0.06 | 20 | 0.81 | yes | negation |
| term-i2f | base | `A(x,y) AND z = i2f(x)` | 0.36 | 0.36 | 0.15 | 13 | 0.31 | 0.31 | 0.14 | 21 | 0.31 | 0.31 | 0.14 | 21 | 0.85 | yes | to a float |
| term-f2i | base | `A(x,y) AND z = f2i(i2f(x) + 0.5)` | 0.28 | 0.28 | 0.07 | 13 | 0.23 | 0.23 | 0.07 | 21 | 0.23 | 0.23 | 0.07 | 20 | 0.83 | yes | float arithmetic and back |
| term-modfilt | base | `A(x,y) AND x MOD 10 = 0` | 0.23 | 0.23 | 0.02 | 13 | 0.18 | 0.18 | 0.01 | 21 | 0.18 | 0.18 | 0.01 | 20 | 0.77 | yes | a constraint over a term |
| term-chain | base | `A(x,y) AND z = x + y AND w = z * 2 AND w < 300` | 0.33 | 0.33 | 0.12 | 13 | 0.28 | 0.28 | 0.12 | 21 | 0.28 | 0.28 | 0.11 | 21 | 0.84 | yes | assignments feeding assignments and a filter |
| term-tp | base | `A(x,y) AND tp(i)` | 0.28 | 0.28 | 0.07 | 13 | 0.23 | 0.23 | 0.06 | 21 | 0.23 | 0.23 | 0.07 | 21 | 0.80 | yes | the time point as a column |
| term-ts | base | `A(x,y) AND ts(t) AND t MOD 10 = 0` | 0.27 | 0.27 | 0.06 | 13 | 0.22 | 0.21 | 0.05 | 21 | 0.22 | 0.21 | 0.05 | 21 | 0.80 | yes | the timestamp as a column, filtered |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | 1.48 | 1.48 | 1.27 | 15 | 1.38 | 1.37 | 1.21 | 24 | 1.40 | 1.39 | 1.23 | 23 | 0.93 | yes | AVG over a past window |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | 2.18 | 2.13 | 1.92 | 17 | 2.07 | 2.03 | 1.87 | 26 | 2.10 | 2.06 | 1.90 | 26 | 0.95 | yes | MED over a wide one |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 0.65 | 0.63 | 0.34 | 14 | 0.58 | 0.58 | 0.34 | 23 | 0.59 | 0.59 | 0.34 | 22 | 0.90 | yes | over a Since |
| agg-until | base | `r <- SUM y; x (B(x,y) UNTIL[0,5] A(x,y))` | 0.63 | 0.63 | 0.33 | 14 | 0.57 | 0.57 | 0.33 | 23 | 0.57 | 0.57 | 0.33 | 22 | 0.90 | yes | over an Until |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | 1.65 | 1.64 | 1.42 | 15 | 1.56 | 1.56 | 1.40 | 24 | 1.59 | 1.59 | 1.42 | 23 | 0.95 | yes | AVG over a future window |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | 1.20 | 1.20 | 0.98 | 15 | 1.12 | 1.11 | 0.95 | 24 | 1.16 | 1.15 | 0.98 | 24 | 0.94 | yes | MIN over a future window |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | 0.77 | 0.77 | 0.56 | 14 | 0.69 | 0.69 | 0.53 | 23 | 0.72 | 0.72 | 0.55 | 22 | 0.90 | yes | an aggregation of an aggregation |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | 0.44 | 0.44 | 0.23 | 14 | 0.38 | 0.37 | 0.21 | 22 | 0.37 | 0.37 | 0.20 | 21 | 0.86 | yes | over a projected window |
| agg-empty | base | `r <- CNT y ONCE[0,5] (A(x,y) AND x < 0)` | 0.23 | 0.23 | 0.01 | 13 | 0.17 | 0.17 | 0.01 | 21 | 0.18 | 0.17 | 0.01 | 21 | 0.75 | yes | over an always empty table: the default value |
| agg-float | base | `r <- SUM z; x (A(x,y) AND z = i2f(y))` | 0.59 | 0.58 | 0.37 | 14 | 0.54 | 0.52 | 0.36 | 22 | 0.53 | 0.53 | 0.36 | 21 | 0.91 | yes | a sum of floats |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | 0.36 | 0.36 | 0.06 | 14 | 0.30 | 0.30 | 0.06 | 22 | 0.32 | 0.31 | 0.06 | 21 | 0.84 | yes | Trigger |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | 0.38 | 0.38 | 0.09 | 14 | 0.32 | 0.32 | 0.08 | 22 | 0.33 | 0.33 | 0.08 | 21 | 0.84 | yes | with a negated left operand |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | 0.37 | 0.37 | 0.14 | 34 | 0.31 | 0.30 | 0.13 | 41 | 0.31 | 0.31 | 0.13 | 40 | 0.82 | yes | over the unbounded past |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | 0.32 | 0.32 | 0.03 | 14 | 0.27 | 0.27 | 0.03 | 22 | 0.28 | 0.28 | 0.03 | 21 | 0.85 | yes | Release |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | 0.41 | 0.41 | 0.12 | 14 | 0.35 | 0.35 | 0.11 | 22 | 0.36 | 0.36 | 0.12 | 21 | 0.86 | yes | with a negated left operand |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | 0.26 | 0.26 | 0.03 | 13 | 0.21 | 0.21 | 0.03 | 22 | 0.21 | 0.21 | 0.03 | 21 | 0.80 | yes | recursion through the past: reachability along A |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | 0.26 | 0.26 | 0.03 | 13 | 0.21 | 0.21 | 0.03 | 22 | 0.21 | 0.21 | 0.03 | 21 | 0.78 | yes | with a bounded step |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | 0.41 | 0.41 | 0.18 | 14 | 0.35 | 0.35 | 0.17 | 22 | 0.36 | 0.35 | 0.17 | 21 | 0.86 | yes | through a window |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.37 | 0.37 | 0.14 | 13 | 0.31 | 0.31 | 0.13 | 22 | 0.31 | 0.31 | 0.13 | 21 | 0.85 | yes | a state kept until B resets it |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | 2.15 | 2.12 | 2.06 | 26 | 1.85 | 1.81 | 1.77 | 34 | 2.11 | 2.05 | 2.00 | 34 | 0.86 | yes | a binary state; on a short log, its cost grows faster than the log |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | 0.30 | 0.30 | 0.10 | 13 | 0.25 | 0.25 | 0.09 | 22 | 0.25 | 0.25 | 0.09 | 21 | 0.83 | yes | unguarded past Always |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | 0.15 | 0.15 | 0.01 | 13 | 0.10 | 0.10 | 0.00 | 21 | 0.10 | 0.10 | 0.00 | 20 | 0.66 | yes | over a wider window |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | 0.30 | 0.30 | 0.10 | 13 | 0.25 | 0.25 | 0.09 | 22 | 0.25 | 0.25 | 0.09 | 21 | 0.82 | yes | unguarded future Always |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | 0.40 | 0.40 | 0.17 | 13 | 0.29 | 0.29 | 0.11 | 22 | 0.30 | 0.30 | 0.12 | 21 | 0.72 | yes | an equivalence |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | 0.25 | 0.25 | 0.02 | 13 | 0.20 | 0.20 | 0.02 | 22 | 0.20 | 0.20 | 0.02 | 21 | 0.79 | yes | the rewriter's freeze into a trigger |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | 0.26 | 0.26 | 0.03 | 13 | 0.21 | 0.21 | 0.03 | 22 | 0.21 | 0.21 | 0.03 | 21 | 0.79 | yes | and into a release |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 0.25 | 0.25 | 0.21 | 17 | 0.22 | 0.22 | 0.18 | 25 | 0.25 | 0.25 | 0.21 | 24 | 0.89 | yes | unary guard, bounded window of about 2000 A tuples |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | 0.15 | 0.15 | 0.11 | 31 | 0.16 | 0.15 | 0.12 | 38 | 0.14 | 0.14 | 0.10 | 39 | 1.03 | yes | unary guard, unbounded window |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 0.17 | 0.17 | 0.12 | 34 | 0.19 | 0.19 | 0.14 | 42 | 0.17 | 0.17 | 0.12 | 40 | 1.10 | yes | the guard shares the window's second column |
| probe-once-eq | miss | `A(x,y) AND ONCE A(x,y)` | 0.14 | 0.14 | 0.10 | 27 | 0.13 | 0.13 | 0.10 | 35 | 0.13 | 0.13 | 0.10 | 34 | 0.94 | yes | control: the guard binds all of the window's columns |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.18 | 0.18 | 0.12 | 37 | 0.21 | 0.21 | 0.16 | 44 | 0.17 | 0.17 | 0.12 | 43 | 1.14 | yes | unary guard, unbounded SINCE |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.26 | 0.26 | 0.21 | 17 | 0.23 | 0.23 | 0.19 | 25 | 0.26 | 0.26 | 0.22 | 25 | 0.87 | yes | unary guard, bounded future window |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | 0.15 | 0.15 | 0.11 | 31 | 0.16 | 0.16 | 0.12 | 39 | 0.15 | 0.14 | 0.11 | 37 | 1.06 | yes | the window bound by LET |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 22 | 0.02 | 0.02 | 0.02 | 21 | - | yes | linear transitive closure, a chain of 100 edges: 100 rounds, 5050 pairs |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.07 | 0.07 | 0.06 | 29 | 0.07 | 0.07 | 0.07 | 29 | - | yes | 200 edges |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.30 | 0.30 | 0.29 | 59 | 0.32 | 0.32 | 0.31 | 61 | - | yes | 400 edges, 80200 pairs |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 24 | 0.04 | 0.04 | 0.03 | 24 | - | yes | a random graph, 300 edges over 200 nodes |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.23 | 0.23 | 0.23 | 47 | 0.25 | 0.25 | 0.25 | 49 | - | yes | the left-recursive mirror, also linear |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.03 | 0.03 | 0.03 | 24 | 0.03 | 0.03 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 22 | 0.02 | 0.02 | 0.02 | 22 | - | yes | the closure by squaring, which the preparation evaluates as the linear closure |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 24 | 0.04 | 0.04 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.30 | 0.30 | 0.29 | 60 | 0.32 | 0.32 | 0.31 | 62 | - | yes | 400 edges |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 22 | 0.02 | 0.02 | 0.02 | 22 | - | yes | both orders swapped |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.85 | 0.85 | 0.75 | 114 | 0.89 | 0.88 | 0.78 | 119 | - | yes | a chain of 100 edges beside 100 000 disjoint ones: the linear closure's 100 rounds each scan the large base relation |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error | - | - | - | 2.17 | 2.17 | 2.16 | 300 | 2.29 | 2.28 | 2.27 | 319 | - | yes | control: not a composition, stays naive |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error | - | - | - | 1.48 | 1.47 | 1.46 | 231 | 1.56 | 1.55 | 1.54 | 210 | - | yes | control: three factors, stays naive |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.29 | 0.29 | 0.28 | 55 | 0.30 | 0.30 | 0.30 | 56 | - | yes | a constant query: the whole closure is computed, then filtered |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 24 | 0.04 | 0.04 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.01 | 0.01 | 0.00 | 21 | 0.01 | 0.01 | 0.00 | 20 | - | yes | control: 3 edges per time point, the closure of each time point's own edges |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error | - | - | - | 0.61 | 0.61 | 0.60 | 38 | 0.60 | 0.60 | 0.60 | 37 | - | yes | reachability over all edges so far (600 by the end, over 600 nodes), recomputed at every time point |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error | - | - | - | 0.61 | 0.61 | 0.60 | 39 | 0.61 | 0.61 | 0.60 | 34 | - | yes | the same by squaring |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error | - | - | - | 0.02 | 0.02 | 0.01 | 23 | 0.03 | 0.03 | 0.02 | 22 | - | yes | single-source reachability on a chain of 4000 edges: 4000 rounds, each a one-tuple delta against the edge relation |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 23 | 0.03 | 0.03 | 0.02 | 23 | - | yes | the mirror: the edge relation is the first operand of the join |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error | - | - | - | 0.19 | 0.19 | 0.19 | 24 | 0.27 | 0.27 | 0.27 | 23 | - | yes | single-source reachability over a chain that grows by one edge per time point: the window is joined in every round |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error | - | - | - | 0.18 | 0.18 | 0.18 | 24 | 0.26 | 0.26 | 0.25 | 23 | - | yes | the same with the window bound by an outer LET |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | 2.70 | 2.70 | 2.48 | 17 | 1.10 | 1.10 | 0.94 | 23 | 1.19 | 1.19 | 1.02 | 22 | 0.41 | yes | the filter runs on each new A table, not on the window at every time point |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | 1.25 | 1.25 | 1.04 | 15 | 1.10 | 1.10 | 0.94 | 23 | 1.19 | 1.19 | 1.03 | 22 | 0.88 | yes | control: the comparison written inside by hand |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | 0.85 | 0.85 | 0.56 | 17 | 0.54 | 0.53 | 0.30 | 24 | 0.54 | 0.54 | 0.29 | 23 | 0.63 | yes | in a multiway conjunction |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 0.46 | 0.45 | 0.23 | 14 | 0.28 | 0.28 | 0.11 | 22 | 0.29 | 0.29 | 0.11 | 21 | 0.63 | yes | a unary left operand, a constant bound |
| cstr-until20 | base | `(C(x) UNTIL[0,20] A(x,y)) AND y < x` | 0.41 | 0.41 | 0.18 | 14 | 0.28 | 0.28 | 0.10 | 22 | 0.29 | 0.28 | 0.10 | 22 | 0.67 | yes | the future: filtered before it enters the Until's tables |
| cstr-burst-u5 | burst | `(A(x,y) UNTIL[0,5] B(x,y)) AND x < y` | 0.48 | 0.48 | 0.19 | 21 | 0.36 | 0.35 | 0.11 | 25 | 0.36 | 0.36 | 0.12 | 24 | 0.74 | yes | Until over many time points per timestamp |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.32 | 1.32 | 1.10 | 17 | 0.19 | 0.18 | 0.02 | 22 | 0.19 | 0.19 | 0.02 | 21 | 0.14 | yes | the constant instantiates A: the window holds only A(5,y) |
| ceq-once50-in | base | `ONCE[0,50] (A(x,y) AND x = 5)` | 0.24 | 0.24 | 0.02 | 13 | 0.18 | 0.18 | 0.02 | 22 | 0.18 | 0.18 | 0.01 | 21 | 0.76 | yes | control: the equality written inside by hand |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 0.41 | 0.41 | 0.25 | 14 | 0.12 | 0.12 | 0.01 | 21 | 0.12 | 0.12 | 0.01 | 20 | 0.28 | yes | two equalities instantiate one predicate |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 0.43 | 0.43 | 0.21 | 14 | 0.18 | 0.18 | 0.01 | 22 | 0.18 | 0.18 | 0.00 | 22 | 0.42 | yes | into the right operand of a Since |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 0.53 | 0.53 | 0.32 | 14 | 0.17 | 0.17 | 0.01 | 21 | 0.17 | 0.17 | 0.01 | 21 | 0.32 | yes | the future: instantiated before it enters the window |
| ceq-join | base | `A(x,y) AND B(y,z) AND x = 5` | 0.36 | 0.35 | 0.06 | 13 | 0.23 | 0.23 | -0.00 | 22 | 0.24 | 0.24 | -0.01 | 21 | 0.66 | yes | in a multiway conjunction, into the predicate binding x |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.56 | 1.56 | 1.34 | 17 | 0.18 | 0.18 | 0.02 | 22 | 0.19 | 0.19 | 0.02 | 21 | 0.12 | yes | an equality of two variables filters like x < y |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.03 | 1.03 | 1.01 | 25 | 0.08 | 0.08 | 0.07 | 32 | 1.00 | 1.00 | 0.98 | 33 | 0.08 | yes | the window itself: 10 of its 10000 tuples change per time point, 2 events probe it |
| state-flat-f | fast | `(ONCE[0,4] A(x,y)) AND B(y,z)` | 0.49 | 0.49 | 0.33 | 17 | 0.46 | 0.45 | 0.32 | 27 | 0.48 | 0.48 | 0.34 | 25 | 0.93 | yes | a fifth of 1500 tuples changes, 300 events probe |
| state-flat-m | mid | `(ONCE[0,39] A(x,y)) AND B(y,z)` | 0.43 | 0.43 | 0.39 | 20 | 0.34 | 0.34 | 0.30 | 29 | 0.43 | 0.42 | 0.39 | 28 | 0.78 | yes | in between: 100 of 4000 tuples change, 5 events probe |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 1.90 | 1.89 | 1.88 | 25 | 0.12 | 0.12 | 0.10 | 37 | 1.83 | 1.82 | 1.80 | 33 | 0.06 | yes | a LET whose two uses probe different columns |
| state-fraud-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.61 | 0.61 | 0.45 | 18 | 0.55 | 0.55 | 0.41 | 27 | 0.60 | 0.60 | 0.46 | 26 | 0.90 | yes | the same, changing fast |
| state-fraud-m | mid | `LET r(x,y) = ONCE[0,39] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.65 | 0.65 | 0.61 | 20 | 0.47 | 0.47 | 0.43 | 29 | 0.65 | 0.64 | 0.60 | 28 | 0.72 | yes | the same, in between |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | 1.02 | 1.02 | 1.00 | 36 | 0.14 | 0.14 | 0.13 | 41 | 0.99 | 0.99 | 0.97 | 45 | 0.14 | yes | a future window |
| state-since | slow | `((NOT C(x)) SINCE[0,1000] A(x,y)) AND B(y,z)` | 1.09 | 1.08 | 1.06 | 29 | 0.12 | 0.12 | 0.10 | 36 | 1.04 | 1.04 | 1.02 | 37 | 0.11 | yes | a window with removals by the left operand |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | 1.06 | 1.06 | 1.04 | 25 | 0.11 | 0.11 | 0.09 | 33 | 1.03 | 1.02 | 1.01 | 33 | 0.10 | yes | a union of the window with a few events |
| state-or-f | fast | `((ONCE[0,4] A(x,y)) OR A(y,x)) AND B(y,z)` | 0.58 | 0.58 | 0.42 | 18 | 0.53 | 0.53 | 0.39 | 25 | 0.58 | 0.57 | 0.43 | 26 | 0.92 | yes | the same, changing fast |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.02 | 1.02 | 1.01 | 25 | 0.08 | 0.08 | 0.07 | 30 | 1.00 | 1.00 | 0.98 | 33 | 0.08 | yes | the window of the previous time point |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.74 | 1.74 | 1.72 | 26 | 0.10 | 0.10 | 0.08 | 34 | 1.78 | 1.78 | 1.76 | 40 | 0.06 | yes | a comparison between the LET and the join |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | 0.94 | 0.94 | 0.92 | 25 | 0.09 | 0.09 | 0.07 | 31 | 0.92 | 0.91 | 0.90 | 33 | 0.09 | yes | a LET that permutes the window's columns |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 1.87 | 1.86 | 1.85 | 19 | 0.19 | 0.19 | 0.17 | 32 | 2.11 | 2.10 | 2.08 | 32 | 0.10 | yes | a use that permutes the LET's parameters: the bound variable is the first column |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 0.67 | 0.67 | 0.51 | 18 | 0.62 | 0.61 | 0.47 | 27 | 0.64 | 0.64 | 0.50 | 26 | 0.92 | yes | the same, changing fast |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | 1.40 | 1.40 | 1.38 | 17 | 0.23 | 0.22 | 0.21 | 30 | 1.47 | 1.47 | 1.45 | 29 | 0.16 | yes | uses in both orders |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.47 | 2.46 | 2.44 | 30 | 0.13 | 0.13 | 0.11 | 36 | 2.54 | 2.52 | 2.50 | 46 | 0.05 | yes | an anti-join that removes few tuples, in the LET's body |
| state-neg-f | fast | `LET r(x,y) = (ONCE[0,4] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 0.57 | 0.57 | 0.41 | 18 | 0.51 | 0.51 | 0.37 | 27 | 0.57 | 0.56 | 0.42 | 26 | 0.90 | yes | the same, changing fast |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 2.60 | 2.60 | 2.58 | 31 | 0.18 | 0.18 | 0.16 | 39 | 2.71 | 2.71 | 2.69 | 45 | 0.07 | yes | an anti-join with a small window |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | 1.04 | 1.03 | 1.02 | 24 | 0.08 | 0.08 | 0.06 | 31 | 0.99 | 0.99 | 0.97 | 33 | 0.08 | yes | the anti-join in the same conjunction as the join |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | 1.38 | 1.38 | 1.36 | 28 | 0.60 | 0.60 | 0.58 | 39 | 1.41 | 1.41 | 1.40 | 35 | 0.44 | yes | nested joins: two large windows in the LET's body |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | 1.47 | 1.47 | 1.46 | 18 | 0.95 | 0.95 | 0.94 | 28 | 1.47 | 1.47 | 1.45 | 26 | 0.65 | yes | two large windows joined: both sides are the result's size |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | 0.87 | 0.86 | 0.75 | 19 | 0.81 | 0.81 | 0.73 | 28 | 0.86 | 0.86 | 0.78 | 27 | 0.93 | yes | the same, changing fast |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 3.24 | 3.24 | 3.22 | 21 | 0.19 | 0.19 | 0.18 | 35 | 3.20 | 3.19 | 3.17 | 29 | 0.06 | yes | two large windows and a few events |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | 0.67 | 0.67 | 0.65 | 17 | 0.59 | 0.59 | 0.58 | 32 | 0.67 | 0.67 | 0.65 | 25 | 0.89 | yes | a triangle over windows: the closing step probes two of them |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.45 | 2.45 | 2.43 | 32 | 0.08 | 0.08 | 0.06 | 30 | 2.47 | 2.47 | 2.45 | 45 | 0.03 | yes | a state kept by a recursive definition |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | 2.34 | 2.34 | 2.30 | 57 | 0.32 | 0.32 | 0.29 | 58 | 2.21 | 2.21 | 2.17 | 78 | 0.14 | yes | the same with 100 insertions per time point |
| state-alt | alt | `(ONCE[0,49] A(x,y)) AND B(y,z)` | 1.07 | 1.07 | 0.99 | 30 | 0.83 | 0.83 | 0.76 | 37 | 1.02 | 1.02 | 0.95 | 38 | 0.78 | yes | 400 tuples enter at every second time point, none at the others |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.45 | 0.45 | 0.37 | 29 | 0.46 | 0.46 | 0.39 | 37 | 0.45 | 0.45 | 0.37 | 36 | 1.02 | yes | the same with two uses and no event that probes them: an index is a pure loss |
| state-jitter | jitter | `LET r(x,y) = ONCE[0,33] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.64 | 0.64 | 0.57 | 15 | 0.45 | 0.45 | 0.40 | 24 | 0.64 | 0.64 | 0.58 | 23 | 0.71 | yes | the change varies around the rate at which an index pays |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | 0.89 | 0.89 | 0.62 | 116 | 0.88 | 0.88 | 0.65 | 124 | 0.87 | 0.87 | 0.63 | 115 | 0.99 | yes | 300 tuples per time point that are nearly all in the window already |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | 0.76 | 0.76 | 0.49 | 103 | 0.77 | 0.76 | 0.53 | 116 | 0.76 | 0.75 | 0.51 | 120 | 1.02 | yes | the same, selected by an event |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 2.81 | 2.81 | 2.79 | 19 | 0.25 | 0.25 | 0.23 | 33 | 3.07 | 3.07 | 3.05 | 32 | 0.09 | yes | the first column of a window: 10 of 3000 tuples change |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 2.79 | 2.79 | 2.77 | 19 | 0.24 | 0.24 | 0.23 | 33 | 3.14 | 3.14 | 3.13 | 32 | 0.09 | yes | the same, negated |
| state-notex-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 0.75 | 0.75 | 0.59 | 18 | 0.72 | 0.72 | 0.58 | 27 | 0.74 | 0.73 | 0.59 | 25 | 0.95 | yes | the same, changing fast |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.51 | 2.50 | 2.48 | 18 | 0.25 | 0.25 | 0.23 | 33 | 2.81 | 2.80 | 2.78 | 32 | 0.10 | yes | the first column of the tuples that satisfy a comparison: a derived table of a derived table |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 1.83 | 1.81 | 1.80 | 20 | 0.19 | 0.19 | 0.18 | 33 | 2.07 | 2.07 | 2.05 | 34 | 0.11 | yes | an assignment between the LET and the join |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | - | - | - | 0.19 | 0.19 | 0.17 | 41 | timeout | - | - | - | - | yes | derived tables and no event that probes them |

## verimon against verimon/prev

| | verimon/prev | verimon |
|---|---|---|
| ok | 394 | 395 |
| timeout | 1 | 0 |
| refused | 0 | 0 |
| unmonitorable | 0 | 0 |
| error | 0 | 0 |

Over the 394 formulas both finish: geometric mean of verimon/verimon/prev = **0.89**, median 1.00, 234 where verimon is faster, 359 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/prev = **0.89**, median 1.00.
Peak RSS: geometric mean of verimon/verimon/prev = **1.02**, median 1.02, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: none

### By family

| family | n | both ok | geomean verimon/verimon/prev | min | max | CPU | RSS | verimon/prev timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.99 | 0.97 | 1.01 | 0.99 | 1.02 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.94 | 0.83 | 1.02 | 0.94 | 1.01 | 0 | 0 | 0 |
| andnot | 8 | 8 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| rel | 8 | 8 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 1.00 | 0.98 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| once | 16 | 16 | 1.00 | 0.98 | 1.05 | 1.00 | 1.01 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 1.00 | 0.99 | 1.00 | 1.00 | 1.02 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.99 | 0.98 | 1.00 | 0.99 | 1.02 | 0 | 0 | 0 |
| since | 13 | 13 | 1.00 | 0.98 | 1.07 | 1.00 | 1.01 | 0 | 0 | 0 |
| eventually | 8 | 8 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| until | 6 | 6 | 1.00 | 1.00 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| burst | 9 | 9 | 1.00 | 0.99 | 1.02 | 1.00 | 1.02 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.94 | 0.54 | 1.01 | 0.94 | 1.02 | 0 | 0 | 0 |
| agg | 8 | 8 | 1.00 | 0.99 | 1.02 | 1.00 | 1.02 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 1.00 | 0.98 | 1.02 | 1.00 | 1.02 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| let | 4 | 4 | 0.99 | 0.98 | 0.99 | 0.99 | 1.02 | 0 | 0 | 0 |
| wide | 8 | 8 | 1.00 | 0.99 | 1.00 | 1.00 | 1.01 | 0 | 0 | 0 |
| long | 12 | 12 | 1.00 | 0.98 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| policy | 10 | 10 | 1.01 | 0.99 | 1.06 | 1.01 | 1.01 | 0 | 0 | 0 |
| match | 11 | 11 | 1.00 | 0.99 | 1.02 | 1.00 | 1.02 | 0 | 0 | 0 |
| andtrigger | 6 | 6 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| andrelease | 8 | 8 | 1.00 | 1.00 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| frz | 30 | 30 | 1.00 | 0.79 | 1.07 | 0.99 | 1.02 | 0 | 0 | 0 |
| frz_rw | 11 | 11 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| restrict | 9 | 9 | 0.99 | 0.98 | 0.99 | 0.99 | 1.02 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.99 | 0.98 | 1.00 | 0.99 | 1.02 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.99 | 0.98 | 1.01 | 0.99 | 1.02 | 0 | 0 | 0 |
| terms | 10 | 10 | 1.00 | 0.98 | 1.02 | 1.00 | 1.01 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 1.01 | 1.00 | 1.02 | 1.01 | 1.02 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 1.00 | 0.98 | 1.02 | 1.00 | 1.02 | 0 | 0 | 0 |
| probe | 7 | 7 | 1.08 | 0.99 | 1.20 | 1.08 | 1.02 | 0 | 0 | 0 |
| letrec | 22 | 22 | 0.94 | 0.67 | 1.05 | 0.94 | 1.01 | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.99 | 0.98 | 1.00 | 0.99 | 1.02 | 0 | 0 | 0 |
| ceq | 7 | 7 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| state | 38 | 37 | 0.30 | 0.04 | 1.03 | 0.30 | 1.00 | 1 | 0 | 0 |

### Where verimon is slowest relative to verimon/prev

| name | log | formula | verimon/prev s | verimon s | ratio |
|---|---|---|---|---|---|
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.17 | 0.20 | 1.20 |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | 0.14 | 0.15 | 1.12 |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 0.16 | 0.18 | 1.12 |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | 0.14 | 0.15 | 1.10 |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 0.12 | 0.13 | 1.07 |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | 0.66 | 0.70 | 1.07 |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | 1.00 | 1.07 | 1.06 |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 1.14 | 1.21 | 1.06 |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | 0.02 | 0.02 | 1.05 |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | 1.32 | 1.39 | 1.05 |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.53 | 0.55 | 1.04 |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | 0.82 | 0.85 | 1.03 |
| state-flat-f | fast | `(ONCE[0,4] A(x,y)) AND B(y,z)` | 0.43 | 0.44 | 1.03 |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 1.03 |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | 0.72 | 0.74 | 1.03 |

### Where verimon is fastest relative to verimon/prev

| name | log | formula | verimon/prev s | verimon s | ratio |
|---|---|---|---|---|---|
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 1.71 | 0.08 | 0.04 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.40 | 0.10 | 0.07 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 1.77 | 0.12 | 0.07 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.00 | 0.24 | 0.08 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.01 | 0.25 | 0.08 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 1.98 | 0.17 | 0.09 |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.60 | 0.24 | 0.09 |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 1.82 | 0.18 | 0.10 |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 1.83 | 0.19 | 0.10 |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 1.13 | 0.12 | 0.10 |

### Timeouts, refusals and errors

| name | log | formula | verimon/prev | verimon |
|---|---|---|---|---|
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.18 s |

### All formulas against verimon/prev

The best of the repetitions of the runs that have both; ratio is that of the CPU times.

| name | verimon/prev s | CPU s | MB | verimon s | CPU s | MB | ratio | agree |
|---|---|---|---|---|---|---|---|---|
| join-both | 0.25 | 0.248 | 21 | 0.25 | 0.246 | 22 | 0.99 | yes |
| join-one | 0.31 | 0.307 | 21 | 0.31 | 0.307 | 22 | 1.00 | yes |
| join-swap | 0.29 | 0.288 | 21 | 0.29 | 0.287 | 22 | 1.00 | yes |
| join-first | 0.33 | 0.334 | 21 | 0.33 | 0.331 | 22 | 0.99 | yes |
| join-chain3 | 0.28 | 0.276 | 22 | 0.27 | 0.273 | 22 | 0.99 | yes |
| join-chain4 | 0.34 | 0.340 | 21 | 0.33 | 0.330 | 22 | 0.97 | yes |
| join-ternary | 0.21 | 0.207 | 21 | 0.21 | 0.208 | 21 | 1.01 | yes |
| join-self3 | 0.13 | 0.125 | 20 | 0.13 | 0.125 | 21 | 1.00 | yes |
| join-star | 0.26 | 0.264 | 21 | 0.26 | 0.260 | 22 | 0.99 | yes |
| join-rate10 | 0.08 | 0.081 | 20 | 0.08 | 0.082 | 21 | 1.01 | yes |
| join-rate40 | 0.30 | 0.305 | 21 | 0.30 | 0.304 | 22 | 1.00 | yes |
| join-rate80 | 0.65 | 0.651 | 21 | 0.65 | 0.650 | 22 | 1.00 | yes |
| join-dom50 | 0.34 | 0.335 | 21 | 0.33 | 0.331 | 22 | 0.99 | yes |
| join-dom1000 | 0.29 | 0.287 | 21 | 0.29 | 0.286 | 22 | 1.00 | yes |
| tri-base | 0.42 | 0.421 | 21 | 0.35 | 0.347 | 22 | 0.83 | yes |
| tri-dom50 | 0.45 | 0.445 | 21 | 0.38 | 0.377 | 22 | 0.85 | yes |
| tri-uni | 0.14 | 0.139 | 28 | 0.13 | 0.135 | 27 | 0.97 | yes |
| tri-skew | 0.26 | 0.260 | 30 | 0.26 | 0.260 | 30 | 1.00 | yes |
| cyc4-dom50 | 0.50 | 0.498 | 21 | 0.44 | 0.443 | 22 | 0.89 | yes |
| cyc4-uni | 0.52 | 0.519 | 32 | 0.52 | 0.519 | 32 | 1.00 | yes |
| order-cross | 0.05 | 0.051 | 21 | 0.05 | 0.052 | 21 | 1.01 | yes |
| order-window | 0.09 | 0.093 | 23 | 0.10 | 0.095 | 24 | 1.02 | yes |
| andnot-both | 0.29 | 0.291 | 22 | 0.29 | 0.290 | 22 | 1.00 | yes |
| andnot-one | 0.22 | 0.222 | 21 | 0.22 | 0.220 | 21 | 0.99 | yes |
| andnot-swap | 0.33 | 0.329 | 21 | 0.33 | 0.326 | 22 | 0.99 | yes |
| andnot-exists | 0.35 | 0.350 | 21 | 0.35 | 0.350 | 22 | 1.00 | yes |
| andnot-wide | 0.20 | 0.199 | 21 | 0.20 | 0.200 | 21 | 1.01 | yes |
| andnot-chain | 0.35 | 0.351 | 21 | 0.35 | 0.349 | 22 | 0.99 | yes |
| andnot-dom50 | 0.28 | 0.280 | 22 | 0.28 | 0.280 | 22 | 1.00 | yes |
| andnot-dom1000 | 0.28 | 0.278 | 21 | 0.28 | 0.279 | 22 | 1.00 | yes |
| rel-lt | 0.19 | 0.190 | 21 | 0.19 | 0.191 | 21 | 1.00 | yes |
| rel-eq | 0.17 | 0.167 | 21 | 0.17 | 0.168 | 21 | 1.01 | yes |
| rel-const | 0.17 | 0.169 | 21 | 0.17 | 0.171 | 21 | 1.01 | yes |
| rel-notlt | 0.19 | 0.189 | 21 | 0.19 | 0.189 | 21 | 1.00 | yes |
| rel-assign | 0.24 | 0.236 | 21 | 0.24 | 0.236 | 21 | 1.00 | yes |
| rel-assign2 | 0.32 | 0.317 | 21 | 0.31 | 0.314 | 22 | 0.99 | yes |
| rel-joinlt | 0.30 | 0.304 | 21 | 0.31 | 0.307 | 22 | 1.01 | yes |
| rel-two | 0.19 | 0.186 | 21 | 0.19 | 0.185 | 21 | 1.00 | yes |
| or-plain | 0.31 | 0.314 | 21 | 0.32 | 0.316 | 22 | 1.01 | yes |
| or-filtered | 0.30 | 0.299 | 21 | 0.30 | 0.296 | 22 | 0.99 | yes |
| exists-one | 0.24 | 0.239 | 21 | 0.24 | 0.239 | 21 | 1.00 | yes |
| exists-join | 0.29 | 0.288 | 21 | 0.29 | 0.289 | 22 | 1.00 | yes |
| exists-guard | 0.31 | 0.307 | 21 | 0.30 | 0.303 | 22 | 0.98 | yes |
| exists-wide | 0.21 | 0.214 | 21 | 0.21 | 0.214 | 22 | 1.00 | yes |
| prev-unary | 0.11 | 0.110 | 20 | 0.11 | 0.111 | 20 | 1.01 | yes |
| next-unary | 0.11 | 0.109 | 20 | 0.11 | 0.110 | 20 | 1.01 | yes |
| prev-join | 0.25 | 0.254 | 21 | 0.25 | 0.251 | 22 | 0.99 | yes |
| next-join | 0.26 | 0.257 | 21 | 0.26 | 0.256 | 22 | 1.00 | yes |
| prev-first | 0.23 | 0.227 | 22 | 0.23 | 0.225 | 22 | 0.99 | yes |
| prev-join3 | 0.28 | 0.282 | 22 | 0.28 | 0.283 | 22 | 1.01 | yes |
| prev-burst | 0.26 | 0.257 | 21 | 0.26 | 0.260 | 22 | 1.01 | yes |
| next-burst | 0.26 | 0.255 | 21 | 0.26 | 0.255 | 22 | 1.00 | yes |
| once-raw0 | 0.13 | 0.128 | 20 | 0.13 | 0.129 | 20 | 1.01 | yes |
| once-raw5 | 0.17 | 0.171 | 21 | 0.17 | 0.173 | 21 | 1.01 | yes |
| once-raw20 | 0.21 | 0.212 | 21 | 0.21 | 0.209 | 22 | 0.98 | yes |
| once-g1 | 0.45 | 0.447 | 22 | 0.44 | 0.443 | 22 | 0.99 | yes |
| once-g5 | 0.54 | 0.543 | 22 | 0.53 | 0.534 | 22 | 0.98 | yes |
| once-g50 | 0.85 | 0.851 | 24 | 0.85 | 0.845 | 25 | 0.99 | yes |
| once-g500 | 1.56 | 1.560 | 43 | 1.55 | 1.543 | 44 | 0.99 | yes |
| once-g2000 | 1.29 | 1.292 | 93 | 1.32 | 1.314 | 94 | 1.02 | yes |
| once-first5 | 0.51 | 0.508 | 22 | 0.51 | 0.513 | 22 | 1.01 | yes |
| once-first50 | 0.77 | 0.770 | 25 | 0.77 | 0.769 | 25 | 1.00 | yes |
| once-first500 | 1.32 | 1.324 | 45 | 1.39 | 1.388 | 45 | 1.05 | yes |
| once-lb5 | 0.87 | 0.865 | 23 | 0.87 | 0.870 | 24 | 1.01 | yes |
| once-lb500 | 0.79 | 0.787 | 34 | 0.79 | 0.786 | 34 | 1.00 | yes |
| once-inf | 0.94 | 0.934 | 93 | 0.95 | 0.947 | 93 | 1.01 | yes |
| once-infnot | 0.76 | 0.755 | 93 | 0.75 | 0.751 | 91 | 1.00 | yes |
| once-half | 0.81 | 0.812 | 25 | 0.80 | 0.802 | 25 | 0.99 | yes |
| onceex-5 | 0.40 | 0.403 | 22 | 0.40 | 0.402 | 22 | 1.00 | yes |
| onceex-20 | 0.39 | 0.392 | 22 | 0.39 | 0.392 | 23 | 1.00 | yes |
| onceex-50 | 0.38 | 0.384 | 22 | 0.38 | 0.381 | 23 | 0.99 | yes |
| onceex-not5 | 0.41 | 0.404 | 22 | 0.40 | 0.401 | 22 | 0.99 | yes |
| onceex-not50 | 0.37 | 0.368 | 22 | 0.37 | 0.370 | 23 | 1.00 | yes |
| once-rate10 | 0.15 | 0.146 | 22 | 0.15 | 0.146 | 22 | 1.00 | yes |
| once-rate80 | 1.49 | 1.491 | 25 | 1.48 | 1.483 | 25 | 0.99 | yes |
| once-dom50 | 0.64 | 0.643 | 23 | 0.64 | 0.641 | 23 | 1.00 | yes |
| once-dom1000 | 0.62 | 0.622 | 23 | 0.61 | 0.612 | 24 | 0.98 | yes |
| since-bb5 | 0.38 | 0.376 | 22 | 0.37 | 0.372 | 22 | 0.99 | yes |
| since-bb50 | 0.41 | 0.405 | 23 | 0.40 | 0.398 | 24 | 0.98 | yes |
| since-bb500 | 0.41 | 0.410 | 33 | 0.41 | 0.410 | 34 | 1.00 | yes |
| since-u5 | 0.44 | 0.435 | 22 | 0.43 | 0.431 | 22 | 0.99 | yes |
| since-u50 | 0.45 | 0.451 | 23 | 0.45 | 0.451 | 23 | 1.00 | yes |
| since-u500 | 0.46 | 0.463 | 33 | 0.46 | 0.461 | 34 | 0.99 | yes |
| since-nu5 | 0.74 | 0.735 | 23 | 0.73 | 0.730 | 23 | 0.99 | yes |
| since-nu50 | 0.82 | 0.816 | 24 | 0.82 | 0.814 | 24 | 1.00 | yes |
| since-nu500 | 0.85 | 0.852 | 34 | 0.84 | 0.841 | 34 | 0.99 | yes |
| since-nb5 | 0.66 | 0.661 | 22 | 0.70 | 0.704 | 23 | 1.07 | yes |
| since-nb20 | 1.00 | 1.004 | 23 | 1.07 | 1.067 | 24 | 1.06 | yes |
| since-lb | 0.49 | 0.485 | 36 | 0.48 | 0.475 | 34 | 0.98 | yes |
| since-inf | 0.36 | 0.357 | 54 | 0.35 | 0.355 | 54 | 0.99 | yes |
| ev-g1 | 0.44 | 0.440 | 22 | 0.44 | 0.440 | 22 | 1.00 | yes |
| ev-g20 | 0.71 | 0.714 | 24 | 0.71 | 0.709 | 24 | 0.99 | yes |
| ev-g500 | 1.51 | 1.513 | 55 | 1.51 | 1.509 | 57 | 1.00 | yes |
| ev-n1 | 0.48 | 0.482 | 22 | 0.48 | 0.477 | 22 | 0.99 | yes |
| ev-n20 | 0.76 | 0.756 | 24 | 0.75 | 0.749 | 25 | 0.99 | yes |
| ev-n500 | 1.50 | 1.502 | 55 | 1.51 | 1.509 | 56 | 1.00 | yes |
| ev-raw5 | 0.17 | 0.166 | 21 | 0.17 | 0.166 | 21 | 1.00 | yes |
| ev-exists20 | 0.39 | 0.388 | 22 | 0.39 | 0.388 | 22 | 1.00 | yes |
| until-bb5 | 0.38 | 0.382 | 21 | 0.39 | 0.386 | 23 | 1.01 | yes |
| until-bb50 | 0.42 | 0.416 | 23 | 0.42 | 0.417 | 24 | 1.00 | yes |
| until-bb500 | 0.42 | 0.424 | 38 | 0.43 | 0.426 | 38 | 1.00 | yes |
| until-u5 | 0.39 | 0.394 | 22 | 0.39 | 0.392 | 22 | 0.99 | yes |
| until-u50 | 0.45 | 0.445 | 25 | 0.45 | 0.445 | 25 | 1.00 | yes |
| until-nu20 | 0.82 | 0.821 | 24 | 0.82 | 0.822 | 25 | 1.00 | yes |
| burst-n0 | 0.69 | 0.690 | 25 | 0.69 | 0.686 | 26 | 0.99 | yes |
| burst-n2 | 0.97 | 0.966 | 30 | 0.97 | 0.969 | 32 | 1.00 | yes |
| burst-n10 | 1.42 | 1.422 | 47 | 1.46 | 1.456 | 46 | 1.02 | yes |
| burst-p2 | 0.26 | 0.264 | 25 | 0.26 | 0.263 | 25 | 1.00 | yes |
| burst-u1 | 0.41 | 0.411 | 24 | 0.41 | 0.408 | 25 | 0.99 | yes |
| burst-u5 | 0.41 | 0.411 | 29 | 0.41 | 0.408 | 28 | 0.99 | yes |
| burst-uu5 | 0.44 | 0.438 | 33 | 0.44 | 0.436 | 34 | 0.99 | yes |
| burst-once5 | 1.09 | 1.094 | 32 | 1.09 | 1.088 | 33 | 0.99 | yes |
| burst-p3 | 0.41 | 0.413 | 32 | 0.41 | 0.414 | 32 | 1.00 | yes |
| nest-oo5 | 0.47 | 0.470 | 22 | 0.47 | 0.468 | 22 | 1.00 | yes |
| nest-oo20 | 1.10 | 1.101 | 23 | 1.10 | 1.101 | 24 | 1.00 | yes |
| nest-oo50 | 1.84 | 1.836 | 24 | 1.83 | 1.828 | 24 | 1.00 | yes |
| nest-oo500 | 0.64 | 0.641 | 23 | 0.35 | 0.345 | 24 | 0.54 | yes |
| nest-eo | 1.13 | 1.125 | 24 | 1.12 | 1.117 | 24 | 0.99 | yes |
| nest-oe | 1.14 | 1.141 | 25 | 1.13 | 1.125 | 25 | 0.99 | yes |
| nest-so | 1.00 | 0.999 | 24 | 1.01 | 1.006 | 25 | 1.01 | yes |
| nest-notso | 0.54 | 0.537 | 23 | 0.53 | 0.531 | 23 | 0.99 | yes |
| nest-notsince | 0.51 | 0.505 | 23 | 0.50 | 0.499 | 23 | 0.99 | yes |
| nest-notuntil | 0.50 | 0.502 | 24 | 0.50 | 0.500 | 24 | 0.99 | yes |
| nest-pastfut | 1.20 | 1.203 | 28 | 1.19 | 1.192 | 29 | 0.99 | yes |
| agg-cnt | 0.30 | 0.299 | 22 | 0.30 | 0.298 | 22 | 1.00 | yes |
| agg-sum | 0.30 | 0.298 | 21 | 0.30 | 0.298 | 22 | 1.00 | yes |
| agg-min | 0.28 | 0.280 | 21 | 0.28 | 0.280 | 22 | 1.00 | yes |
| agg-max | 0.28 | 0.282 | 21 | 0.28 | 0.280 | 22 | 0.99 | yes |
| agg-avg | 0.40 | 0.395 | 22 | 0.40 | 0.399 | 22 | 1.01 | yes |
| agg-med | 0.41 | 0.411 | 22 | 0.42 | 0.417 | 22 | 1.02 | yes |
| agg-nogroup | 0.17 | 0.174 | 21 | 0.18 | 0.178 | 21 | 1.02 | yes |
| agg-join | 0.35 | 0.347 | 22 | 0.34 | 0.344 | 22 | 0.99 | yes |
| aggonce-cnt5 | 0.61 | 0.609 | 22 | 0.61 | 0.608 | 23 | 1.00 | yes |
| aggonce-cnt50 | 0.86 | 0.865 | 24 | 0.86 | 0.863 | 24 | 1.00 | yes |
| aggonce-cnt500 | 1.22 | 1.223 | 39 | 1.21 | 1.211 | 39 | 0.99 | yes |
| aggonce-sum5 | 0.60 | 0.602 | 22 | 0.60 | 0.603 | 23 | 1.00 | yes |
| aggonce-sum50 | 0.84 | 0.841 | 24 | 0.84 | 0.843 | 24 | 1.00 | yes |
| aggonce-sum500 | 1.20 | 1.196 | 39 | 1.18 | 1.183 | 40 | 0.99 | yes |
| aggonce-min5 | 0.74 | 0.741 | 23 | 0.75 | 0.746 | 23 | 1.01 | yes |
| aggonce-min50 | 1.03 | 1.030 | 25 | 1.01 | 1.011 | 26 | 0.98 | yes |
| aggonce-max50 | 1.01 | 1.011 | 25 | 1.01 | 1.007 | 26 | 1.00 | yes |
| aggonce-avg5 | 0.98 | 0.980 | 22 | 0.99 | 0.992 | 23 | 1.01 | yes |
| aggonce-avg50 | 1.45 | 1.446 | 25 | 1.46 | 1.461 | 25 | 1.01 | yes |
| aggonce-med5 | 1.22 | 1.221 | 23 | 1.23 | 1.229 | 23 | 1.01 | yes |
| aggonce-med20 | 1.70 | 1.701 | 24 | 1.72 | 1.721 | 24 | 1.01 | yes |
| aggonce-c5 | 0.13 | 0.132 | 21 | 0.13 | 0.133 | 21 | 1.01 | yes |
| aggonce-c50 | 0.15 | 0.145 | 22 | 0.15 | 0.148 | 22 | 1.02 | yes |
| aggonce-c500 | 0.14 | 0.144 | 24 | 0.14 | 0.144 | 24 | 1.00 | yes |
| aggonce-c2000 | 0.14 | 0.138 | 27 | 0.14 | 0.140 | 27 | 1.01 | yes |
| aggonce-wide | 0.26 | 0.264 | 22 | 0.26 | 0.262 | 22 | 0.99 | yes |
| aggonce-rate10 | 0.32 | 0.319 | 22 | 0.32 | 0.321 | 23 | 1.01 | yes |
| aggonce-rate80 | 1.29 | 1.286 | 24 | 1.28 | 1.282 | 25 | 1.00 | yes |
| aggonce-dom50 | 0.48 | 0.479 | 23 | 0.48 | 0.480 | 23 | 1.00 | yes |
| aggonce-dom1000 | 1.57 | 1.571 | 24 | 1.58 | 1.579 | 24 | 1.00 | yes |
| aggev-cnt5 | 0.73 | 0.733 | 22 | 0.73 | 0.730 | 23 | 1.00 | yes |
| aggev-sum20 | 0.91 | 0.909 | 23 | 0.91 | 0.915 | 24 | 1.01 | yes |
| aggguard-cnt | 0.41 | 0.406 | 22 | 0.40 | 0.402 | 22 | 0.99 | yes |
| aggguard-sum | 0.64 | 0.640 | 23 | 0.64 | 0.642 | 24 | 1.00 | yes |
| aggguard-not | 0.90 | 0.901 | 23 | 0.90 | 0.895 | 24 | 0.99 | yes |
| let-once | 0.28 | 0.280 | 22 | 0.28 | 0.278 | 22 | 0.99 | yes |
| let-twice | 0.29 | 0.293 | 22 | 0.29 | 0.292 | 22 | 0.99 | yes |
| let-neg | 0.34 | 0.336 | 21 | 0.33 | 0.332 | 22 | 0.99 | yes |
| let-nested | 0.36 | 0.356 | 22 | 0.35 | 0.350 | 22 | 0.98 | yes |
| wide-once5 | 0.18 | 0.184 | 22 | 0.18 | 0.183 | 21 | 0.99 | yes |
| wide-once50 | 0.23 | 0.232 | 23 | 0.23 | 0.229 | 23 | 0.99 | yes |
| wide-once500 | 0.34 | 0.343 | 28 | 0.34 | 0.343 | 29 | 1.00 | yes |
| wide-first | 0.23 | 0.232 | 23 | 0.23 | 0.233 | 23 | 1.00 | yes |
| wide-ev | 0.21 | 0.208 | 22 | 0.21 | 0.207 | 22 | 1.00 | yes |
| wide-since | 0.16 | 0.156 | 22 | 0.16 | 0.156 | 22 | 1.00 | yes |
| wide-until | 0.16 | 0.163 | 21 | 0.16 | 0.163 | 22 | 1.00 | yes |
| wide-oncejoin | 0.42 | 0.419 | 23 | 0.41 | 0.414 | 22 | 0.99 | yes |
| long-g10 | 0.51 | 0.514 | 22 | 0.52 | 0.518 | 22 | 1.01 | yes |
| long-g100 | 0.75 | 0.746 | 23 | 0.75 | 0.748 | 23 | 1.00 | yes |
| long-g1000 | 1.31 | 1.309 | 31 | 1.28 | 1.283 | 32 | 0.98 | yes |
| long-g10000 | 1.29 | 1.286 | 96 | 1.29 | 1.286 | 97 | 1.00 | yes |
| long-first100 | 0.72 | 0.716 | 23 | 0.71 | 0.714 | 23 | 1.00 | yes |
| long-first10000 | 1.09 | 1.092 | 95 | 1.10 | 1.104 | 96 | 1.01 | yes |
| long-ev100 | 0.86 | 0.860 | 24 | 0.86 | 0.864 | 24 | 1.00 | yes |
| long-ev1000 | 1.50 | 1.496 | 37 | 1.46 | 1.464 | 38 | 0.98 | yes |
| long-since100 | 0.39 | 0.388 | 22 | 0.39 | 0.390 | 22 | 1.00 | yes |
| long-cnt100 | 0.25 | 0.251 | 22 | 0.26 | 0.255 | 22 | 1.01 | yes |
| long-cnt10000 | 0.24 | 0.239 | 34 | 0.24 | 0.241 | 35 | 1.01 | yes |
| long-sum100 | 2.16 | 2.159 | 23 | 2.16 | 2.161 | 24 | 1.00 | yes |
| pol-p2 | 0.26 | 0.259 | 22 | 0.26 | 0.259 | 22 | 1.00 | yes |
| pol-p3 | 0.42 | 0.417 | 23 | 0.42 | 0.418 | 23 | 1.00 | yes |
| pol-unmatched | 1.00 | 0.996 | 24 | 0.99 | 0.987 | 25 | 0.99 | yes |
| pol-chain | 0.56 | 0.561 | 22 | 0.56 | 0.562 | 22 | 1.00 | yes |
| pol-threshold | 0.50 | 0.502 | 24 | 0.50 | 0.501 | 25 | 1.00 | yes |
| pol-sumfilter | 0.53 | 0.531 | 25 | 0.55 | 0.555 | 25 | 1.04 | yes |
| pol-repeat | 0.48 | 0.476 | 22 | 0.47 | 0.469 | 23 | 0.99 | yes |
| pol-sincefut | 0.98 | 0.985 | 28 | 1.00 | 1.004 | 28 | 1.02 | yes |
| pol-sincefutb | 1.14 | 1.142 | 45 | 1.21 | 1.211 | 42 | 1.06 | yes |
| pol-let | 0.29 | 0.294 | 22 | 0.29 | 0.292 | 22 | 0.99 | yes |
| match-p1 | 0.26 | 0.258 | 21 | 0.26 | 0.257 | 22 | 1.00 | yes |
| match-p50 | 0.29 | 0.286 | 21 | 0.28 | 0.284 | 22 | 0.99 | yes |
| match-palt | 0.34 | 0.336 | 22 | 0.34 | 0.335 | 22 | 1.00 | yes |
| match-pseq | 0.29 | 0.294 | 22 | 0.29 | 0.293 | 22 | 1.00 | yes |
| match-pstar | 0.37 | 0.372 | 21 | 0.37 | 0.369 | 22 | 0.99 | yes |
| match-f1 | 0.28 | 0.279 | 22 | 0.28 | 0.278 | 22 | 1.00 | yes |
| match-falt | 0.39 | 0.389 | 22 | 0.39 | 0.391 | 23 | 1.01 | yes |
| match-fseq | 0.29 | 0.293 | 22 | 0.29 | 0.294 | 23 | 1.00 | yes |
| match-fburst | 0.49 | 0.494 | 27 | 0.50 | 0.497 | 28 | 1.01 | yes |
| match-pnarrow | 0.26 | 0.264 | 21 | 0.26 | 0.263 | 22 | 1.00 | yes |
| match-pcnt | 0.12 | 0.122 | 20 | 0.12 | 0.124 | 21 | 1.02 | yes |
| atrig-5 | 0.35 | 0.348 | 21 | 0.35 | 0.349 | 22 | 1.00 | yes |
| atrig-50 | 0.36 | 0.364 | 23 | 0.37 | 0.369 | 24 | 1.01 | yes |
| atrig-lb | 0.55 | 0.550 | 22 | 0.55 | 0.549 | 23 | 1.00 | yes |
| atrig-inf | 0.36 | 0.363 | 55 | 0.36 | 0.362 | 55 | 1.00 | yes |
| atrig-narrow | 0.38 | 0.380 | 21 | 0.38 | 0.380 | 22 | 1.00 | yes |
| atrig-hist | 0.25 | 0.249 | 22 | 0.25 | 0.246 | 22 | 0.99 | yes |
| arel-5 | 0.36 | 0.360 | 22 | 0.36 | 0.359 | 22 | 1.00 | yes |
| arel-20 | 0.39 | 0.394 | 23 | 0.39 | 0.393 | 23 | 1.00 | yes |
| arel-lb | 0.57 | 0.572 | 23 | 0.57 | 0.570 | 23 | 1.00 | yes |
| arel-narrow | 0.41 | 0.405 | 22 | 0.40 | 0.404 | 23 | 1.00 | yes |
| arel-b5 | 0.33 | 0.331 | 22 | 0.33 | 0.330 | 22 | 1.00 | yes |
| arel-neg | 0.82 | 0.820 | 99 | 0.82 | 0.819 | 99 | 1.00 | yes |
| arel-alpha | 0.86 | 0.856 | 24 | 0.86 | 0.864 | 25 | 1.01 | yes |
| arel-always | 0.26 | 0.259 | 22 | 0.26 | 0.258 | 23 | 1.00 | yes |
| frz-now | 0.02 | 0.022 | 20 | 0.02 | 0.023 | 20 | 1.01 | yes |
| frz-once5 | 0.05 | 0.048 | 21 | 0.05 | 0.049 | 22 | 1.01 | yes |
| frz-once20 | 0.07 | 0.074 | 23 | 0.08 | 0.075 | 23 | 1.02 | yes |
| frz-once100 | 0.16 | 0.165 | 27 | 0.13 | 0.130 | 27 | 0.79 | yes |
| frz-onceinf | 0.12 | 0.122 | 32 | 0.13 | 0.130 | 33 | 1.07 | yes |
| frz-oncelb | 0.06 | 0.055 | 22 | 0.06 | 0.055 | 22 | 1.00 | yes |
| frz-prev | 0.02 | 0.023 | 20 | 0.02 | 0.023 | 21 | 1.00 | yes |
| frz-sincelb | 0.04 | 0.042 | 22 | 0.04 | 0.041 | 22 | 0.99 | yes |
| frz-evlb | 0.05 | 0.050 | 22 | 0.05 | 0.052 | 22 | 1.03 | yes |
| frz-untillb | 0.03 | 0.032 | 21 | 0.03 | 0.032 | 21 | 0.99 | yes |
| frz-lagphi | 0.07 | 0.074 | 24 | 0.07 | 0.075 | 25 | 1.01 | yes |
| frz-neglag | 0.16 | 0.165 | 27 | 0.16 | 0.165 | 28 | 1.00 | yes |
| frz-sincelag | 0.14 | 0.136 | 26 | 0.13 | 0.134 | 26 | 0.99 | yes |
| frz-neglag30 | 0.08 | 0.076 | 25 | 0.08 | 0.077 | 26 | 1.00 | yes |
| frz-sincelag30 | 0.16 | 0.165 | 27 | 0.17 | 0.166 | 27 | 1.01 | yes |
| frz-next | 0.02 | 0.024 | 20 | 0.02 | 0.023 | 20 | 0.99 | yes |
| frz-ev5 | 0.05 | 0.050 | 21 | 0.05 | 0.049 | 22 | 0.98 | yes |
| frz-since | 0.04 | 0.041 | 22 | 0.04 | 0.041 | 22 | 1.01 | yes |
| frz-until | 0.02 | 0.024 | 21 | 0.02 | 0.024 | 21 | 1.00 | yes |
| frz-tbody | 0.04 | 0.044 | 22 | 0.04 | 0.044 | 22 | 1.00 | yes |
| frz-nested | 0.03 | 0.032 | 21 | 0.03 | 0.032 | 21 | 1.01 | yes |
| frz-binary | 0.05 | 0.055 | 22 | 0.05 | 0.054 | 22 | 0.99 | yes |
| frz-agg | 0.07 | 0.067 | 22 | 0.07 | 0.067 | 22 | 1.00 | yes |
| frz-exists | 0.04 | 0.040 | 21 | 0.04 | 0.040 | 21 | 0.99 | yes |
| frz-outer | 0.04 | 0.041 | 21 | 0.04 | 0.041 | 21 | 0.99 | yes |
| frz-len250 | 0.04 | 0.040 | 22 | 0.04 | 0.040 | 22 | 1.00 | yes |
| frz-len1000 | 0.14 | 0.136 | 23 | 0.14 | 0.139 | 23 | 1.02 | yes |
| frz-now250 | 0.01 | 0.014 | 20 | 0.01 | 0.014 | 20 | 0.99 | yes |
| frz-now1000 | 0.04 | 0.037 | 20 | 0.04 | 0.037 | 21 | 1.00 | yes |
| frz-relnest | 0.58 | 0.577 | 33 | 0.57 | 0.568 | 33 | 0.99 | yes |
| frzrw-once | 0.19 | 0.186 | 21 | 0.19 | 0.187 | 22 | 1.00 | yes |
| frzrw-once20 | 0.19 | 0.187 | 21 | 0.19 | 0.188 | 21 | 1.01 | yes |
| frzrw-oncelb | 0.38 | 0.379 | 24 | 0.38 | 0.380 | 24 | 1.00 | yes |
| frzrw-once2 | 0.28 | 0.276 | 22 | 0.27 | 0.274 | 22 | 0.99 | yes |
| frzrw-sincer | 0.19 | 0.187 | 21 | 0.19 | 0.188 | 22 | 1.00 | yes |
| frzrw-sincelb | 0.71 | 0.709 | 22 | 0.71 | 0.711 | 23 | 1.00 | yes |
| frzrw-ev | 0.20 | 0.195 | 21 | 0.19 | 0.194 | 22 | 0.99 | yes |
| frzrw-untilr | 0.20 | 0.195 | 22 | 0.20 | 0.196 | 22 | 1.00 | yes |
| frzrw-negs | 0.44 | 0.438 | 22 | 0.43 | 0.434 | 22 | 0.99 | yes |
| frzrw-ors | 0.38 | 0.379 | 22 | 0.38 | 0.376 | 22 | 0.99 | yes |
| frzrw-large | 0.50 | 0.495 | 51 | 0.50 | 0.497 | 52 | 1.00 | yes |
| rst-since1 | 0.41 | 0.411 | 22 | 0.41 | 0.406 | 22 | 0.99 | yes |
| rst-until1 | 0.38 | 0.378 | 22 | 0.38 | 0.376 | 22 | 0.99 | yes |
| rst-since1-o | 0.21 | 0.205 | 22 | 0.20 | 0.201 | 22 | 0.98 | yes |
| rst-since1-r | 0.47 | 0.468 | 22 | 0.46 | 0.462 | 22 | 0.99 | yes |
| rst-since0-o | 0.21 | 0.209 | 22 | 0.21 | 0.206 | 22 | 0.99 | yes |
| rst-since0-r | 0.40 | 0.401 | 22 | 0.40 | 0.398 | 22 | 0.99 | yes |
| rst-since0-c | 0.29 | 0.287 | 24 | 0.28 | 0.284 | 25 | 0.99 | yes |
| rst-since0-d | 0.42 | 0.416 | 22 | 0.41 | 0.407 | 22 | 0.98 | yes |
| rst-until0-o | 0.22 | 0.223 | 22 | 0.22 | 0.219 | 22 | 0.99 | yes |
| inf-since | 0.38 | 0.376 | 55 | 0.37 | 0.372 | 55 | 0.99 | yes |
| inf-sincelb | 0.35 | 0.350 | 54 | 0.35 | 0.348 | 55 | 1.00 | yes |
| inf-negsince | 1.20 | 1.198 | 82 | 1.20 | 1.201 | 81 | 1.00 | yes |
| inf-prev | 0.25 | 0.252 | 21 | 0.25 | 0.248 | 22 | 0.99 | yes |
| inf-agg | 0.93 | 0.934 | 88 | 0.92 | 0.920 | 97 | 0.98 | yes |
| der-implies | 0.31 | 0.315 | 22 | 0.31 | 0.314 | 22 | 1.00 | yes |
| der-forall | 0.23 | 0.234 | 21 | 0.23 | 0.233 | 22 | 1.00 | yes |
| der-true | 0.19 | 0.190 | 21 | 0.19 | 0.190 | 21 | 1.00 | yes |
| der-false | 0.26 | 0.257 | 21 | 0.26 | 0.259 | 22 | 1.01 | yes |
| der-guardhist | 0.48 | 0.477 | 22 | 0.47 | 0.467 | 22 | 0.98 | yes |
| der-guardalw | 0.48 | 0.480 | 22 | 0.48 | 0.476 | 22 | 0.99 | yes |
| term-mul | 0.24 | 0.237 | 21 | 0.24 | 0.237 | 21 | 1.00 | yes |
| term-mod | 0.23 | 0.234 | 21 | 0.23 | 0.233 | 21 | 1.00 | yes |
| term-div | 0.23 | 0.234 | 21 | 0.24 | 0.235 | 21 | 1.00 | yes |
| term-neg | 0.23 | 0.229 | 21 | 0.23 | 0.229 | 21 | 1.00 | yes |
| term-i2f | 0.31 | 0.306 | 21 | 0.31 | 0.307 | 21 | 1.00 | yes |
| term-f2i | 0.23 | 0.233 | 21 | 0.23 | 0.232 | 21 | 1.00 | yes |
| term-modfilt | 0.17 | 0.172 | 21 | 0.18 | 0.176 | 21 | 1.02 | yes |
| term-chain | 0.28 | 0.276 | 21 | 0.27 | 0.272 | 22 | 0.99 | yes |
| term-tp | 0.23 | 0.226 | 21 | 0.23 | 0.227 | 21 | 1.01 | yes |
| term-ts | 0.21 | 0.207 | 21 | 0.21 | 0.208 | 21 | 1.01 | yes |
| agg-avgonce | 1.35 | 1.349 | 23 | 1.36 | 1.359 | 24 | 1.01 | yes |
| agg-medonce | 1.93 | 1.931 | 26 | 1.98 | 1.976 | 26 | 1.02 | yes |
| agg-since | 0.57 | 0.569 | 22 | 0.57 | 0.569 | 22 | 1.00 | yes |
| agg-until | 0.56 | 0.556 | 22 | 0.56 | 0.558 | 23 | 1.00 | yes |
| agg-avgev | 1.50 | 1.501 | 23 | 1.51 | 1.509 | 24 | 1.01 | yes |
| agg-minev | 1.06 | 1.063 | 24 | 1.07 | 1.066 | 24 | 1.00 | yes |
| agg-nested | 0.68 | 0.684 | 23 | 0.68 | 0.683 | 23 | 1.00 | yes |
| agg-exists | 0.36 | 0.362 | 22 | 0.36 | 0.364 | 22 | 1.00 | yes |
| agg-empty | 0.17 | 0.169 | 21 | 0.17 | 0.171 | 21 | 1.01 | yes |
| agg-float | 0.51 | 0.506 | 22 | 0.51 | 0.509 | 22 | 1.01 | yes |
| trig-plain | 0.29 | 0.292 | 21 | 0.29 | 0.292 | 22 | 1.00 | yes |
| trig-neg | 0.31 | 0.313 | 21 | 0.31 | 0.312 | 22 | 1.00 | yes |
| trig-inf | 0.30 | 0.296 | 41 | 0.30 | 0.296 | 41 | 1.00 | yes |
| rel-plain | 0.27 | 0.267 | 21 | 0.27 | 0.265 | 22 | 0.99 | yes |
| rel-neg | 0.35 | 0.348 | 22 | 0.35 | 0.347 | 22 | 1.00 | yes |
| lp-reach | 0.20 | 0.200 | 21 | 0.20 | 0.204 | 22 | 1.02 | yes |
| lp-reach5 | 0.20 | 0.201 | 21 | 0.20 | 0.204 | 22 | 1.02 | yes |
| lp-once | 0.34 | 0.343 | 22 | 0.35 | 0.345 | 22 | 1.01 | yes |
| lp-count | 0.31 | 0.307 | 22 | 0.31 | 0.307 | 22 | 1.00 | yes |
| lp-chain | 1.74 | 1.735 | 36 | 1.72 | 1.716 | 34 | 0.99 | yes |
| der-hist5 | 0.24 | 0.243 | 21 | 0.24 | 0.243 | 22 | 1.00 | yes |
| der-hist20 | 0.10 | 0.096 | 21 | 0.10 | 0.098 | 21 | 1.02 | yes |
| der-always5 | 0.25 | 0.246 | 21 | 0.25 | 0.246 | 22 | 1.00 | yes |
| der-equiv | 0.29 | 0.287 | 22 | 0.28 | 0.282 | 22 | 0.98 | yes |
| vm-frztrig | 0.20 | 0.195 | 21 | 0.20 | 0.196 | 22 | 1.01 | yes |
| vm-frzrel | 0.21 | 0.205 | 22 | 0.21 | 0.206 | 22 | 1.00 | yes |
| probe-once50-c | 0.21 | 0.210 | 25 | 0.21 | 0.213 | 25 | 1.01 | yes |
| probe-once-c | 0.14 | 0.136 | 40 | 0.15 | 0.150 | 38 | 1.10 | yes |
| probe-once-b | 0.16 | 0.161 | 40 | 0.18 | 0.180 | 42 | 1.12 | yes |
| probe-once-eq | 0.13 | 0.126 | 35 | 0.12 | 0.125 | 35 | 0.99 | yes |
| probe-since-c | 0.17 | 0.168 | 44 | 0.20 | 0.200 | 44 | 1.20 | yes |
| probe-ev50-c | 0.21 | 0.212 | 24 | 0.22 | 0.215 | 26 | 1.02 | yes |
| probe-let-c | 0.14 | 0.136 | 37 | 0.15 | 0.153 | 39 | 1.12 | yes |
| lr-tc-c100 | 0.02 | 0.020 | 22 | 0.02 | 0.020 | 22 | 1.00 | yes |
| lr-tc-c200 | 0.07 | 0.067 | 28 | 0.07 | 0.065 | 29 | 0.98 | yes |
| lr-tc-c400 | 0.29 | 0.293 | 59 | 0.29 | 0.289 | 59 | 0.98 | yes |
| lr-tc-rand | 0.04 | 0.037 | 24 | 0.04 | 0.037 | 24 | 1.00 | yes |
| lr-tcl-c400 | 0.23 | 0.231 | 46 | 0.23 | 0.230 | 47 | 0.99 | yes |
| lr-tcl-rand | 0.03 | 0.032 | 23 | 0.03 | 0.032 | 24 | 1.01 | yes |
| lr-tc2-c100 | 0.02 | 0.021 | 22 | 0.02 | 0.021 | 22 | 0.97 | yes |
| lr-tc2-rand | 0.04 | 0.038 | 24 | 0.04 | 0.037 | 24 | 0.99 | yes |
| lr-tc2-c400 | 0.30 | 0.300 | 59 | 0.30 | 0.296 | 60 | 0.99 | yes |
| lr-tc2r-c100 | 0.02 | 0.019 | 22 | 0.02 | 0.020 | 22 | 1.05 | yes |
| lr-tc2-iso | 0.85 | 0.850 | 113 | 0.82 | 0.822 | 113 | 0.97 | yes |
| lr-cosucc-c100 | 2.13 | 2.126 | 299 | 2.13 | 2.131 | 300 | 1.00 | yes |
| lr-tc3-c100 | 1.46 | 1.464 | 231 | 1.44 | 1.441 | 231 | 0.98 | yes |
| lr-const-c400 | 0.28 | 0.281 | 55 | 0.28 | 0.276 | 55 | 0.98 | yes |
| lr-const-rand | 0.04 | 0.035 | 23 | 0.04 | 0.036 | 24 | 1.02 | yes |
| lr-tc-grow | 0.01 | 0.008 | 20 | 0.01 | 0.008 | 21 | 1.02 | yes |
| lr-reach-grow | 0.58 | 0.576 | 39 | 0.59 | 0.593 | 38 | 1.03 | yes |
| lr-reach2-grow | 0.58 | 0.578 | 39 | 0.59 | 0.593 | 39 | 1.03 | yes |
| lr-reach1-c4000 | 0.03 | 0.031 | 23 | 0.02 | 0.023 | 23 | 0.74 | yes |
| lr-reach1l-c4000 | 0.03 | 0.032 | 23 | 0.02 | 0.025 | 23 | 0.77 | yes |
| lr-reach1-gchain | 0.28 | 0.285 | 23 | 0.19 | 0.190 | 24 | 0.67 | yes |
| lr-reach1-let | 0.27 | 0.275 | 23 | 0.18 | 0.183 | 24 | 0.67 | yes |
| cstr-once50 | 1.10 | 1.101 | 22 | 1.08 | 1.084 | 23 | 0.98 | yes |
| cstr-once50-in | 1.10 | 1.104 | 22 | 1.09 | 1.088 | 23 | 0.99 | yes |
| cstr-gonce50 | 0.53 | 0.531 | 23 | 0.53 | 0.528 | 24 | 0.99 | yes |
| cstr-since20 | 0.28 | 0.281 | 22 | 0.28 | 0.281 | 22 | 1.00 | yes |
| cstr-until20 | 0.28 | 0.276 | 22 | 0.27 | 0.274 | 22 | 0.99 | yes |
| cstr-burst-u5 | 0.35 | 0.351 | 25 | 0.35 | 0.349 | 25 | 1.00 | yes |
| ceq-once50 | 0.18 | 0.184 | 22 | 0.18 | 0.184 | 22 | 1.00 | yes |
| ceq-once50-in | 0.18 | 0.177 | 21 | 0.18 | 0.177 | 22 | 1.00 | yes |
| ceq-twice50 | 0.11 | 0.114 | 20 | 0.12 | 0.116 | 21 | 1.01 | yes |
| ceq-since20 | 0.18 | 0.179 | 21 | 0.18 | 0.179 | 22 | 1.00 | yes |
| ceq-ev5 | 0.17 | 0.170 | 21 | 0.17 | 0.170 | 21 | 1.00 | yes |
| ceq-join | 0.23 | 0.234 | 21 | 0.23 | 0.234 | 22 | 1.00 | yes |
| ceq-varvar50 | 0.18 | 0.182 | 21 | 0.18 | 0.181 | 22 | 1.00 | yes |
| state-flat | 0.68 | 0.675 | 33 | 0.08 | 0.080 | 32 | 0.12 | yes |
| state-flat-f | 0.43 | 0.429 | 25 | 0.44 | 0.442 | 27 | 1.03 | yes |
| state-flat-m | 0.34 | 0.340 | 28 | 0.33 | 0.331 | 29 | 0.97 | yes |
| state-fraud | 1.13 | 1.131 | 33 | 0.12 | 0.117 | 37 | 0.10 | yes |
| state-fraud-f | 0.53 | 0.532 | 26 | 0.53 | 0.528 | 27 | 0.99 | yes |
| state-fraud-m | 0.47 | 0.470 | 26 | 0.45 | 0.453 | 29 | 0.96 | yes |
| state-ev | 0.65 | 0.646 | 41 | 0.14 | 0.135 | 41 | 0.21 | yes |
| state-since | 0.70 | 0.697 | 37 | 0.11 | 0.114 | 36 | 0.16 | yes |
| state-or | 0.68 | 0.675 | 33 | 0.10 | 0.104 | 33 | 0.15 | yes |
| state-or-f | 0.53 | 0.526 | 25 | 0.52 | 0.522 | 25 | 0.99 | yes |
| state-prev | 0.66 | 0.657 | 33 | 0.08 | 0.082 | 30 | 0.12 | yes |
| state-sel | 1.40 | 1.402 | 37 | 0.10 | 0.096 | 34 | 0.07 | yes |
| state-swap | 0.55 | 0.554 | 33 | 0.08 | 0.082 | 31 | 0.15 | yes |
| state-perm | 1.82 | 1.824 | 32 | 0.18 | 0.182 | 32 | 0.10 | yes |
| state-perm-f | 0.60 | 0.597 | 26 | 0.60 | 0.595 | 27 | 1.00 | yes |
| state-both | 1.24 | 1.244 | 29 | 0.21 | 0.215 | 30 | 0.17 | yes |
| state-neg | 1.77 | 1.771 | 44 | 0.12 | 0.124 | 36 | 0.07 | yes |
| state-neg-f | 0.50 | 0.505 | 26 | 0.50 | 0.504 | 27 | 1.00 | yes |
| state-negwin | 1.98 | 1.975 | 46 | 0.17 | 0.174 | 39 | 0.09 | yes |
| state-negflat | 0.66 | 0.656 | 33 | 0.08 | 0.084 | 31 | 0.13 | yes |
| state-semi | 1.04 | 1.035 | 35 | 0.58 | 0.576 | 39 | 0.56 | yes |
| state-two | 1.31 | 1.307 | 26 | 0.93 | 0.934 | 28 | 0.71 | yes |
| state-two-f | 0.79 | 0.795 | 27 | 0.78 | 0.782 | 28 | 0.98 | yes |
| state-three | 0.36 | 0.360 | 27 | 0.19 | 0.188 | 35 | 0.52 | yes |
| state-tri | 1.13 | 1.126 | 26 | 0.57 | 0.570 | 32 | 0.51 | yes |
| state-letpast | 1.71 | 1.713 | 46 | 0.08 | 0.076 | 30 | 0.04 | yes |
| state-letpast-m | 1.56 | 1.558 | 64 | 0.32 | 0.319 | 58 | 0.20 | yes |
| state-alt | 0.83 | 0.830 | 38 | 0.81 | 0.805 | 37 | 0.97 | yes |
| state-alt-idle | 0.44 | 0.442 | 37 | 0.45 | 0.447 | 37 | 1.01 | yes |
| state-jitter | 0.44 | 0.438 | 24 | 0.44 | 0.444 | 24 | 1.01 | yes |
| state-sat | 0.82 | 0.820 | 115 | 0.85 | 0.848 | 124 | 1.03 | yes |
| state-sat-semi | 0.72 | 0.717 | 117 | 0.74 | 0.739 | 116 | 1.03 | yes |
| state-ex | 3.01 | 3.008 | 32 | 0.25 | 0.248 | 33 | 0.08 | yes |
| state-notex | 3.00 | 3.003 | 32 | 0.24 | 0.241 | 33 | 0.08 | yes |
| state-notex-f | 0.70 | 0.701 | 27 | 0.71 | 0.707 | 27 | 1.01 | yes |
| state-ex-sel | 2.60 | 2.603 | 32 | 0.24 | 0.235 | 33 | 0.09 | yes |
| state-assign | 1.83 | 1.831 | 33 | 0.19 | 0.185 | 33 | 0.10 | yes |
| state-idle-key | timeout | - | - | 0.18 | 0.184 | 41 | - | yes |
