# Performance suite: verimon/old vs verimon

415 formulas, 39 families; 3 repetitions (best of), timeout 5 s per run, one worker.

## Floors and net times

A formula's floor is the CPU time of a formula that reads the same log and the events of the same predicates and outputs nothing; net = CPU time - floor is what its operators cost (net times below 0.05 s are mostly noise).

| floor | formula | verimon/old CPU s | verimon CPU s | formulas |
|---|---|---|---|---|
| floor~altidle~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.089 | 0.075 | 1 |
| floor~altidle~none | `FALSE` | 0.035 | 0.025 | 0 |
| floor~alt~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.090 | 0.073 | 1 |
| floor~alt~none | `FALSE` | 0.034 | 0.024 | 0 |
| floor~base~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.236 | 0.159 | 60 |
| floor~base~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.322 | 0.228 | 79 |
| floor~base~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.338 | 0.242 | 35 |
| floor~base~A+B+C+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.364 | 0.267 | 1 |
| floor~base~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.347 | 0.248 | 6 |
| floor~base~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.254 | 0.171 | 26 |
| floor~base~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.258 | 0.175 | 3 |
| floor~base~B | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.235 | 0.159 | 1 |
| floor~base~B+C | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.253 | 0.170 | 10 |
| floor~base~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.167 | 0.100 | 12 |
| floor~base~D | `(EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.173 | 0.106 | 10 |
| floor~base~none | `FALSE` | 0.147 | 0.081 | 0 |
| floor~burst~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.329 | 0.234 | 11 |
| floor~burst~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.346 | 0.245 | 2 |
| floor~burst~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.264 | 0.181 | 1 |
| floor~burst~none | `FALSE` | 0.152 | 0.088 | 0 |
| floor~chain100~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 5 |
| floor~chain100~none | `FALSE` | 0.004 | 0.006 | 0 |
| floor~chain200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 1 |
| floor~chain200~none | `FALSE` | 0.003 | 0.005 | 0 |
| floor~chain4000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.008 | 0.008 | 2 |
| floor~chain4000~none | `FALSE` | 0.005 | 0.006 | 0 |
| floor~chain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 4 |
| floor~chain400~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~dom1000~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.233 | 0.150 | 1 |
| floor~dom1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.317 | 0.218 | 3 |
| floor~dom1000~none | `FALSE` | 0.142 | 0.079 | 0 |
| floor~dom50~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.224 | 0.148 | 3 |
| floor~dom50~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.313 | 0.218 | 5 |
| floor~dom50~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.157 | 0.093 | 1 |
| floor~dom50~none | `FALSE` | 0.136 | 0.074 | 0 |
| floor~fast~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.118 | 0.084 | 2 |
| floor~fast~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.176 | 0.133 | 6 |
| floor~fast~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.178 | 0.130 | 1 |
| floor~fast~none | `FALSE` | 0.064 | 0.040 | 0 |
| floor~fewb~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.019 | 0.022 | 3 |
| floor~fewb~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.020 | 0.023 | 1 |
| floor~fewb~none | `FALSE` | 0.011 | 0.010 | 0 |
| floor~gchain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.007 | 2 |
| floor~gchain400~none | `FALSE` | 0.004 | 0.006 | 0 |
| floor~grow~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.007 | 3 |
| floor~grow~none | `FALSE` | 0.004 | 0.006 | 0 |
| floor~iso100k~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.125 | 0.089 | 1 |
| floor~iso100k~none | `FALSE` | 0.028 | 0.020 | 0 |
| floor~jitter~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.070 | 0.058 | 1 |
| floor~jitter~none | `FALSE` | 0.032 | 0.024 | 0 |
| floor~long~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.285 | 0.202 | 3 |
| floor~long~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.372 | 0.272 | 6 |
| floor~long~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.327 | 0.237 | 1 |
| floor~long~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.237 | 0.162 | 2 |
| floor~long~none | `FALSE` | 0.194 | 0.120 | 0 |
| floor~mid~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.047 | 0.039 | 2 |
| floor~mid~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.047 | 0.042 | 1 |
| floor~mid~none | `FALSE` | 0.022 | 0.017 | 0 |
| floor~miss~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.044 | 0.036 | 1 |
| floor~miss~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.058 | 0.047 | 1 |
| floor~miss~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.062 | 0.051 | 1 |
| floor~miss~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.047 | 0.039 | 4 |
| floor~miss~none | `FALSE` | 0.029 | 0.020 | 0 |
| floor~rand200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 4 |
| floor~rand200~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~rate10~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.069 | 0.056 | 1 |
| floor~rate10~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.090 | 0.075 | 2 |
| floor~rate10~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.097 | 0.080 | 1 |
| floor~rate10~none | `FALSE` | 0.046 | 0.033 | 0 |
| floor~rate20~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.167 | 0.121 | 4 |
| floor~rate20~none | `FALSE` | 0.080 | 0.051 | 0 |
| floor~rate80~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.458 | 0.301 | 1 |
| floor~rate80~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.652 | 0.448 | 2 |
| floor~rate80~none | `FALSE` | 0.276 | 0.150 | 0 |
| floor~satur~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.296 | 0.223 | 1 |
| floor~satur~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.293 | 0.216 | 1 |
| floor~satur~none | `FALSE` | 0.102 | 0.057 | 0 |
| floor~skew2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.029 | 0.024 | 1 |
| floor~skew2000~none | `FALSE` | 0.013 | 0.011 | 0 |
| floor~slow~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.018 | 0.020 | 1 |
| floor~slow~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.019 | 0.022 | 28 |
| floor~slow~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.021 | 0.023 | 7 |
| floor~slow~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.018 | 0.021 | 1 |
| floor~slow~none | `FALSE` | 0.011 | 0.011 | 0 |
| floor~tp1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.060 | 0.050 | 1 |
| floor~tp1000~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.065 | 0.053 | 1 |
| floor~tp1000~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.048 | 0.040 | 2 |
| floor~tp1000~none | `FALSE` | 0.029 | 0.021 | 0 |
| floor~tp250~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.020 | 0.022 | 2 |
| floor~tp250~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.017 | 0.017 | 4 |
| floor~tp250~none | `FALSE` | 0.011 | 0.010 | 0 |
| floor~tp500~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.033 | 0.030 | 1 |
| floor~tp500~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.034 | 0.033 | 3 |
| floor~tp500~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.027 | 0.025 | 18 |
| floor~tp500~none | `FALSE` | 0.018 | 0.014 | 0 |
| floor~uni2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.029 | 0.025 | 2 |
| floor~uni2000~none | `FALSE` | 0.014 | 0.010 | 0 |

verimon/old: the floor is a median 50% of a formula's CPU time; more than half on 190 of 379 formulas, more than 80% on 70; the net time is at least 0.05 s on 315.

verimon: the floor is a median 47% of a formula's CPU time; more than half on 193 of 415 formulas, more than 80% on 66; the net time is at least 0.05 s on 323.

verimon/verimon/old: geometric mean of the net CPU times 0.58 over the 298 formulas with a net time of at least 0.05 s for both (median 0.82); of the floors, 0.84.

## verimon against verimon/old

| | verimon/old | verimon |
|---|---|---|
| ok | 379 | 415 |
| timeout | 12 | 0 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 379 formulas both finish: geometric mean of verimon/verimon/old = **0.58**, median 0.74, 374 where verimon is faster, 27 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/old = **0.58**, median 0.74.
Peak RSS: geometric mean of verimon/verimon/old = **1.99**, median 2.28, 279 formulas where verimon needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.72 | 0.65 | 0.76 | 0.72 | 2.39 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.77 | 0.74 | 0.86 | 0.77 | 2.37 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.40 | 0.09 | 0.82 | 0.40 | 1.67 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.74 | 0.69 | 0.78 | 0.74 | 2.40 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.71 | 0.67 | 0.77 | 0.71 | 2.34 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.75 | 0.73 | 0.77 | 0.75 | 2.38 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.70 | 0.62 | 0.73 | 0.70 | 2.38 | 0 | 0 | 0 |
| once | 16 | 16 | 0.74 | 0.66 | 0.82 | 0.73 | 1.89 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.69 | 0.67 | 0.71 | 0.68 | 2.32 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.74 | 0.70 | 0.81 | 0.74 | 2.27 | 0 | 0 | 0 |
| since | 13 | 13 | 0.85 | 0.77 | 0.93 | 0.85 | 2.01 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.72 | 0.67 | 0.79 | 0.72 | 2.03 | 0 | 0 | 0 |
| until | 6 | 6 | 0.79 | 0.75 | 0.82 | 0.79 | 2.16 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.77 | 0.71 | 0.83 | 0.77 | 1.96 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.73 | 0.37 | 0.87 | 0.73 | 2.24 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.76 | 0.68 | 0.81 | 0.76 | 2.36 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.81 | 0.64 | 0.92 | 0.81 | 2.17 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.82 | 0.75 | 0.87 | 0.82 | 2.33 | 0 | 0 | 0 |
| let | 4 | 4 | 0.75 | 0.69 | 0.78 | 0.75 | 2.40 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.70 | 0.66 | 0.79 | 0.70 | 2.27 | 0 | 0 | 0 |
| long | 12 | 12 | 0.77 | 0.70 | 0.93 | 0.77 | 1.94 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.76 | 0.67 | 0.81 | 0.76 | 2.17 | 0 | 0 | 0 |
| match | 11 | 11 | 0.72 | 0.63 | 0.78 | 0.72 | 2.29 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.75 | 0.72 | 0.79 | 0.75 | 2.05 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.10 | 0.07 | 0.17 | 0.10 | 1.92 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.88 | 0.46 | 1.11 | 0.88 | 2.16 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.69 | 0.51 | 0.88 | 0.69 | 1.64 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.18 | 0.07 | 0.69 | 0.18 | 0.40 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.83 | 0.72 | 0.89 | 0.83 | 1.35 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.75 | 0.72 | 0.80 | 0.75 | 2.37 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.72 | 0.68 | 0.80 | 0.72 | 2.33 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.80 | 0.68 | 0.91 | 0.80 | 2.30 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.73 | 0.59 | 0.81 | 0.72 | 2.23 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.76 | 0.70 | 0.81 | 0.76 | 1.59 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.58 | 0.37 | 0.81 | 0.58 | 2.07 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.28 | 0.10 | 0.67 | 0.28 | 2.12 | 0 | 0 | 0 |
| state | 42 | 41 | 0.15 | 0.03 | 0.86 | 0.15 | 1.73 | 1 | 0 | 0 |
| aggstate | 16 | 10 | 0.35 | 0.04 | 0.96 | 0.35 | 2.02 | 6 | 0 | 0 |

### Where verimon is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.19 | 0.21 | 1.11 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 1.09 |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.03 | 0.03 | 1.08 |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.16 | 0.17 | 1.05 |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 1.01 |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.98 |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.98 |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.09 | 0.09 | 0.97 |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.96 |
| agg-few-big | fewb | `(r <- CNT y; x ((ONCE[0,500] A(x,y)) AND NOT ONCE[0,500] A(y,x))) AND ONCE[0,50] B(x,z)` | 1.27 | 1.21 | 0.96 |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.96 |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.96 |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.04 | 0.04 | 0.95 |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.95 |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.94 |

### Where verimon is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.93 | 0.08 | 0.03 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 3.01 | 0.09 | 0.03 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.76 | 0.09 | 0.03 |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | 3.66 | 0.13 | 0.04 |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 3.30 | 0.13 | 0.04 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.99 | 0.08 | 0.04 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.14 | 0.13 | 0.04 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.14 | 0.13 | 0.04 |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 2.14 | 0.09 | 0.04 |
| agg-cntor | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND B(x,z)` | 2.40 | 0.11 | 0.04 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.23 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.35 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.53 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.91 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.73 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.24 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.46 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.07 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.28 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.23 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.29 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.92 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.93 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.33 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.27 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.61 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.60 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.21 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.20 s |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.11 s |
| agg-cntlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- CNT y; x q(x,y)) AND B(x,z)` | timeout | 0.20 s |
| agg-cntand | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | timeout | 0.32 s |
| agg-antimany | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT (EXISTS x. ONCE[0,300] A(x,y)))) AND B(x,z)` | timeout | 0.48 s |
| agg-medlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- MED y; x q(x,y)) AND B(x,z)` | timeout | 0.24 s |
| agg-three | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN ((r <- SUM y; x q(x,y)) AND B(x,z)) OR ((r <- CNT y; x q(x,y)) AND B(x,z)) OR ((r <- MAX y; x q(x,y)) AND B(x,z))` | timeout | 0.45 s |
| agg-big | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND ONCE[0,300] A(x,z)` | timeout | 4.26 s |

## All formulas

Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.

| name | log | formula | verimon/old s | verimon/old CPU s | verimon/old net s | verimon/old MB | verimon s | verimon CPU s | verimon net s | verimon MB | ratio | agree | why |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| join-both | base | `A(x,y) AND B(x,y)` | 0.33 | 0.33 | 0.00 | 13 | 0.24 | 0.24 | 0.01 | 31 | 0.73 | yes | equi-join on both columns: a set intersection |
| join-one | base | `A(x,y) AND B(y,z)` | 0.40 | 0.40 | 0.08 | 13 | 0.30 | 0.30 | 0.07 | 31 | 0.75 | yes | one shared column, the common case |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.37 | 0.37 | 0.05 | 13 | 0.28 | 0.28 | 0.05 | 31 | 0.76 | yes | both columns shared, permuted: the index must reorder |
| join-first | base | `A(x,y) AND B(z,x)` | 0.43 | 0.43 | 0.11 | 13 | 0.33 | 0.33 | 0.10 | 32 | 0.76 | yes | shared column in different positions |
| join-chain3 | base | `A(x,y) AND B(y,z) AND C(z)` | 0.41 | 0.41 | 0.07 | 13 | 0.27 | 0.27 | 0.02 | 31 | 0.65 | yes | a chain closed by a unary filter |
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | 0.43 | 0.43 | 0.10 | 13 | 0.33 | 0.33 | 0.10 | 32 | 0.76 | yes | four-way chain: the multi-way join |
| join-ternary | base | `A(x,y) AND D(y,z,w)` | 0.29 | 0.29 | 0.03 | 13 | 0.20 | 0.20 | 0.03 | 31 | 0.71 | yes | binary with ternary |
| join-self3 | base | `D(x,y,z) AND D(z,y,x)` | 0.19 | 0.19 | 0.02 | 13 | 0.13 | 0.13 | 0.02 | 30 | 0.66 | yes | ternary self-join, all columns permuted |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.34 | 0.34 | 0.01 | 13 | 0.25 | 0.25 | 0.01 | 31 | 0.73 | yes | intersection with unary filters on both columns |
| join-rate10 | rate10 | `A(x,y) AND B(y,z)` | 0.10 | 0.10 | 0.01 | 13 | 0.09 | 0.09 | 0.01 | 30 | 0.86 | yes | 10 events per predicate per time point |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 0.40 | 0.40 | 0.08 | 13 | 0.30 | 0.30 | 0.07 | 31 | 0.75 | yes | 40 (the base log) |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 0.85 | 0.84 | 0.19 | 14 | 0.63 | 0.63 | 0.19 | 32 | 0.75 | yes | 80: result size grows with the square of the rate |
| join-dom50 | dom50 | `A(x,y) AND B(y,z)` | 0.44 | 0.43 | 0.12 | 13 | 0.33 | 0.33 | 0.11 | 32 | 0.76 | yes | small domain: many matches per key |
| join-dom1000 | dom1000 | `A(x,y) AND B(y,z)` | 0.38 | 0.38 | 0.06 | 13 | 0.28 | 0.28 | 0.06 | 31 | 0.74 | yes | large domain: few matches, more distinct keys |
| tri-base | base | `A(x,y) AND B(y,z) AND A(z,x)` | 0.44 | 0.44 | 0.11 | 13 | 0.34 | 0.34 | 0.11 | 32 | 0.77 | yes | a triangle over 40 tuples per operand: almost no result |
| tri-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,x)` | 0.46 | 0.46 | 0.15 | 13 | 0.38 | 0.37 | 0.15 | 32 | 0.81 | yes | a small domain: more partial results |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 0.21 | 0.21 | 0.18 | 25 | 0.14 | 0.14 | 0.11 | 36 | 0.66 | yes | uniform: the pairwise join has five times the tuples of an operand |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 1.18 | 1.17 | 1.14 | 57 | 0.27 | 0.27 | 0.25 | 39 | 0.23 | yes | skewed: a few nodes with most of the edges make the pairwise join large |
| cyc4-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,x)` | 0.54 | 0.54 | 0.23 | 13 | 0.45 | 0.45 | 0.23 | 32 | 0.82 | yes | a cycle of four over small tables |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | 1.09 | 1.07 | 1.04 | 44 | 0.56 | 0.56 | 0.54 | 46 | 0.51 | yes | a cycle of four: two joins grow before the last operand closes it |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.59 | 0.59 | 0.52 | 15 | 0.06 | 0.05 | 0.00 | 30 | 0.09 | yes | the first two operands share no column: a cross product in the order of the formula |
| order-window | tp250 | `(ONCE[0,20] A(x,y)) AND (ONCE[0,20] B(y,z)) AND C(x)` | 0.53 | 0.53 | 0.51 | 17 | 0.10 | 0.10 | 0.08 | 34 | 0.19 | yes | two windows are joined before the small table that restricts them |
| andnot-both | base | `A(x,y) AND NOT B(x,y)` | 0.38 | 0.37 | 0.05 | 13 | 0.28 | 0.28 | 0.05 | 32 | 0.73 | yes | difference on both columns |
| andnot-one | base | `A(x,y) AND NOT C(x)` | 0.31 | 0.31 | 0.05 | 13 | 0.21 | 0.21 | 0.04 | 31 | 0.69 | yes | anti-join on one column |
| andnot-swap | base | `A(x,y) AND NOT B(y,x)` | 0.42 | 0.42 | 0.10 | 13 | 0.32 | 0.32 | 0.09 | 32 | 0.76 | yes | permuted |
| andnot-exists | base | `A(x,y) AND NOT (EXISTS z. B(x,z))` | 0.45 | 0.45 | 0.13 | 13 | 0.34 | 0.34 | 0.12 | 32 | 0.76 | yes | projection, then anti-join |
| andnot-wide | base | `D(x,y,z) AND NOT A(x,y)` | 0.27 | 0.27 | 0.01 | 13 | 0.20 | 0.19 | 0.02 | 31 | 0.71 | yes | ternary minus binary |
| andnot-chain | base | `A(x,y) AND B(y,z) AND NOT A(z,x)` | 0.45 | 0.45 | 0.13 | 13 | 0.35 | 0.35 | 0.12 | 32 | 0.78 | yes | anti-join after a join |
| andnot-dom50 | dom50 | `A(x,y) AND NOT B(x,y)` | 0.36 | 0.36 | 0.05 | 13 | 0.27 | 0.27 | 0.05 | 31 | 0.74 | yes | small domain: most tuples are removed |
| andnot-dom1000 | dom1000 | `A(x,y) AND NOT B(x,y)` | 0.37 | 0.37 | 0.05 | 13 | 0.27 | 0.27 | 0.05 | 32 | 0.73 | yes | large domain: almost nothing is removed |
| rel-lt | base | `A(x,y) AND x < y` | 0.27 | 0.27 | 0.03 | 13 | 0.19 | 0.19 | 0.03 | 31 | 0.70 | yes | a filter that keeps half |
| rel-eq | base | `A(x,y) AND x = y` | 0.24 | 0.24 | 0.00 | 13 | 0.16 | 0.16 | 0.00 | 30 | 0.67 | yes | a filter that keeps almost nothing |
| rel-const | base | `A(x,y) AND x < 20` | 0.25 | 0.25 | 0.01 | 13 | 0.17 | 0.17 | 0.01 | 30 | 0.67 | yes | constant bound |
| rel-notlt | base | `A(x,y) AND NOT x < y` | 0.27 | 0.27 | 0.03 | 13 | 0.19 | 0.19 | 0.03 | 30 | 0.70 | yes | negated constraint |
| rel-assign | base | `A(x,y) AND z = x + y` | 0.32 | 0.32 | 0.08 | 13 | 0.23 | 0.23 | 0.07 | 31 | 0.72 | yes | an assignment adds a column |
| rel-assign2 | base | `A(x,y) AND B(y,z) AND w = x + z` | 0.41 | 0.41 | 0.09 | 13 | 0.32 | 0.32 | 0.09 | 32 | 0.77 | yes | assignment after a join |
| rel-joinlt | base | `A(x,y) AND B(y,z) AND x < z` | 0.40 | 0.40 | 0.08 | 13 | 0.31 | 0.30 | 0.08 | 31 | 0.76 | yes | constraint across a join |
| rel-two | base | `A(x,y) AND x < y AND y < 100` | 0.27 | 0.27 | 0.03 | 13 | 0.18 | 0.18 | 0.02 | 31 | 0.68 | yes | two constraints |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.42 | 0.42 | 0.09 | 13 | 0.32 | 0.32 | 0.09 | 32 | 0.77 | yes | union |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.40 | 0.40 | 0.07 | 13 | 0.29 | 0.29 | 0.06 | 32 | 0.73 | yes | union of filtered operands |
| exists-one | base | `EXISTS y. A(x,y)` | 0.33 | 0.33 | 0.09 | 13 | 0.24 | 0.24 | 0.08 | 31 | 0.73 | yes | projection |
| exists-join | base | `(EXISTS x. A(x,y)) AND B(y,z)` | 0.37 | 0.37 | 0.05 | 13 | 0.28 | 0.28 | 0.05 | 31 | 0.75 | yes | projection feeding a join |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.41 | 0.40 | 0.06 | 13 | 0.31 | 0.31 | 0.06 | 31 | 0.75 | yes | quantifier over a join, guarded |
| exists-wide | base | `(EXISTS z. D(x,y,z)) AND NOT A(x,y)` | 0.29 | 0.29 | 0.03 | 13 | 0.22 | 0.22 | 0.04 | 31 | 0.74 | yes | projection of a ternary, then anti-join |
| prev-unary | base | `PREV[0,1] C(x)` | 0.18 | 0.18 | 0.01 | 13 | 0.11 | 0.11 | 0.01 | 30 | 0.64 | yes | one time point back |
| next-unary | base | `NEXT[0,1] C(x)` | 0.18 | 0.18 | 0.01 | 13 | 0.11 | 0.11 | 0.01 | 30 | 0.62 | yes | one time point ahead: a one-step buffer |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.34 | 0.33 | 0.01 | 13 | 0.25 | 0.25 | 0.02 | 32 | 0.73 | yes | joined with the previous table |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.34 | 0.33 | 0.01 | 13 | 0.25 | 0.25 | 0.02 | 31 | 0.73 | yes | joined with the next table |
| prev-first | base | `A(x,y) AND NOT PREV[0,1] A(x,y)` | 0.30 | 0.30 | 0.07 | 13 | 0.22 | 0.22 | 0.06 | 31 | 0.73 | yes | tuples new since the previous time point |
| prev-join3 | base | `A(x,y) AND PREV[0,1] (B(x,z) AND C(z))` | 0.36 | 0.36 | 0.02 | 13 | 0.27 | 0.26 | 0.02 | 32 | 0.73 | yes | Prev of a join |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.33 | 0.33 | 0.00 | 13 | 0.24 | 0.24 | 0.01 | 31 | 0.72 | yes | previous time point with the same timestamp |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.33 | 0.33 | 0.00 | 13 | 0.24 | 0.24 | 0.01 | 31 | 0.72 | yes | next time point with the same timestamp |
| once-raw0 | base | `ONCE[0,0] C(x)` | 0.19 | 0.19 | 0.03 | 13 | 0.13 | 0.13 | 0.03 | 30 | 0.67 | yes | the current time point only |
| once-raw5 | base | `ONCE[0,5] C(x)` | 0.25 | 0.25 | 0.08 | 13 | 0.17 | 0.17 | 0.07 | 30 | 0.67 | yes | unguarded, small predicate: the verdict is the window |
| once-raw20 | base | `ONCE[0,20] C(x)` | 0.30 | 0.30 | 0.13 | 13 | 0.20 | 0.20 | 0.10 | 31 | 0.66 | yes | window of 200 tuples, at most 200 distinct |
| once-g1 | base | `A(x,y) AND ONCE[0,1] B(x,y)` | 0.53 | 0.53 | 0.21 | 14 | 0.41 | 0.41 | 0.18 | 32 | 0.77 | yes | guarded: the window is probed, not printed |
| once-g5 | base | `A(x,y) AND ONCE[0,5] B(x,y)` | 0.64 | 0.64 | 0.32 | 14 | 0.47 | 0.46 | 0.24 | 33 | 0.73 | yes | 240 tuples in the window |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.96 | 0.96 | 0.63 | 16 | 0.70 | 0.69 | 0.46 | 37 | 0.73 | yes | 2000 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.79 | 1.75 | 1.43 | 35 | 1.24 | 1.24 | 1.01 | 58 | 0.70 | yes | 20000: half of the 40000 possible tuples |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | 1.53 | 1.53 | 1.21 | 85 | 1.26 | 1.23 | 1.01 | 107 | 0.82 | yes | the window saturates: every tuple has been seen |
| once-first5 | base | `A(x,y) AND NOT ONCE[1,5] A(x,y)` | 0.61 | 0.60 | 0.37 | 14 | 0.46 | 0.45 | 0.30 | 33 | 0.75 | yes | first occurrence within the window |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | 0.91 | 0.91 | 0.67 | 16 | 0.67 | 0.67 | 0.51 | 36 | 0.73 | yes |  |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | 1.61 | 1.60 | 1.37 | 36 | 1.18 | 1.17 | 1.01 | 57 | 0.73 | yes |  |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | 1.07 | 1.06 | 0.80 | 15 | 0.77 | 0.77 | 0.60 | 33 | 0.72 | yes | positive lower bound: entries wait before they count |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | 0.97 | 0.97 | 0.71 | 26 | 0.74 | 0.73 | 0.56 | 46 | 0.77 | yes | a long wait, a short window |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | 1.08 | 1.08 | 0.75 | 88 | 0.83 | 0.83 | 0.60 | 90 | 0.77 | yes | unbounded: the window only grows |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | 0.91 | 0.91 | 0.67 | 79 | 0.71 | 0.71 | 0.55 | 85 | 0.78 | yes | first occurrence ever |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | 0.93 | 0.93 | 0.61 | 16 | 0.72 | 0.71 | 0.48 | 35 | 0.78 | yes | half-open interval |
| onceex-5 | base | `C(x) AND (EXISTS y. ONCE[0,5] A(x,y))` | 0.50 | 0.50 | 0.25 | 13 | 0.36 | 0.36 | 0.19 | 32 | 0.71 | yes | the window is projected before the guard applies |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | 0.50 | 0.50 | 0.24 | 14 | 0.34 | 0.33 | 0.16 | 32 | 0.68 | yes |  |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | 0.49 | 0.49 | 0.23 | 15 | 0.33 | 0.33 | 0.16 | 33 | 0.67 | yes |  |
| onceex-not5 | base | `C(x) AND NOT (EXISTS y. ONCE[1,5] A(x,y))` | 0.51 | 0.50 | 0.25 | 14 | 0.36 | 0.35 | 0.18 | 32 | 0.70 | yes | negated |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | 0.48 | 0.48 | 0.22 | 15 | 0.32 | 0.32 | 0.15 | 34 | 0.67 | yes |  |
| once-rate10 | rate10 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.17 | 0.17 | 0.08 | 14 | 0.14 | 0.14 | 0.06 | 32 | 0.81 | yes | 200 tuples in the window |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | 1.75 | 1.75 | 1.10 | 16 | 1.28 | 1.28 | 0.83 | 35 | 0.73 | yes | 1600 |
| once-dom50 | dom50 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.75 | 0.75 | 0.44 | 15 | 0.53 | 0.53 | 0.31 | 33 | 0.70 | yes | 2500 possible tuples: the window nearly saturates |
| once-dom1000 | dom1000 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.74 | 0.74 | 0.42 | 15 | 0.54 | 0.54 | 0.33 | 34 | 0.73 | yes | a million possible: every tuple new |
| since-bb5 | base | `A(x,y) SINCE[0,5] B(x,y)` | 0.48 | 0.47 | 0.15 | 14 | 0.41 | 0.41 | 0.18 | 32 | 0.85 | yes | both binary: the left operand must hold at every time point |
| since-bb50 | base | `A(x,y) SINCE[0,50] B(x,y)` | 0.51 | 0.51 | 0.19 | 15 | 0.43 | 0.42 | 0.20 | 33 | 0.83 | yes |  |
| since-bb500 | base | `A(x,y) SINCE[0,500] B(x,y)` | 0.51 | 0.51 | 0.18 | 26 | 0.44 | 0.44 | 0.21 | 44 | 0.87 | yes |  |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 0.55 | 0.55 | 0.21 | 14 | 0.48 | 0.48 | 0.24 | 32 | 0.88 | yes | unary left operand |
| since-u50 | base | `B(x,y) AND (C(x) SINCE[0,50] A(x,y))` | 0.58 | 0.58 | 0.24 | 15 | 0.51 | 0.51 | 0.27 | 34 | 0.88 | yes |  |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 0.58 | 0.58 | 0.24 | 26 | 0.54 | 0.54 | 0.29 | 44 | 0.93 | yes |  |
| since-nu5 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,5] A(x,y))` | 0.85 | 0.85 | 0.51 | 14 | 0.66 | 0.66 | 0.41 | 33 | 0.77 | yes | negated unary left operand |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 0.94 | 0.94 | 0.61 | 16 | 0.77 | 0.77 | 0.53 | 36 | 0.82 | yes |  |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | 0.99 | 0.99 | 0.65 | 26 | 0.81 | 0.81 | 0.56 | 45 | 0.81 | yes |  |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | 0.81 | 0.81 | 0.47 | 14 | 0.67 | 0.66 | 0.42 | 33 | 0.82 | yes | negated binary left operand |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | 1.24 | 1.24 | 0.90 | 15 | 1.03 | 1.02 | 0.78 | 34 | 0.83 | yes |  |
| since-lb | base | `A(x,y) SINCE[2,500] B(x,y)` | 0.60 | 0.59 | 0.27 | 26 | 0.53 | 0.53 | 0.30 | 44 | 0.90 | yes | positive lower bound |
| since-inf | base | `C(x) SINCE[5,*) A(x,y)` | 0.47 | 0.47 | 0.22 | 46 | 0.41 | 0.41 | 0.24 | 61 | 0.88 | yes | unbounded |
| ev-g1 | base | `A(x,y) AND EVENTUALLY[0,1] B(x,y)` | 0.54 | 0.54 | 0.22 | 14 | 0.41 | 0.41 | 0.18 | 32 | 0.76 | yes | one time point of delay |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 0.84 | 0.84 | 0.51 | 16 | 0.60 | 0.60 | 0.37 | 35 | 0.72 | yes | verdicts delayed by 20 time points |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.83 | 1.83 | 1.51 | 47 | 1.33 | 1.33 | 1.10 | 71 | 0.73 | yes | 500 time points buffered |
| ev-n1 | base | `A(x,y) AND NOT EVENTUALLY[0,1] B(x,y)` | 0.59 | 0.58 | 0.26 | 14 | 0.46 | 0.46 | 0.23 | 32 | 0.79 | yes | negated (the P2 shape) |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 0.88 | 0.88 | 0.56 | 16 | 0.64 | 0.64 | 0.41 | 34 | 0.73 | yes |  |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | 1.80 | 1.79 | 1.47 | 47 | 1.32 | 1.31 | 1.09 | 69 | 0.73 | yes |  |
| ev-raw5 | base | `EVENTUALLY[0,5] C(x)` | 0.25 | 0.25 | 0.08 | 13 | 0.17 | 0.17 | 0.07 | 30 | 0.67 | yes | unguarded, small predicate |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | 0.50 | 0.50 | 0.24 | 14 | 0.34 | 0.33 | 0.16 | 32 | 0.67 | yes | quantifier over the future window |
| until-bb5 | base | `A(x,y) UNTIL[0,5] B(x,y)` | 0.49 | 0.49 | 0.17 | 14 | 0.38 | 0.38 | 0.15 | 32 | 0.77 | yes | both binary |
| until-bb50 | base | `A(x,y) UNTIL[0,50] B(x,y)` | 0.56 | 0.54 | 0.22 | 16 | 0.44 | 0.43 | 0.20 | 35 | 0.79 | yes |  |
| until-bb500 | base | `A(x,y) UNTIL[0,500] B(x,y)` | 0.54 | 0.54 | 0.21 | 30 | 0.44 | 0.44 | 0.21 | 51 | 0.81 | yes |  |
| until-u5 | base | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.50 | 0.50 | 0.16 | 14 | 0.38 | 0.37 | 0.13 | 32 | 0.75 | yes | unary left operand |
| until-u50 | base | `B(x,y) AND (C(x) UNTIL[0,50] A(x,y))` | 0.56 | 0.56 | 0.22 | 16 | 0.44 | 0.44 | 0.20 | 36 | 0.79 | yes |  |
| until-nu20 | base | `B(x,y) AND ((NOT C(x)) UNTIL[0,20] A(x,y))` | 0.96 | 0.96 | 0.62 | 16 | 0.79 | 0.79 | 0.55 | 35 | 0.82 | yes | negated unary left operand |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 0.81 | 0.81 | 0.48 | 17 | 0.61 | 0.61 | 0.37 | 36 | 0.75 | yes | the same timestamp only: 60 time points |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | 1.14 | 1.13 | 0.80 | 23 | 0.89 | 0.89 | 0.66 | 46 | 0.79 | yes | 180 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.56 | 1.56 | 1.23 | 43 | 1.28 | 1.28 | 1.04 | 67 | 0.82 | yes | 660 time points buffered under the conjunction |
| burst-p2 | burst | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,5] C(y)` | 0.35 | 0.35 | 0.09 | 17 | 0.26 | 0.26 | 0.08 | 36 | 0.73 | yes | the P2 policy shape |
| burst-u1 | burst | `A(x,y) UNTIL[0,1] B(x,y)` | 0.52 | 0.52 | 0.19 | 16 | 0.40 | 0.40 | 0.17 | 35 | 0.77 | yes | Until over 120 time points |
| burst-u5 | burst | `A(x,y) UNTIL[0,5] B(x,y)` | 0.52 | 0.52 | 0.19 | 20 | 0.42 | 0.42 | 0.19 | 40 | 0.81 | yes |  |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.55 | 0.55 | 0.21 | 24 | 0.46 | 0.46 | 0.21 | 46 | 0.83 | yes | unary left operand |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | 1.39 | 1.39 | 1.06 | 22 | 1.01 | 1.01 | 0.77 | 45 | 0.73 | yes | the past on the same log, for comparison |
| burst-p3 | burst | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.53 | 0.52 | 0.19 | 24 | 0.38 | 0.38 | 0.14 | 43 | 0.71 | yes | the P3 policy shape |
| nest-oo5 | base | `A(x,y) AND ONCE[0,5] (B(y,z) AND ONCE[0,5] C(z))` | 0.58 | 0.58 | 0.24 | 14 | 0.46 | 0.46 | 0.22 | 32 | 0.80 | yes | a window over a window |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | 1.36 | 1.36 | 1.02 | 15 | 1.10 | 1.09 | 0.85 | 34 | 0.81 | yes |  |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | 2.39 | 2.38 | 2.04 | 16 | 1.90 | 1.89 | 1.65 | 35 | 0.80 | yes |  |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | 0.95 | 0.95 | 0.85 | 16 | 0.36 | 0.35 | 0.27 | 35 | 0.37 | yes | a long outer window, on the thin log |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | 1.38 | 1.38 | 1.05 | 15 | 1.10 | 1.10 | 0.85 | 35 | 0.79 | yes | future over past |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | 1.41 | 1.40 | 1.06 | 16 | 1.10 | 1.10 | 0.86 | 36 | 0.78 | yes | past over future |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | 1.17 | 1.16 | 0.82 | 16 | 0.86 | 0.86 | 0.61 | 35 | 0.73 | yes | a window as the left operand of Since |
| nest-notso | base | `A(x,y) AND NOT ((B(x,y) SINCE[0,20] A(x,y)) AND ONCE[0,20] C(y))` | 0.65 | 0.65 | 0.31 | 14 | 0.54 | 0.54 | 0.29 | 33 | 0.83 | yes | negated Since |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 0.62 | 0.62 | 0.29 | 14 | 0.54 | 0.54 | 0.30 | 33 | 0.87 | yes | anti-join with a Since |
| nest-notuntil | base | `A(x,y) AND NOT (C(x) UNTIL[0,20] B(x,y))` | 0.61 | 0.61 | 0.27 | 15 | 0.44 | 0.44 | 0.20 | 34 | 0.72 | yes | anti-join with an Until |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | 1.42 | 1.42 | 1.09 | 19 | 1.02 | 1.02 | 0.79 | 38 | 0.72 | yes | last occurrence: past and future together |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 0.39 | 0.39 | 0.15 | 13 | 0.29 | 0.29 | 0.13 | 31 | 0.75 | yes | grouped count, about 200 groups |
| agg-sum | base | `r <- SUM y; x A(x,y)` | 0.40 | 0.40 | 0.16 | 13 | 0.29 | 0.29 | 0.13 | 31 | 0.73 | yes |  |
| agg-min | base | `r <- MIN y; x A(x,y)` | 0.38 | 0.38 | 0.14 | 13 | 0.29 | 0.29 | 0.13 | 31 | 0.77 | yes |  |
| agg-max | base | `r <- MAX y; x A(x,y)` | 0.38 | 0.38 | 0.14 | 13 | 0.29 | 0.29 | 0.13 | 31 | 0.76 | yes |  |
| agg-avg | base | `r <- AVG y; x A(x,y)` | 0.51 | 0.50 | 0.27 | 13 | 0.41 | 0.41 | 0.25 | 31 | 0.81 | yes |  |
| agg-med | base | `r <- MED y; x A(x,y)` | 0.53 | 0.52 | 0.29 | 13 | 0.42 | 0.42 | 0.26 | 31 | 0.80 | yes | the median needs the whole group |
| agg-nogroup | base | `r <- CNT y A(x,y)` | 0.25 | 0.25 | 0.02 | 13 | 0.17 | 0.17 | 0.01 | 30 | 0.68 | yes | one group |
| agg-join | base | `r <- CNT z; x (A(x,y) AND B(y,z))` | 0.45 | 0.44 | 0.12 | 13 | 0.34 | 0.34 | 0.11 | 32 | 0.76 | yes | aggregation of a join |
| aggonce-cnt5 | base | `r <- CNT y; x ONCE[0,5] A(x,y)` | 0.75 | 0.75 | 0.51 | 14 | 0.62 | 0.62 | 0.46 | 33 | 0.82 | yes | grouped count of the window |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | 1.07 | 1.06 | 0.83 | 16 | 0.95 | 0.95 | 0.79 | 34 | 0.89 | yes |  |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | 1.62 | 1.61 | 1.38 | 31 | 1.41 | 1.41 | 1.25 | 50 | 0.87 | yes |  |
| aggonce-sum5 | base | `r <- SUM y; x ONCE[0,5] A(x,y)` | 0.77 | 0.77 | 0.53 | 14 | 0.64 | 0.64 | 0.48 | 33 | 0.84 | yes |  |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | 1.09 | 1.08 | 0.84 | 16 | 0.91 | 0.91 | 0.75 | 34 | 0.84 | yes |  |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | 1.60 | 1.59 | 1.35 | 31 | 1.33 | 1.33 | 1.17 | 50 | 0.83 | yes |  |
| aggonce-min5 | base | `r <- MIN y; x ONCE[0,5] A(x,y)` | 0.90 | 0.90 | 0.66 | 14 | 0.76 | 0.75 | 0.59 | 33 | 0.84 | yes | the extremum leaves with its tuple: an order per group |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | 1.23 | 1.22 | 0.99 | 17 | 1.00 | 1.00 | 0.84 | 37 | 0.82 | yes |  |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | 1.26 | 1.26 | 1.02 | 17 | 1.12 | 1.11 | 0.95 | 37 | 0.89 | yes |  |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | 1.20 | 1.20 | 0.96 | 14 | 1.05 | 1.05 | 0.89 | 33 | 0.88 | yes |  |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | 1.76 | 1.76 | 1.53 | 16 | 1.62 | 1.62 | 1.46 | 36 | 0.92 | yes |  |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | 1.45 | 1.45 | 1.21 | 14 | 1.28 | 1.28 | 1.12 | 33 | 0.88 | yes |  |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | 2.04 | 2.04 | 1.80 | 15 | 1.81 | 1.81 | 1.65 | 34 | 0.89 | yes |  |
| aggonce-c5 | base | `r <- CNT x ONCE[0,5] C(x)` | 0.21 | 0.21 | 0.04 | 13 | 0.14 | 0.14 | 0.04 | 31 | 0.65 | yes | closed left operand, no group: the fused window |
| aggonce-c50 | base | `r <- CNT x ONCE[0,50] C(x)` | 0.23 | 0.23 | 0.06 | 14 | 0.15 | 0.15 | 0.05 | 32 | 0.64 | yes |  |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.22 | 0.22 | 0.06 | 16 | 0.15 | 0.15 | 0.05 | 33 | 0.68 | yes |  |
| aggonce-c2000 | base | `r <- CNT x ONCE[0,2000] C(x)` | 0.22 | 0.22 | 0.05 | 19 | 0.15 | 0.15 | 0.05 | 35 | 0.69 | yes |  |
| aggonce-wide | base | `r <- CNT z; x,y ONCE[0,5] D(x,y,z)` | 0.34 | 0.34 | 0.17 | 13 | 0.27 | 0.27 | 0.17 | 32 | 0.80 | yes | two group columns over a ternary window |
| aggonce-rate10 | rate10 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.39 | 0.39 | 0.32 | 14 | 0.33 | 0.33 | 0.28 | 32 | 0.86 | yes | the same sum as the rate and the domain grow |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.63 | 1.63 | 1.17 | 16 | 1.28 | 1.28 | 0.98 | 35 | 0.79 | yes |  |
| aggonce-dom50 | dom50 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.61 | 0.61 | 0.39 | 15 | 0.46 | 0.46 | 0.31 | 33 | 0.75 | yes | 50 groups, many tuples each |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.91 | 1.90 | 1.67 | 15 | 1.67 | 1.66 | 1.51 | 34 | 0.87 | yes | up to 840 groups of one or two tuples |
| aggev-cnt5 | base | `r <- CNT y; x EVENTUALLY[0,5] A(x,y)` | 0.88 | 0.88 | 0.64 | 14 | 0.76 | 0.76 | 0.60 | 33 | 0.87 | yes | the window completes late |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | 1.10 | 1.10 | 0.86 | 15 | 0.96 | 0.95 | 0.79 | 34 | 0.87 | yes |  |
| aggguard-cnt | base | `A(x,y) AND (r <- CNT z; y B(y,z)) AND r < 3` | 0.52 | 0.52 | 0.19 | 13 | 0.39 | 0.38 | 0.15 | 32 | 0.75 | yes | aggregate joined and filtered |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | 0.82 | 0.82 | 0.57 | 15 | 0.64 | 0.64 | 0.47 | 33 | 0.78 | yes | aggregate of a window, guarded |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | 1.14 | 1.14 | 0.88 | 15 | 0.96 | 0.96 | 0.79 | 34 | 0.84 | yes | aggregate of a window, anti-joined |
| let-once | base | `LET P(x) = ONCE[0,50] C(x) IN A(x,y) AND P(x)` | 0.38 | 0.38 | 0.13 | 14 | 0.27 | 0.27 | 0.09 | 32 | 0.69 | yes | a window bound once, used as a predicate |
| let-twice | base | `LET Q(x,y) = A(x,y) AND B(y,x) IN Q(x,y) AND ONCE[0,50] Q(y,x)` | 0.38 | 0.38 | 0.06 | 13 | 0.28 | 0.28 | 0.05 | 32 | 0.75 | yes | one definition used twice, permuted |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.44 | 0.43 | 0.09 | 13 | 0.33 | 0.33 | 0.09 | 32 | 0.77 | yes | a negated definition |
| let-nested | base | `LET P(x,y) = A(x,y) AND NOT B(x,y) IN LET Q(x) = EXISTS y. P(x,y) IN C(x) AND Q(x)` | 0.45 | 0.45 | 0.11 | 13 | 0.35 | 0.35 | 0.11 | 32 | 0.78 | yes | two levels |
| wide-once5 | base | `D(x,y,z) AND ONCE[0,5] D(x,y,z)` | 0.26 | 0.26 | 0.08 | 13 | 0.19 | 0.19 | 0.08 | 31 | 0.73 | yes | three-column tuples in the window |
| wide-once50 | base | `D(x,y,z) AND ONCE[0,50] D(x,y,z)` | 0.32 | 0.32 | 0.15 | 14 | 0.22 | 0.22 | 0.11 | 32 | 0.68 | yes |  |
| wide-once500 | base | `D(x,y,z) AND ONCE[0,500] D(x,y,z)` | 0.47 | 0.47 | 0.29 | 20 | 0.32 | 0.32 | 0.21 | 38 | 0.68 | yes |  |
| wide-first | base | `D(x,y,z) AND NOT ONCE[1,50] D(x,y,z)` | 0.32 | 0.32 | 0.14 | 14 | 0.21 | 0.21 | 0.11 | 33 | 0.68 | yes | first occurrence of a ternary tuple |
| wide-ev | base | `D(x,y,z) AND EVENTUALLY[0,20] D(x,y,z)` | 0.29 | 0.29 | 0.11 | 14 | 0.20 | 0.20 | 0.09 | 32 | 0.68 | yes |  |
| wide-since | base | `D(x,y,z) SINCE[0,20] D(z,y,x)` | 0.23 | 0.23 | 0.06 | 13 | 0.17 | 0.17 | 0.06 | 31 | 0.74 | yes | Since with permuted ternary operands |
| wide-until | base | `D(x,y,z) UNTIL[0,20] D(z,y,x)` | 0.24 | 0.24 | 0.07 | 13 | 0.16 | 0.16 | 0.05 | 31 | 0.66 | yes |  |
| wide-oncejoin | base | `D(x,y,z) AND ONCE[0,50] (A(x,y) AND B(y,z))` | 0.52 | 0.52 | 0.17 | 14 | 0.41 | 0.41 | 0.16 | 33 | 0.79 | yes | a join inside the window |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 0.64 | 0.64 | 0.26 | 13 | 0.50 | 0.50 | 0.22 | 32 | 0.78 | yes | 88 tuples in the window |
| long-g100 | long | `A(x,y) AND ONCE[0,100] B(x,y)` | 0.89 | 0.89 | 0.52 | 15 | 0.66 | 0.66 | 0.39 | 34 | 0.75 | yes | 808 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | 1.60 | 1.59 | 1.22 | 22 | 1.24 | 1.23 | 0.96 | 43 | 0.78 | yes | 8008 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.58 | 1.58 | 1.21 | 88 | 1.22 | 1.22 | 0.95 | 108 | 0.77 | yes | 80008: twice the 40000 possible tuples |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | 0.88 | 0.87 | 0.59 | 15 | 0.64 | 0.64 | 0.44 | 33 | 0.73 | yes |  |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | 1.37 | 1.36 | 1.08 | 86 | 1.04 | 1.04 | 0.83 | 108 | 0.76 | yes |  |
| long-ev100 | long | `A(x,y) AND NOT EVENTUALLY[0,100] B(x,y)` | 1.01 | 1.01 | 0.64 | 15 | 0.75 | 0.75 | 0.48 | 35 | 0.74 | yes | 100 time points buffered |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | 1.78 | 1.78 | 1.41 | 28 | 1.31 | 1.31 | 1.04 | 51 | 0.74 | yes | 1000 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 0.52 | 0.52 | 0.19 | 14 | 0.49 | 0.48 | 0.25 | 33 | 0.93 | yes |  |
| long-cnt100 | long | `r <- CNT x ONCE[0,100] C(x)` | 0.38 | 0.38 | 0.14 | 14 | 0.27 | 0.27 | 0.11 | 32 | 0.70 | yes | the fused count over 400 tuples |
| long-cnt10000 | long | `r <- CNT x ONCE[0,10000] C(x)` | 0.36 | 0.36 | 0.12 | 28 | 0.26 | 0.26 | 0.10 | 44 | 0.73 | yes | over 40000 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | 2.59 | 2.59 | 2.30 | 15 | 2.35 | 2.35 | 2.15 | 33 | 0.91 | yes | grouped sum over 800 tuples |
| pol-p2 | base | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,6] C(y)` | 0.35 | 0.35 | 0.09 | 14 | 0.26 | 0.26 | 0.09 | 32 | 0.74 | yes | P2: no report within six seconds |
| pol-p3 | base | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.53 | 0.53 | 0.21 | 14 | 0.36 | 0.35 | 0.13 | 32 | 0.67 | yes | P3: no earlier authorisation |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | 1.17 | 1.17 | 0.83 | 16 | 0.87 | 0.87 | 0.62 | 35 | 0.74 | yes | an A without a matching B in the window |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | 0.70 | 0.70 | 0.36 | 14 | 0.54 | 0.53 | 0.29 | 33 | 0.77 | yes | a nested chain of conditions |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | 0.65 | 0.65 | 0.42 | 16 | 0.49 | 0.49 | 0.34 | 35 | 0.75 | yes | a count over a window against a threshold |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.70 | 0.70 | 0.44 | 16 | 0.54 | 0.54 | 0.37 | 35 | 0.77 | yes | a sum over a window, anti-joined and thresholded |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | 0.59 | 0.59 | 0.27 | 15 | 0.46 | 0.46 | 0.23 | 34 | 0.78 | yes | first occurrence of a joined pair |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 1.18 | 1.18 | 0.84 | 19 | 0.93 | 0.93 | 0.69 | 37 | 0.79 | yes | past and future conditions together |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 1.52 | 1.52 | 1.18 | 34 | 1.23 | 1.23 | 0.98 | 58 | 0.81 | yes | the same on the bursty log |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 0.40 | 0.39 | 0.14 | 14 | 0.30 | 0.30 | 0.13 | 32 | 0.77 | yes | a Let-bound condition used positively and negatively |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.34 | 0.34 | 0.02 | 13 | 0.25 | 0.25 | 0.02 | 32 | 0.74 | yes | a one-test past regex, guarded |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.39 | 0.39 | 0.06 | 14 | 0.28 | 0.28 | 0.05 | 32 | 0.72 | yes | the same over a longer window |
| match-palt | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? + B(x,y)?)` | 0.44 | 0.44 | 0.12 | 14 | 0.35 | 0.34 | 0.12 | 32 | 0.78 | yes | a choice: two tables per step |
| match-pseq | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? . B(x,y)?)` | 0.40 | 0.39 | 0.07 | 13 | 0.29 | 0.29 | 0.06 | 32 | 0.72 | yes | a concatenation: the derivative walks two states |
| match-pstar | base | `A(x,y) AND MATCHP[0,10] (B(x,y)? . (A(x,y)? . B(x,y)?)*)` | 0.50 | 0.50 | 0.17 | 13 | 0.37 | 0.37 | 0.15 | 32 | 0.75 | yes | a star: the derivative set grows |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.37 | 0.37 | 0.05 | 14 | 0.25 | 0.25 | 0.02 | 33 | 0.68 | yes | the future twin, which buffers the window |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 0.49 | 0.49 | 0.17 | 15 | 0.36 | 0.36 | 0.13 | 33 | 0.72 | yes | a choice in the future |
| match-fseq | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? . B(x,y)?)` | 0.39 | 0.39 | 0.07 | 14 | 0.26 | 0.26 | 0.03 | 32 | 0.67 | yes | a concatenation in the future |
| match-fburst | burst | `A(x,y) AND MATCHF[0,3] B(x,y)?` | 0.71 | 0.71 | 0.38 | 20 | 0.51 | 0.51 | 0.27 | 38 | 0.72 | yes | the future regex on the bursty log |
| match-pnarrow | base | `C(x) AND MATCHP[0,20] (EXISTS y. A(x,y))?` | 0.35 | 0.35 | 0.10 | 13 | 0.26 | 0.26 | 0.09 | 32 | 0.75 | yes | the operand is narrower than the node's frame |
| match-pcnt | base | `r <- CNT x MATCHP[0,20] C(x)?` | 0.20 | 0.20 | 0.03 | 13 | 0.13 | 0.13 | 0.03 | 30 | 0.63 | yes | an aggregate over a past regex |
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | 0.46 | 0.45 | 0.13 | 14 | 0.34 | 0.34 | 0.11 | 32 | 0.75 | yes | a short window, the trigger at the conjunct's frame |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | 0.47 | 0.47 | 0.15 | 15 | 0.34 | 0.34 | 0.12 | 33 | 0.72 | yes | a longer window |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | 0.68 | 0.68 | 0.36 | 14 | 0.52 | 0.52 | 0.29 | 33 | 0.76 | yes | a positive lower bound: the window starts empty |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | 0.47 | 0.47 | 0.14 | 47 | 0.37 | 0.37 | 0.14 | 62 | 0.79 | yes | unbounded |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | 0.49 | 0.49 | 0.15 | 14 | 0.37 | 0.37 | 0.13 | 32 | 0.75 | yes | the trigger narrower than the conjunct |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.23 | 0.23 | -0.00 | 32 | - | yes | PAST_ALWAYS as a conjunct: the left operand B(x,y) AND FALSE |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.51 | 4.50 | 4.18 | 17 | 0.34 | 0.34 | 0.11 | 32 | 0.08 | NO | the release twin of atrig-5 |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | - | - | - | 0.35 | 0.35 | 0.13 | 33 | - | yes | a longer window |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | - | - | - | 0.53 | 0.53 | 0.31 | 33 | - | yes | a positive lower bound |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.30 | 2.30 | 1.96 | 17 | 0.38 | 0.38 | 0.14 | 33 | 0.17 | NO | the release narrower than the conjunct |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.46 | 4.45 | 4.13 | 17 | 0.31 | 0.31 | 0.08 | 32 | 0.07 | NO | releases that decide the verdict |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | - | - | - | 0.91 | 0.91 | 0.68 | 98 | - | yes | a negated left operand through the freeze rewrite |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.73 | 0.73 | 0.50 | 34 | - | yes | a temporal conjunct |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.24 | 0.24 | 0.01 | 32 | - | yes | ALWAYS as a conjunct: the left operand B(x,y) AND FALSE (Rewriting.thy) |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 30 | 0.95 | yes | no temporal operator under the freeze: the cost of FRZ itself |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 31 | 0.91 | yes | a past window over the frozen predicate |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.09 | 0.09 | 0.06 | 14 | 0.08 | 0.08 | 0.05 | 33 | 0.85 | yes | a wider one |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | 0.24 | 0.24 | 0.22 | 18 | 0.11 | 0.11 | 0.09 | 37 | 0.46 | yes | wider still |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 0.18 | 0.18 | 0.15 | 24 | 0.12 | 0.12 | 0.09 | 39 | 0.65 | yes | the unbounded past |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.07 | 0.07 | 0.04 | 13 | 0.06 | 0.06 | 0.03 | 32 | 0.87 | yes | a window that misses the current time point |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 30 | 0.96 | yes | the previous time point |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.02 | 14 | 0.05 | 0.05 | 0.01 | 31 | 0.98 | yes | a Since whose interval misses the current time point |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.06 | 0.06 | 0.03 | 31 | 0.96 | yes | the future dual of frz-oncelb |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.00 | 13 | 0.04 | 0.04 | 0.00 | 31 | 0.94 | yes | and of frz-sincelb |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.09 | 0.09 | 0.06 | 16 | 0.09 | 0.09 | 0.06 | 34 | 0.97 | yes | a frozen formula that lags: the window is replayed |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.19 | 0.19 | 0.16 | 19 | 0.16 | 0.16 | 0.13 | 35 | 0.83 | yes | it lags, and the frozen predicate is negated: nothing to hoist |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.16 | 0.16 | 0.13 | 18 | 0.17 | 0.17 | 0.14 | 35 | 1.05 | yes | it lags, and the frozen predicate is the left operand of a Since |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.09 | 0.09 | 0.07 | 17 | 0.09 | 0.09 | 0.06 | 35 | 0.93 | yes | frz-neglag with a lag of 30 time points: many pending verdicts |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.19 | 0.19 | 0.16 | 19 | 0.21 | 0.21 | 0.18 | 35 | 1.11 | yes | and frz-sincelag |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 30 | 0.96 | yes | the next time point |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 31 | 0.87 | yes | a future window |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.01 | 14 | 0.05 | 0.05 | 0.01 | 31 | 1.01 | yes | the frozen predicate in Since's right operand |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.03 | 0.03 | 0.01 | 13 | 0.03 | 0.03 | 0.01 | 31 | 1.08 | yes | and in Until's |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.04 | 14 | 0.05 | 0.05 | 0.03 | 31 | 0.98 | yes | a temporal formula frozen |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.04 | 0.04 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 31 | 0.95 | yes | two freezes, nested |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 0.06 | 0.06 | 0.03 | 14 | 0.05 | 0.05 | 0.02 | 32 | 0.87 | yes | a binary frozen predicate |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | 0.08 | 0.08 | 0.05 | 14 | 0.07 | 0.07 | 0.05 | 32 | 0.88 | yes | an aggregation over the frozen window |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 31 | 0.82 | yes | a projection over it |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 31 | 0.91 | yes | the freeze under a conjunction |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.04 | 0.04 | 0.03 | 32 | 0.92 | yes | frz-once20 on 250 time points |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.18 | 0.18 | 0.13 | 15 | 0.14 | 0.14 | 0.10 | 33 | 0.78 | yes | and on 1000 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | -0.00 | 13 | 0.02 | 0.02 | 0.00 | 30 | 1.09 | yes | frz-now on 250 time points |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.00 | 13 | 0.04 | 0.04 | 0.00 | 30 | 0.87 | yes | and on 1000 |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | 1.44 | 1.44 | 1.27 | 38 | 0.73 | 0.73 | 0.63 | 42 | 0.51 | yes | nested releases with 0 in their intervals below a freeze: the right operands are shared |
| frzrw-once | base | `C(x) AND ONCE[0,5] NOT B(x,x)` | 0.26 | 0.26 | 0.01 | 13 | 0.18 | 0.18 | 0.01 | 31 | 0.70 | yes | the guard frozen into a past window |
| frzrw-once20 | base | `C(x) AND ONCE[0,20] NOT B(x,x)` | 0.27 | 0.27 | 0.02 | 13 | 0.19 | 0.19 | 0.02 | 31 | 0.69 | yes | a wider one |
| frzrw-oncelb | base | `C(x) AND ONCE[2,10] NOT B(x,x)` | 0.47 | 0.46 | 0.21 | 22 | 0.41 | 0.41 | 0.24 | 36 | 0.88 | yes | a window that misses the current time point |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | 0.36 | 0.36 | 0.04 | 14 | 0.26 | 0.26 | 0.03 | 32 | 0.72 | yes | a binary guard |
| frzrw-sincer | base | `C(x) AND (C(x) SINCE[0,5] NOT B(x,x))` | 0.27 | 0.27 | 0.02 | 13 | 0.18 | 0.18 | 0.01 | 31 | 0.68 | yes | into Since's right operand |
| frzrw-sincelb | base | `C(x) AND ((EXISTS y. A(x,y)) SINCE[1,5] NOT B(x,x))` | 0.93 | 0.93 | 0.59 | 52 | 0.75 | 0.74 | 0.50 | 32 | 0.80 | yes | and with an interval that misses the current time point |
| frzrw-ev | base | `C(x) AND EVENTUALLY[0,5] NOT B(x,x)` | 0.28 | 0.27 | 0.02 | 13 | 0.19 | 0.19 | 0.02 | 31 | 0.71 | yes | into a future window |
| frzrw-untilr | base | `C(x) AND (C(x) UNTIL[0,5] NOT B(x,x))` | 0.28 | 0.28 | 0.03 | 13 | 0.20 | 0.20 | 0.03 | 31 | 0.70 | yes | into Until's right operand |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | 0.83 | 0.83 | 0.48 | 62 | 0.46 | 0.46 | 0.21 | 32 | 0.55 | yes | a rare guard outside a negated Since, whose left operand restricts the right one by NEXT |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | 0.76 | 0.76 | 0.39 | 20 | 0.39 | 0.38 | 0.12 | 32 | 0.51 | yes | and outside a disjunction |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | - | - | - | 0.46 | 0.46 | 0.21 | 55 | - | yes | a rare guard outside a Since with a large left operand: frozen |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | 1.87 | 1.86 | 1.54 | 86 | 0.43 | 0.42 | 0.20 | 32 | 0.23 | yes | an interval without 0: the left operand restricts the right one, without a guard |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | 1.35 | 1.33 | 1.01 | 15 | 0.38 | 0.38 | 0.15 | 32 | 0.28 | yes | and its future dual |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 3.32 | 3.31 | 3.14 | 142 | 0.22 | 0.22 | 0.10 | 32 | 0.07 | yes | below a past window, a frequent guard outside |
| rst-since1-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y))` | 2.45 | 2.44 | 2.10 | 147 | 0.49 | 0.49 | 0.24 | 32 | 0.20 | yes | and a rare guard outside |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 2.40 | 2.40 | 2.23 | 126 | 0.21 | 0.21 | 0.09 | 31 | 0.09 | yes | an interval with 0: only distance 0 needs the frequent guard |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 2.20 | 2.18 | 1.84 | 155 | 0.40 | 0.40 | 0.15 | 32 | 0.18 | yes | and a rare guard outside |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 1.71 | 1.69 | 1.53 | 82 | 0.33 | 0.33 | 0.21 | 34 | 0.20 | yes | a comparison as the right operand |
| rst-since0-d | base | `D(x,x,y) AND ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] x > 100)` | 0.63 | 0.63 | 0.28 | 25 | 0.43 | 0.43 | 0.18 | 32 | 0.69 | yes | and directly under a rare guard, where the split gains nothing |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 2.41 | 2.41 | 2.24 | 138 | 0.23 | 0.23 | 0.11 | 32 | 0.10 | yes | rst-since0-o with Until |
| inf-since | base | `A(x,y) SINCE[0,*) B(x,y)` | 0.47 | 0.47 | 0.15 | 46 | 0.42 | 0.41 | 0.18 | 62 | 0.88 | yes | unbounded Since |
| inf-sincelb | base | `A(x,y) SINCE[5,*) B(x,y)` | 0.44 | 0.44 | 0.12 | 47 | 0.39 | 0.39 | 0.17 | 61 | 0.89 | yes | with a lower bound |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | 1.44 | 1.43 | 1.18 | 81 | 1.21 | 1.21 | 1.04 | 81 | 0.84 | yes | with a negated left operand |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.33 | 0.33 | 0.01 | 13 | 0.24 | 0.24 | 0.01 | 31 | 0.72 | yes | Prev with an unbounded interval |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | 1.14 | 1.14 | 0.91 | 86 | 0.98 | 0.98 | 0.82 | 95 | 0.86 | yes | an aggregation over the whole past |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 0.41 | 0.41 | 0.07 | 13 | 0.31 | 0.31 | 0.07 | 32 | 0.76 | yes | an implication under a guard |
| der-forall | base | `C(x) AND FORALL y. (A(x,y) IMPLIES y < 150)` | 0.33 | 0.32 | 0.07 | 13 | 0.23 | 0.23 | 0.06 | 31 | 0.72 | yes | a universal quantifier: an anti-join with a filter |
| der-true | base | `A(x,y) AND TRUE` | 0.27 | 0.27 | 0.03 | 13 | 0.19 | 0.19 | 0.03 | 31 | 0.73 | yes | a trivially true conjunct |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.35 | 0.34 | 0.02 | 13 | 0.26 | 0.25 | 0.03 | 31 | 0.74 | yes | a trivially false disjunct |
| der-guardhist | base | `C(x) AND HISTORICALLY[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.59 | 0.59 | 0.25 | 14 | 0.46 | 0.46 | 0.22 | 32 | 0.78 | yes | a guarded past Always |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.60 | 0.59 | 0.26 | 14 | 0.48 | 0.48 | 0.23 | 32 | 0.80 | yes | a guarded future Always |
| term-mul | base | `A(x,y) AND z = x * y` | 0.32 | 0.31 | 0.08 | 13 | 0.22 | 0.22 | 0.06 | 31 | 0.71 | yes | multiplication |
| term-mod | base | `A(x,y) AND z = x MOD 7` | 0.31 | 0.31 | 0.08 | 13 | 0.23 | 0.22 | 0.07 | 31 | 0.72 | yes | remainder |
| term-div | base | `A(x,y) AND z = x / 3` | 0.31 | 0.31 | 0.08 | 13 | 0.22 | 0.22 | 0.06 | 31 | 0.71 | yes | division |
| term-neg | base | `A(x,y) AND z = -x` | 0.31 | 0.31 | 0.08 | 13 | 0.23 | 0.23 | 0.07 | 31 | 0.73 | yes | negation |
| term-i2f | base | `A(x,y) AND z = i2f(x)` | 0.40 | 0.40 | 0.16 | 13 | 0.32 | 0.32 | 0.16 | 31 | 0.80 | yes | to a float |
| term-f2i | base | `A(x,y) AND z = f2i(i2f(x) + 0.5)` | 0.31 | 0.31 | 0.08 | 13 | 0.23 | 0.23 | 0.07 | 31 | 0.73 | yes | float arithmetic and back |
| term-modfilt | base | `A(x,y) AND x MOD 10 = 0` | 0.25 | 0.25 | 0.02 | 13 | 0.17 | 0.17 | 0.01 | 30 | 0.68 | yes | a constraint over a term |
| term-chain | base | `A(x,y) AND z = x + y AND w = z * 2 AND w < 300` | 0.36 | 0.36 | 0.13 | 13 | 0.26 | 0.26 | 0.10 | 31 | 0.71 | yes | assignments feeding assignments and a filter |
| term-tp | base | `A(x,y) AND tp(i)` | 0.32 | 0.32 | 0.08 | 13 | 0.23 | 0.23 | 0.07 | 31 | 0.73 | yes | the time point as a column |
| term-ts | base | `A(x,y) AND ts(t) AND t MOD 10 = 0` | 0.30 | 0.29 | 0.06 | 13 | 0.21 | 0.21 | 0.05 | 31 | 0.71 | yes | the timestamp as a column, filtered |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | 1.62 | 1.62 | 1.38 | 15 | 1.48 | 1.48 | 1.32 | 33 | 0.91 | yes | AVG over a past window |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | 2.37 | 2.36 | 2.13 | 17 | 2.07 | 2.07 | 1.91 | 36 | 0.87 | yes | MED over a wide one |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 0.69 | 0.69 | 0.37 | 14 | 0.56 | 0.56 | 0.33 | 33 | 0.81 | yes | over a Since |
| agg-until | base | `r <- SUM y; x (B(x,y) UNTIL[0,5] A(x,y))` | 0.69 | 0.69 | 0.36 | 14 | 0.52 | 0.52 | 0.30 | 32 | 0.76 | yes | over an Until |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | 1.77 | 1.77 | 1.54 | 15 | 1.61 | 1.61 | 1.45 | 34 | 0.91 | yes | AVG over a future window |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | 1.29 | 1.29 | 1.05 | 15 | 1.10 | 1.10 | 0.94 | 34 | 0.85 | yes | MIN over a future window |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | 0.84 | 0.84 | 0.60 | 14 | 0.69 | 0.69 | 0.53 | 33 | 0.82 | yes | an aggregation of an aggregation |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | 0.48 | 0.48 | 0.25 | 14 | 0.37 | 0.37 | 0.21 | 33 | 0.76 | yes | over a projected window |
| agg-empty | base | `r <- CNT y ONCE[0,5] (A(x,y) AND x < 0)` | 0.24 | 0.24 | 0.01 | 13 | 0.17 | 0.17 | 0.01 | 31 | 0.69 | yes | over an always empty table: the default value |
| agg-float | base | `r <- SUM z; x (A(x,y) AND z = i2f(y))` | 0.64 | 0.63 | 0.40 | 14 | 0.44 | 0.43 | 0.28 | 32 | 0.68 | yes | a sum of floats |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | 0.38 | 0.38 | 0.06 | 14 | 0.28 | 0.28 | 0.05 | 32 | 0.73 | yes | Trigger |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | 0.42 | 0.42 | 0.10 | 14 | 0.31 | 0.31 | 0.08 | 32 | 0.74 | yes | with a negated left operand |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | 0.40 | 0.40 | 0.15 | 34 | 0.32 | 0.31 | 0.14 | 50 | 0.78 | yes | over the unbounded past |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | 0.35 | 0.35 | 0.03 | 14 | 0.25 | 0.25 | 0.03 | 32 | 0.72 | yes | Release |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | 0.46 | 0.46 | 0.13 | 14 | 0.34 | 0.34 | 0.11 | 32 | 0.74 | yes | with a negated left operand |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | 0.28 | 0.28 | 0.03 | 13 | 0.21 | 0.21 | 0.04 | 31 | 0.73 | yes | recursion through the past: reachability along A |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | 0.29 | 0.29 | 0.03 | 13 | 0.20 | 0.20 | 0.03 | 31 | 0.70 | yes | with a bounded step |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | 0.44 | 0.44 | 0.19 | 14 | 0.36 | 0.36 | 0.19 | 32 | 0.81 | yes | through a window |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.41 | 0.40 | 0.15 | 13 | 0.32 | 0.32 | 0.15 | 32 | 0.79 | yes | a state kept until B resets it |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | 2.46 | 2.45 | 2.39 | 26 | 1.91 | 1.90 | 1.85 | 44 | 0.78 | yes | a binary state; on a short log, its cost grows faster than the log |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | 0.33 | 0.33 | 0.10 | 13 | 0.23 | 0.23 | 0.09 | 31 | 0.71 | yes | unguarded past Always |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | 0.17 | 0.17 | 0.01 | 13 | 0.10 | 0.10 | 0.00 | 30 | 0.59 | yes | over a wider window |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | 0.33 | 0.33 | 0.11 | 13 | 0.24 | 0.24 | 0.09 | 32 | 0.73 | yes | unguarded future Always |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | 0.44 | 0.44 | 0.18 | 13 | 0.30 | 0.30 | 0.13 | 32 | 0.68 | yes | an equivalence |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | 0.27 | 0.27 | 0.02 | 13 | 0.19 | 0.19 | 0.02 | 31 | 0.70 | yes | the rewriter's freeze into a trigger |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | 0.29 | 0.28 | 0.03 | 13 | 0.20 | 0.20 | 0.03 | 31 | 0.70 | yes | and into a release |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 0.27 | 0.27 | 0.22 | 17 | 0.21 | 0.21 | 0.17 | 34 | 0.78 | yes | unary guard, bounded window of about 2000 A tuples |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | 0.17 | 0.17 | 0.12 | 31 | 0.12 | 0.12 | 0.08 | 45 | 0.71 | yes | unary guard, unbounded window |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 0.20 | 0.19 | 0.14 | 34 | 0.15 | 0.15 | 0.11 | 47 | 0.79 | yes | the guard shares the window's second column |
| probe-once-eq | miss | `A(x,y) AND ONCE A(x,y)` | 0.15 | 0.15 | 0.11 | 27 | 0.12 | 0.12 | 0.08 | 42 | 0.77 | yes | control: the guard binds all of the window's columns |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.20 | 0.20 | 0.14 | 37 | 0.16 | 0.16 | 0.11 | 48 | 0.81 | yes | unary guard, unbounded SINCE |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.28 | 0.28 | 0.23 | 17 | 0.22 | 0.22 | 0.18 | 35 | 0.77 | yes | unary guard, bounded future window |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | 0.16 | 0.16 | 0.12 | 31 | 0.11 | 0.11 | 0.08 | 45 | 0.70 | yes | the window bound by LET |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 32 | - | yes | linear transitive closure, a chain of 100 edges: 100 rounds, 5050 pairs |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.07 | 0.07 | 0.06 | 38 | - | yes | 200 edges |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.28 | 0.28 | 0.27 | 77 | - | yes | 400 edges, 80200 pairs |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.04 | 34 | - | yes | a random graph, 300 edges over 200 nodes |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.23 | 0.23 | 0.22 | 57 | - | yes | the left-recursive mirror, also linear |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 33 | - | yes | on the random graph |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 32 | - | yes | the closure by squaring, which the preparation evaluates as the linear closure |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.04 | 33 | - | yes | on the random graph |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.29 | 0.29 | 0.28 | 77 | - | yes | 400 edges |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 32 | - | yes | both orders swapped |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.92 | 0.92 | 0.83 | 124 | - | yes | a chain of 100 edges beside 100 000 disjoint ones: the linear closure's 100 rounds each scan the large base relation |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error | - | - | - | 1.93 | 1.93 | 1.92 | 223 | - | yes | control: not a composition, stays naive |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error | - | - | - | 1.33 | 1.31 | 1.30 | 263 | - | yes | control: three factors, stays naive |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.27 | 0.27 | 0.26 | 74 | - | yes | a constant query: the whole closure is computed, then filtered |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 33 | - | yes | on the random graph |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.01 | 0.01 | 0.00 | 23 | - | yes | control: 3 edges per time point, the closure of each time point's own edges |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error | - | - | - | 0.61 | 0.60 | 0.60 | 49 | - | yes | reachability over all edges so far (600 by the end, over 600 nodes), recomputed at every time point |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error | - | - | - | 0.60 | 0.60 | 0.59 | 44 | - | yes | the same by squaring |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 32 | - | yes | single-source reachability on a chain of 4000 edges: 4000 rounds, each a one-tuple delta against the edge relation |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 32 | - | yes | the mirror: the edge relation is the first operand of the join |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error | - | - | - | 0.21 | 0.21 | 0.20 | 33 | - | yes | single-source reachability over a chain that grows by one edge per time point: the window is joined in every round |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error | - | - | - | 0.20 | 0.20 | 0.20 | 34 | - | yes | the same with the window bound by an outer LET |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | 3.00 | 2.99 | 2.75 | 17 | 1.12 | 1.12 | 0.96 | 33 | 0.37 | yes | the filter runs on each new A table, not on the window at every time point |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | 1.37 | 1.37 | 1.13 | 15 | 1.11 | 1.11 | 0.95 | 33 | 0.81 | yes | control: the comparison written inside by hand |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | 0.94 | 0.94 | 0.62 | 17 | 0.48 | 0.48 | 0.26 | 33 | 0.51 | yes | in a multiway conjunction |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 0.51 | 0.51 | 0.25 | 14 | 0.31 | 0.31 | 0.14 | 32 | 0.61 | yes | a unary left operand, a constant bound |
| cstr-until20 | base | `(C(x) UNTIL[0,20] A(x,y)) AND y < x` | 0.46 | 0.46 | 0.20 | 14 | 0.26 | 0.26 | 0.09 | 32 | 0.57 | yes | the future: filtered before it enters the Until's tables |
| cstr-burst-u5 | burst | `(A(x,y) UNTIL[0,5] B(x,y)) AND x < y` | 0.53 | 0.53 | 0.20 | 20 | 0.36 | 0.36 | 0.13 | 36 | 0.69 | yes | Until over many time points per timestamp |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.48 | 1.48 | 1.24 | 17 | 0.18 | 0.18 | 0.02 | 31 | 0.12 | yes | the constant instantiates A: the window holds only A(5,y) |
| ceq-once50-in | base | `ONCE[0,50] (A(x,y) AND x = 5)` | 0.26 | 0.26 | 0.02 | 13 | 0.17 | 0.17 | 0.01 | 31 | 0.67 | yes | control: the equality written inside by hand |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 0.45 | 0.45 | 0.28 | 14 | 0.12 | 0.12 | 0.01 | 30 | 0.26 | yes | two equalities instantiate one predicate |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 0.50 | 0.49 | 0.23 | 14 | 0.18 | 0.18 | 0.01 | 31 | 0.36 | yes | into the right operand of a Since |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 0.58 | 0.58 | 0.35 | 14 | 0.17 | 0.17 | 0.01 | 31 | 0.29 | yes | the future: instantiated before it enters the window |
| ceq-join | base | `A(x,y) AND B(y,z) AND x = 5` | 0.39 | 0.39 | 0.07 | 13 | 0.23 | 0.22 | -0.00 | 31 | 0.57 | yes | in a multiway conjunction, into the predicate binding x |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.75 | 1.75 | 1.51 | 17 | 0.18 | 0.18 | 0.02 | 31 | 0.10 | yes | an equality of two variables filters like x < y |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.19 | 1.18 | 1.16 | 25 | 0.07 | 0.07 | 0.05 | 39 | 0.06 | yes | the window itself: 10 of its 10000 tuples change per time point, 2 events probe it |
| state-flat-f | fast | `(ONCE[0,4] A(x,y)) AND B(y,z)` | 0.55 | 0.55 | 0.37 | 17 | 0.44 | 0.44 | 0.31 | 37 | 0.81 | yes | a fifth of 1500 tuples changes, 300 events probe |
| state-flat-m | mid | `(ONCE[0,39] A(x,y)) AND B(y,z)` | 0.49 | 0.48 | 0.44 | 20 | 0.34 | 0.34 | 0.30 | 38 | 0.71 | yes | in between: 100 of 4000 tuples change, 5 events probe |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 2.14 | 2.12 | 2.10 | 25 | 0.09 | 0.09 | 0.07 | 44 | 0.04 | yes | a LET whose two uses probe different columns |
| state-fraud-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.67 | 0.66 | 0.49 | 18 | 0.54 | 0.54 | 0.40 | 37 | 0.80 | yes | the same, changing fast |
| state-fraud-m | mid | `LET r(x,y) = ONCE[0,39] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.73 | 0.72 | 0.68 | 20 | 0.48 | 0.48 | 0.44 | 38 | 0.66 | yes | the same, in between |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | 1.10 | 1.10 | 1.08 | 37 | 0.10 | 0.10 | 0.08 | 48 | 0.09 | yes | a future window |
| state-since | slow | `((NOT C(x)) SINCE[0,1000] A(x,y)) AND B(y,z)` | 1.20 | 1.19 | 1.17 | 29 | 0.09 | 0.09 | 0.07 | 43 | 0.08 | yes | a window with removals by the left operand |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | 1.23 | 1.21 | 1.19 | 25 | 0.08 | 0.08 | 0.06 | 39 | 0.07 | yes | a union of the window with a few events |
| state-or-f | fast | `((ONCE[0,4] A(x,y)) OR A(y,x)) AND B(y,z)` | 0.64 | 0.64 | 0.46 | 18 | 0.53 | 0.53 | 0.40 | 37 | 0.83 | yes | the same, changing fast |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.17 | 1.17 | 1.15 | 25 | 0.07 | 0.07 | 0.05 | 39 | 0.06 | yes | the window of the previous time point |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.99 | 1.99 | 1.97 | 26 | 0.08 | 0.08 | 0.06 | 41 | 0.04 | yes | a comparison between the LET and the join |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | 1.08 | 1.07 | 1.05 | 25 | 0.07 | 0.07 | 0.05 | 40 | 0.07 | yes | a LET that permutes the window's columns |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 2.10 | 2.08 | 2.07 | 19 | 0.12 | 0.12 | 0.10 | 40 | 0.06 | yes | a use that permutes the LET's parameters: the bound variable is the first column |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 0.74 | 0.74 | 0.56 | 18 | 0.59 | 0.59 | 0.45 | 37 | 0.80 | yes | the same, changing fast |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | 1.57 | 1.56 | 1.54 | 17 | 0.14 | 0.14 | 0.12 | 40 | 0.09 | yes | uses in both orders |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.76 | 2.74 | 2.72 | 31 | 0.09 | 0.09 | 0.07 | 41 | 0.03 | yes | an anti-join that removes few tuples, in the LET's body |
| state-neg-f | fast | `LET r(x,y) = (ONCE[0,4] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 0.64 | 0.64 | 0.46 | 19 | 0.53 | 0.53 | 0.40 | 37 | 0.82 | yes | the same, changing fast |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 3.01 | 2.99 | 2.97 | 30 | 0.09 | 0.09 | 0.07 | 42 | 0.03 | yes | an anti-join with a small window |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | 1.18 | 1.17 | 1.15 | 24 | 0.08 | 0.08 | 0.05 | 39 | 0.07 | yes | the anti-join in the same conjunction as the join |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | 1.60 | 1.60 | 1.58 | 28 | 0.57 | 0.56 | 0.54 | 45 | 0.36 | yes | nested joins: two large windows in the LET's body |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | 1.62 | 1.61 | 1.59 | 18 | 0.77 | 0.76 | 0.74 | 39 | 0.47 | yes | two large windows joined: both sides are the result's size |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | 0.98 | 0.97 | 0.85 | 19 | 0.84 | 0.83 | 0.74 | 39 | 0.86 | yes | the same, changing fast |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 3.62 | 3.60 | 3.58 | 21 | 0.17 | 0.17 | 0.15 | 43 | 0.05 | yes | two large windows and a few events |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | 0.75 | 0.74 | 0.72 | 18 | 0.44 | 0.44 | 0.42 | 40 | 0.59 | yes | a triangle over windows: the closing step probes two of them |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.93 | 2.87 | 2.85 | 32 | 0.08 | 0.08 | 0.06 | 39 | 0.03 | yes | a state kept by a recursive definition |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | 2.78 | 2.76 | 2.71 | 63 | 0.22 | 0.22 | 0.18 | 53 | 0.08 | yes | the same with 100 insertions per time point |
| state-alt | alt | `(ONCE[0,49] A(x,y)) AND B(y,z)` | 1.22 | 1.20 | 1.11 | 30 | 0.94 | 0.94 | 0.87 | 48 | 0.77 | yes | 400 tuples enter at every second time point, none at the others |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.54 | 0.54 | 0.45 | 29 | 0.47 | 0.46 | 0.39 | 48 | 0.86 | yes | the same with two uses and no event that probes them: an index is a pure loss |
| state-jitter | jitter | `LET r(x,y) = ONCE[0,33] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.71 | 0.70 | 0.63 | 15 | 0.45 | 0.44 | 0.39 | 34 | 0.63 | yes | the change varies around the rate at which an index pays |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | 0.98 | 0.98 | 0.68 | 116 | 0.69 | 0.69 | 0.46 | 115 | 0.70 | yes | 300 tuples per time point that are nearly all in the window already |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | 0.86 | 0.85 | 0.56 | 103 | 0.60 | 0.60 | 0.39 | 112 | 0.71 | yes | the same, selected by an event |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.14 | 3.14 | 3.12 | 19 | 0.13 | 0.13 | 0.11 | 41 | 0.04 | yes | the first column of a window: 10 of 3000 tuples change |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.14 | 3.13 | 3.11 | 19 | 0.13 | 0.13 | 0.11 | 41 | 0.04 | yes | the same, negated |
| state-notex-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 0.83 | 0.83 | 0.65 | 18 | 0.71 | 0.70 | 0.57 | 38 | 0.85 | yes | the same, changing fast |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.79 | 2.76 | 2.74 | 18 | 0.14 | 0.14 | 0.12 | 41 | 0.05 | yes | the first column of the tuples that satisfy a comparison: a derived table of a derived table |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 2.01 | 2.01 | 1.99 | 20 | 0.12 | 0.12 | 0.10 | 41 | 0.06 | yes | an assignment between the LET and the join |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 3.30 | 3.25 | 3.23 | 28 | 0.13 | 0.13 | 0.11 | 45 | 0.04 | yes | the union of two large windows, which the joins only look into |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | 3.66 | 3.66 | 3.64 | 33 | 0.13 | 0.13 | 0.11 | 46 | 0.04 | yes | the same for the anti-join of two large windows |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | 2.87 | 2.83 | 2.81 | 19 | 0.14 | 0.14 | 0.12 | 42 | 0.05 | yes | nested LETs with unions of large selections |
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | 3.61 | 3.61 | 3.59 | 18 | 0.19 | 0.19 | 0.17 | 39 | 0.05 | yes | the union of two windows that an aggregation reads as a whole and a join looks into |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | - | - | - | 0.11 | 0.11 | 0.09 | 46 | - | yes | derived tables and no event that probes them |
| agg-cntlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- CNT y; x q(x,y)) AND B(x,z)` | timeout | - | - | - | 0.20 | 0.20 | 0.18 | 51 | - | yes | a window with a name, so that the aggregation is not part of it: 10 of its 10000 tuples change per time point, 2 events look the groups up |
| agg-cntonce | slow | `(r <- CNT y; x ONCE[0,1000] A(x,y)) AND B(x,z)` | 3.83 | 3.83 | 3.81 | 30 | 3.51 | 3.51 | 3.49 | 58 | 0.92 | yes | the same window without a name: the aggregation is computed with the window |
| agg-cntand | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | timeout | - | - | - | 0.32 | 0.32 | 0.29 | 49 | - | yes | an anti-join that removes few tuples |
| agg-antimany | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT (EXISTS x. ONCE[0,300] A(x,y)))) AND B(x,z)` | timeout | - | - | - | 0.48 | 0.48 | 0.45 | 54 | - | yes | an anti-join that removes many tuples |
| agg-cntor | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND B(x,z)` | 2.40 | 2.39 | 2.37 | 18 | 0.11 | 0.11 | 0.08 | 38 | 0.04 | yes | a union of two windows |
| agg-medlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- MED y; x q(x,y)) AND B(x,z)` | timeout | - | - | - | 0.24 | 0.24 | 0.22 | 54 | - | yes | an aggregation that needs the sorted values |
| agg-three | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN ((r <- SUM y; x q(x,y)) AND B(x,z)) OR ((r <- CNT y; x q(x,y)) AND B(x,z)) OR ((r <- MAX y; x q(x,y)) AND B(x,z))` | timeout | - | - | - | 0.45 | 0.45 | 0.43 | 65 | - | yes | three aggregations of one window |
| agg-few | fewb | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | 1.84 | 1.84 | 1.82 | 25 | 0.28 | 0.28 | 0.26 | 40 | 0.15 | yes | few big groups: a look-up in the anti-join would read a quarter of the window |
| agg-few-many | fewb | `(r <- CNT y; x ((ONCE[0,500] A(x,y)) AND NOT ONCE[0,500] C(y))) AND ONCE[0,50] B(x,z)` | 2.15 | 2.14 | 2.12 | 22 | 0.24 | 0.24 | 0.22 | 42 | 0.11 | yes | the same with 100 tuples that look the groups up |
| agg-few-big | fewb | `(r <- CNT y; x ((ONCE[0,500] A(x,y)) AND NOT ONCE[0,500] A(y,x))) AND ONCE[0,50] B(x,z)` | 1.27 | 1.26 | 1.24 | 24 | 1.21 | 1.21 | 1.19 | 44 | 0.96 | yes | the same where the anti-join has a large right operand |
| agg-big | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND ONCE[0,300] A(x,z)` | timeout | - | - | - | 4.26 | 4.25 | 4.23 | 49 | - | yes | a large table that looks up nearly every group: the aggregation is computed as a whole |
| agg-uses | fewb | `LET q(x,r) = (r <- MAX y; x ((ONCE[0,300] A(x,y)) OR (ONCE[0,300] B(x,y)))) IN (EXISTS z. q(x,r) AND A(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,5] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,6] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,7] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,8] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,9] B(x,z))` | 1.26 | 1.26 | 1.24 | 18 | 1.09 | 1.09 | 1.07 | 40 | 0.87 | yes | six uses that look up all of the few groups: computed once |
| agg-tests | slow | `LET q(x,r) = (r <- MAX y; x ((ONCE[0,100] A(x,y)) OR (ONCE[0,100] B(x,y)))) IN (A(x,r) AND NOT q(x,r)) OR (B(x,r) AND NOT q(x,r)) OR (A(r,x) AND NOT q(x,r)) OR (B(r,x) AND NOT q(x,r)) OR ((ONCE[0,3] A(r,x)) AND NOT q(x,r)) OR ((ONCE[0,4] A(r,x)) AND NOT q(x,r))` | 1.34 | 1.34 | 1.32 | 16 | 1.23 | 1.23 | 1.21 | 37 | 0.92 | yes | six uses that test for tuples with all columns: computed once |
| agg-avguses | slow | `LET q(x,y) = ONCE[0,100] (EXISTS u. A(x,u) AND y = i2f(u)) IN LET s(r,x) = (r <- AVG y; x q(x,y)) IN ((s(r,x) AND B(x,z)) OR (s(r,z) AND B(x,z))) OR (s(r,x) AND C(x) AND z = x)` | 3.53 | 3.47 | 3.45 | 17 | 0.20 | 0.20 | 0.18 | 37 | 0.06 | yes | floats, whose average is computed anew for each group that changes |
| agg-fastlet | fast | `LET r(x,y) = ONCE[0,2] A(x,y) IN c <- MAX y; x r(x,y)` | 0.67 | 0.67 | 0.55 | 16 | 0.57 | 0.57 | 0.49 | 35 | 0.85 | yes | a named window that exchanges its tuples in three time points: the aggregation is not kept |
| agg-fastor | fast | `c <- MAX y; x ((ONCE[0,10] A(x,y)) OR (ONCE[0,10] B(x,y)))` | 3.96 | 3.94 | 3.77 | 28 | 3.67 | 3.67 | 3.53 | 56 | 0.93 | yes | a union of two such windows of eleven time points, read as a whole |
