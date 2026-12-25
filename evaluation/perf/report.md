# Performance suite: verimon/old vs verimon vs verimon/main

395 formulas, 38 families; one interleaved run of 3 repetitions (best of), and 15 further repetitions of 14 formulas, timeout 5 s per run, one worker. The versions `verimon/prev` and `verimon/ix` ran interleaved with `verimon` in a second run; their comparisons are the last two parts.

## Floors and net times

A formula's floor is the CPU time of a formula that reads the same log and the events of the same predicates and outputs nothing; net = CPU time - floor is what its operators cost (net times below 0.05 s are mostly noise).

| floor | formula | verimon/old CPU s | verimon CPU s | verimon/main CPU s | formulas |
|---|---|---|---|---|---|
| floor~altidle~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.087 | 0.078 | 0.080 | 1 |
| floor~altidle~none | `FALSE` | 0.034 | 0.025 | 0.026 | 0 |
| floor~alt~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.089 | 0.081 | 0.083 | 1 |
| floor~alt~none | `FALSE` | 0.034 | 0.026 | 0.027 | 0 |
| floor~base~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.240 | 0.189 | 0.190 | 60 |
| floor~base~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.335 | 0.274 | 0.286 | 79 |
| floor~base~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.354 | 0.289 | 0.301 | 35 |
| floor~base~A+B+C+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.370 | 0.314 | 0.324 | 1 |
| floor~base~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.353 | 0.293 | 0.304 | 6 |
| floor~base~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.265 | 0.205 | 0.210 | 26 |
| floor~base~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.273 | 0.211 | 0.220 | 3 |
| floor~base~B | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.244 | 0.183 | 0.191 | 1 |
| floor~base~B+C | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.251 | 0.191 | 0.199 | 10 |
| floor~base~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.167 | 0.112 | 0.112 | 12 |
| floor~base~D | `(EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.184 | 0.129 | 0.128 | 10 |
| floor~base~none | `FALSE` | 0.145 | 0.095 | 0.094 | 0 |
| floor~burst~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.340 | 0.273 | 0.281 | 11 |
| floor~burst~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.344 | 0.274 | 0.286 | 2 |
| floor~burst~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.269 | 0.205 | 0.211 | 1 |
| floor~burst~none | `FALSE` | 0.152 | 0.098 | 0.099 | 0 |
| floor~chain100~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.007 | 0.007 | 5 |
| floor~chain100~none | `FALSE` | 0.004 | 0.006 | 0.006 | 0 |
| floor~chain200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.007 | 0.007 | 1 |
| floor~chain200~none | `FALSE` | 0.004 | 0.006 | 0.006 | 0 |
| floor~chain4000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.008 | 0.010 | 0.010 | 2 |
| floor~chain4000~none | `FALSE` | 0.005 | 0.006 | 0.006 | 0 |
| floor~chain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.006 | 0.006 | 4 |
| floor~chain400~none | `FALSE` | 0.004 | 0.006 | 0.006 | 0 |
| floor~dom1000~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.233 | 0.175 | 0.179 | 1 |
| floor~dom1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.334 | 0.267 | 0.278 | 3 |
| floor~dom1000~none | `FALSE` | 0.150 | 0.100 | 0.096 | 0 |
| floor~dom50~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.228 | 0.172 | 0.176 | 3 |
| floor~dom50~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.324 | 0.263 | 0.276 | 5 |
| floor~dom50~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.157 | 0.101 | 0.103 | 1 |
| floor~dom50~none | `FALSE` | 0.135 | 0.086 | 0.086 | 0 |
| floor~fast~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.118 | 0.093 | 0.096 | 1 |
| floor~fast~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.172 | 0.147 | 0.153 | 5 |
| floor~fast~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.178 | 0.152 | 0.159 | 1 |
| floor~fast~none | `FALSE` | 0.062 | 0.043 | 0.043 | 0 |
| floor~gchain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.005 | 0.007 | 0.007 | 2 |
| floor~gchain400~none | `FALSE` | 0.004 | 0.006 | 0.006 | 0 |
| floor~grow~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.007 | 0.008 | 3 |
| floor~grow~none | `FALSE` | 0.004 | 0.006 | 0.006 | 0 |
| floor~iso100k~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.134 | 0.123 | 0.127 | 1 |
| floor~iso100k~none | `FALSE` | 0.031 | 0.024 | 0.024 | 0 |
| floor~jitter~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.070 | 0.058 | 0.061 | 1 |
| floor~jitter~none | `FALSE` | 0.032 | 0.025 | 0.025 | 0 |
| floor~long~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.286 | 0.215 | 0.220 | 3 |
| floor~long~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.376 | 0.307 | 0.315 | 6 |
| floor~long~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.324 | 0.255 | 0.257 | 1 |
| floor~long~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.236 | 0.163 | 0.165 | 2 |
| floor~long~none | `FALSE` | 0.195 | 0.128 | 0.127 | 0 |
| floor~mid~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.047 | 0.041 | 0.042 | 2 |
| floor~mid~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.047 | 0.041 | 0.043 | 1 |
| floor~mid~none | `FALSE` | 0.022 | 0.019 | 0.018 | 0 |
| floor~miss~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.045 | 0.038 | 0.040 | 1 |
| floor~miss~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.059 | 0.050 | 0.052 | 1 |
| floor~miss~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.062 | 0.053 | 0.055 | 1 |
| floor~miss~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.047 | 0.038 | 0.041 | 4 |
| floor~miss~none | `FALSE` | 0.028 | 0.022 | 0.022 | 0 |
| floor~rand200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.007 | 4 |
| floor~rand200~none | `FALSE` | 0.004 | 0.006 | 0.006 | 0 |
| floor~rate10~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.071 | 0.059 | 0.059 | 1 |
| floor~rate10~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.095 | 0.081 | 0.085 | 2 |
| floor~rate10~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.103 | 0.091 | 0.091 | 1 |
| floor~rate10~none | `FALSE` | 0.047 | 0.035 | 0.035 | 0 |
| floor~rate20~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.177 | 0.143 | 0.147 | 4 |
| floor~rate20~none | `FALSE` | 0.086 | 0.057 | 0.056 | 0 |
| floor~rate80~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.477 | 0.365 | 0.375 | 1 |
| floor~rate80~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.665 | 0.538 | 0.566 | 2 |
| floor~rate80~none | `FALSE` | 0.292 | 0.186 | 0.185 | 0 |
| floor~satur~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.295 | 0.255 | 0.265 | 1 |
| floor~satur~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.295 | 0.254 | 0.266 | 1 |
| floor~satur~none | `FALSE` | 0.101 | 0.067 | 0.067 | 0 |
| floor~skew2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.030 | 0.031 | 0.032 | 1 |
| floor~skew2000~none | `FALSE` | 0.014 | 0.013 | 0.012 | 0 |
| floor~slow~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.017 | 0.018 | 0.017 | 1 |
| floor~slow~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.019 | 0.020 | 0.020 | 15 |
| floor~slow~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.020 | 0.019 | 0.020 | 6 |
| floor~slow~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.018 | 0.017 | 0.018 | 1 |
| floor~slow~none | `FALSE` | 0.011 | 0.012 | 0.012 | 0 |
| floor~tp1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.059 | 0.050 | 0.053 | 1 |
| floor~tp1000~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.068 | 0.058 | 0.065 | 1 |
| floor~tp1000~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.048 | 0.040 | 0.041 | 2 |
| floor~tp1000~none | `FALSE` | 0.029 | 0.022 | 0.023 | 0 |
| floor~tp250~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.020 | 0.021 | 0.022 | 2 |
| floor~tp250~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.015 | 0.015 | 0.015 | 4 |
| floor~tp250~none | `FALSE` | 0.011 | 0.011 | 0.011 | 0 |
| floor~tp500~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.032 | 0.031 | 0.031 | 1 |
| floor~tp500~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.035 | 0.031 | 0.032 | 3 |
| floor~tp500~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.027 | 0.024 | 0.025 | 18 |
| floor~tp500~none | `FALSE` | 0.017 | 0.015 | 0.015 | 0 |
| floor~uni2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.031 | 0.032 | 0.031 | 2 |
| floor~uni2000~none | `FALSE` | 0.014 | 0.013 | 0.013 | 0 |

verimon/old: the floor is a median 54% of a formula's CPU time; more than half on 192 of 365 formulas, more than 80% on 71; the net time is at least 0.05 s on 298.

verimon: the floor is a median 50% of a formula's CPU time; more than half on 198 of 395 formulas, more than 80% on 72; the net time is at least 0.05 s on 304.

verimon/main: the floor is a median 51% of a formula's CPU time; more than half on 199 of 394 formulas, more than 80% on 76; the net time is at least 0.05 s on 305.

verimon/verimon/old: geometric mean of the net CPU times 0.68 over the 285 formulas with a net time of at least 0.05 s for both (median 0.96); of the floors, 0.90.

verimon/main/verimon/old: geometric mean of the net CPU times 0.87 over the 287 formulas with a net time of at least 0.05 s for both (median 0.99); of the floors, 0.92.

## verimon against verimon/old

| | verimon/old | verimon |
|---|---|---|
| ok | 365 | 395 |
| timeout | 6 | 0 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 365 formulas both finish: geometric mean of verimon/verimon/old = **0.68**, median 0.86, 362 where verimon is faster, 119 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/old = **0.68**, median 0.86.
Peak RSS: geometric mean of verimon/verimon/old = **1.43**, median 1.59, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.80 | 0.72 | 0.86 | 0.81 | 1.65 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.85 | 0.82 | 0.86 | 0.85 | 1.63 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.44 | 0.10 | 0.93 | 0.44 | 1.18 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.84 | 0.77 | 0.86 | 0.84 | 1.66 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.78 | 0.74 | 0.84 | 0.79 | 1.61 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.83 | 0.81 | 0.86 | 0.84 | 1.64 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.79 | 0.67 | 0.84 | 0.79 | 1.64 | 0 | 0 | 0 |
| once | 16 | 16 | 0.89 | 0.73 | 1.00 | 0.89 | 1.42 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.87 | 0.85 | 0.88 | 0.87 | 1.60 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.94 | 0.92 | 0.95 | 0.94 | 1.58 | 0 | 0 | 0 |
| since | 13 | 13 | 0.90 | 0.84 | 0.98 | 0.90 | 1.46 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.92 | 0.74 | 0.99 | 0.91 | 1.47 | 0 | 0 | 0 |
| until | 6 | 6 | 0.89 | 0.86 | 0.97 | 0.89 | 1.52 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.92 | 0.82 | 1.01 | 0.92 | 1.39 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.85 | 0.42 | 0.98 | 0.85 | 1.57 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.83 | 0.76 | 0.86 | 0.83 | 1.65 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.88 | 0.70 | 0.96 | 0.88 | 1.54 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.92 | 0.89 | 0.94 | 0.91 | 1.62 | 0 | 0 | 0 |
| let | 4 | 4 | 0.84 | 0.82 | 0.86 | 0.84 | 1.64 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.81 | 0.74 | 0.89 | 0.81 | 1.59 | 0 | 0 | 0 |
| long | 12 | 12 | 0.90 | 0.75 | 0.97 | 0.90 | 1.43 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.90 | 0.83 | 0.99 | 0.90 | 1.52 | 0 | 0 | 0 |
| match | 11 | 11 | 0.81 | 0.68 | 0.88 | 0.81 | 1.60 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.87 | 0.85 | 0.91 | 0.87 | 1.49 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.11 | 0.08 | 0.19 | 0.11 | 1.33 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.90 | 0.45 | 1.00 | 0.90 | 1.53 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.76 | 0.55 | 0.94 | 0.76 | 1.14 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.19 | 0.07 | 0.73 | 0.19 | 0.28 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.88 | 0.82 | 0.93 | 0.88 | 1.20 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.83 | 0.78 | 0.89 | 0.83 | 1.63 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.82 | 0.77 | 0.86 | 0.82 | 1.60 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.90 | 0.75 | 0.95 | 0.89 | 1.60 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.80 | 0.65 | 0.86 | 0.80 | 1.58 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.93 | 0.87 | 0.98 | 0.93 | 1.30 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.65 | 0.41 | 0.89 | 0.64 | 1.43 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.31 | 0.11 | 0.75 | 0.31 | 1.47 | 0 | 0 | 0 |
| state | 38 | 37 | 0.22 | 0.03 | 1.04 | 0.22 | 1.35 | 1 | 0 | 0 |

### Where verimon is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.50 | 0.52 | 1.04 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.58 | 1.60 | 1.01 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.69 | 1.69 | 1.00 |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.04 | 0.04 | 1.00 |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 0.86 | 0.85 | 0.99 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 0.99 |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.19 | 0.19 | 0.99 |
| state-notex-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 0.82 | 0.81 | 0.99 |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | 1.91 | 1.89 | 0.99 |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 1.15 | 1.13 | 0.99 |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 0.89 | 0.88 | 0.98 |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.84 | 1.81 | 0.98 |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.95 | 0.93 | 0.98 |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 0.93 | 0.91 | 0.98 |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.03 | 0.03 | 0.98 |

### Where verimon is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.77 | 0.09 | 0.03 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.73 | 0.13 | 0.05 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.97 | 0.10 | 0.05 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.11 | 0.17 | 0.05 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.09 | 0.17 | 0.05 |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 2.10 | 0.12 | 0.06 |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 3.60 | 0.21 | 0.06 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 3.01 | 0.18 | 0.06 |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.72 | 0.17 | 0.06 |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 3.28 | 0.22 | 0.07 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.27 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.45 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.63 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.91 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.95 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.29 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.55 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.08 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.34 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.26 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.33 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.97 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 2.40 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.64 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.33 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.65 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.67 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.21 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.20 s |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.14 s |

## verimon/main against verimon/old

| | verimon/old | verimon/main |
|---|---|---|
| ok | 365 | 394 |
| timeout | 6 | 1 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 365 formulas both finish: geometric mean of verimon/main/verimon/old = **0.83**, median 0.90, 327 where verimon/main is faster, 180 within 10%, 0 where verimon/main is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/main/verimon/old = **0.83**, median 0.90.
Peak RSS: geometric mean of verimon/main/verimon/old = **1.40**, median 1.53, 0 formulas where verimon/main needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/main/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon/main timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.84 | 0.73 | 0.88 | 0.84 | 1.58 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.88 | 0.86 | 0.89 | 0.88 | 1.56 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.98 | 0.87 | 1.08 | 0.98 | 1.40 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.86 | 0.80 | 0.91 | 0.86 | 1.58 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.81 | 0.76 | 0.88 | 0.81 | 1.55 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.85 | 0.79 | 0.88 | 0.86 | 1.58 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.81 | 0.68 | 0.88 | 0.81 | 1.58 | 0 | 0 | 0 |
| once | 16 | 16 | 0.92 | 0.72 | 1.00 | 0.92 | 1.38 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.89 | 0.87 | 0.90 | 0.88 | 1.54 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.96 | 0.93 | 0.99 | 0.96 | 1.52 | 0 | 0 | 0 |
| since | 13 | 13 | 0.92 | 0.88 | 0.99 | 0.92 | 1.41 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.93 | 0.76 | 1.03 | 0.93 | 1.42 | 0 | 0 | 0 |
| until | 6 | 6 | 0.91 | 0.88 | 0.97 | 0.91 | 1.47 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.93 | 0.83 | 1.03 | 0.93 | 1.36 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.98 | 0.92 | 1.03 | 0.98 | 1.51 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.85 | 0.78 | 0.88 | 0.85 | 1.59 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.89 | 0.70 | 0.96 | 0.89 | 1.49 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.94 | 0.89 | 0.98 | 0.94 | 1.57 | 0 | 0 | 0 |
| let | 4 | 4 | 0.86 | 0.85 | 0.87 | 0.86 | 1.58 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.82 | 0.75 | 0.94 | 0.82 | 1.54 | 0 | 0 | 0 |
| long | 12 | 12 | 0.91 | 0.74 | 0.99 | 0.91 | 1.39 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.92 | 0.85 | 0.99 | 0.92 | 1.49 | 0 | 0 | 0 |
| match | 11 | 11 | 0.84 | 0.68 | 0.91 | 0.84 | 1.54 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.89 | 0.88 | 0.93 | 0.89 | 1.46 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.12 | 0.09 | 0.20 | 0.12 | 1.28 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.95 | 0.42 | 1.06 | 0.95 | 1.49 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.76 | 0.56 | 0.90 | 0.76 | 1.10 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.19 | 0.07 | 0.75 | 0.19 | 0.27 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.91 | 0.85 | 0.96 | 0.91 | 1.22 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.85 | 0.80 | 0.90 | 0.85 | 1.57 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.83 | 0.79 | 0.87 | 0.83 | 1.55 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.91 | 0.78 | 0.98 | 0.91 | 1.55 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.83 | 0.66 | 0.93 | 0.83 | 1.52 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.98 | 0.95 | 1.03 | 0.98 | 1.28 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.68 | 0.45 | 0.97 | 0.68 | 1.38 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.32 | 0.12 | 0.76 | 0.32 | 1.43 | 0 | 0 | 0 |
| state | 38 | 37 | 1.01 | 0.94 | 1.13 | 1.01 | 1.39 | 1 | 1 | 0 |

### Where verimon/main is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon/main s | ratio |
|---|---|---|---|---|---|
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.09 | 3.50 | 1.13 |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 1.99 | 2.26 | 1.13 |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.72 | 3.07 | 1.13 |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 2.06 | 2.30 | 1.12 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.11 | 3.41 | 1.10 |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.62 | 0.68 | 1.08 |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 1.28 | 1.37 | 1.07 |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.04 | 0.04 | 1.06 |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | 1.54 | 1.61 | 1.05 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 1.04 |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | 1.43 | 1.48 | 1.03 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.58 | 1.64 | 1.03 |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.28 | 0.29 | 1.03 |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 1.03 |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | 0.71 | 0.73 | 1.03 |

### Where verimon/main is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon/main s | ratio |
|---|---|---|---|---|---|
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 3.28 | 0.23 | 0.07 |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.42 | 0.38 | 0.09 |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.47 | 0.41 | 0.09 |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 2.39 | 0.23 | 0.10 |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 2.42 | 0.25 | 0.10 |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.74 | 0.20 | 0.12 |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.46 | 0.21 | 0.14 |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 1.67 | 0.32 | 0.19 |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.29 | 0.46 | 0.20 |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 2.17 | 0.46 | 0.21 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon/main |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.28 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.46 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.65 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.93 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.99 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.29 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.56 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.08 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.37 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.28 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.36 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.98 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 2.49 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.71 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.35 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.67 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.67 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.30 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.29 s |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | timeout |

## All formulas

Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.

| name | log | formula | verimon/old s | verimon/old CPU s | verimon/old net s | verimon/old MB | verimon s | verimon CPU s | verimon net s | verimon MB | verimon/main s | verimon/main CPU s | verimon/main net s | verimon/main MB | ratio | agree | why |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| join-both | base | `A(x,y) AND B(x,y)` | 0.33 | 0.33 | -0.01 | 13 | 0.27 | 0.27 | -0.01 | 22 | 0.28 | 0.28 | -0.01 | 21 | 0.81 | yes | equi-join on both columns: a set intersection |
| join-one | base | `A(x,y) AND B(y,z)` | 0.40 | 0.40 | 0.06 | 13 | 0.33 | 0.33 | 0.06 | 22 | 0.34 | 0.34 | 0.06 | 21 | 0.84 | yes | one shared column, the common case |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.38 | 0.38 | 0.04 | 13 | 0.31 | 0.31 | 0.04 | 22 | 0.32 | 0.32 | 0.03 | 21 | 0.82 | yes | both columns shared, permuted: the index must reorder |
| join-first | base | `A(x,y) AND B(z,x)` | 0.43 | 0.43 | 0.10 | 13 | 0.37 | 0.37 | 0.09 | 22 | 0.38 | 0.38 | 0.09 | 21 | 0.85 | yes | shared column in different positions |
| join-chain3 | base | `A(x,y) AND B(y,z) AND C(z)` | 0.41 | 0.41 | 0.06 | 13 | 0.30 | 0.30 | 0.01 | 22 | 0.36 | 0.36 | 0.05 | 21 | 0.73 | yes | a chain closed by a unary filter |
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | 0.43 | 0.43 | 0.09 | 13 | 0.37 | 0.36 | 0.09 | 22 | 0.37 | 0.37 | 0.09 | 21 | 0.86 | yes | four-way chain: the multi-way join |
| join-ternary | base | `A(x,y) AND D(y,z,w)` | 0.29 | 0.28 | 0.01 | 13 | 0.23 | 0.23 | 0.02 | 21 | 0.24 | 0.24 | 0.02 | 21 | 0.80 | yes | binary with ternary |
| join-self3 | base | `D(x,y,z) AND D(z,y,x)` | 0.19 | 0.19 | 0.01 | 13 | 0.14 | 0.14 | 0.01 | 20 | 0.14 | 0.14 | 0.01 | 20 | 0.72 | yes | ternary self-join, all columns permuted |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.35 | 0.34 | -0.01 | 13 | 0.29 | 0.29 | -0.00 | 22 | 0.29 | 0.29 | -0.01 | 21 | 0.82 | yes | intersection with unary filters on both columns |
| join-rate10 | rate10 | `A(x,y) AND B(y,z)` | 0.10 | 0.10 | 0.01 | 13 | 0.09 | 0.09 | 0.01 | 21 | 0.09 | 0.09 | 0.01 | 20 | 0.86 | yes | 10 events per predicate per time point |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 0.40 | 0.40 | 0.06 | 13 | 0.33 | 0.33 | 0.06 | 22 | 0.35 | 0.34 | 0.06 | 21 | 0.84 | yes | 40 (the base log) |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 0.84 | 0.84 | 0.17 | 14 | 0.72 | 0.72 | 0.18 | 22 | 0.75 | 0.75 | 0.18 | 21 | 0.86 | yes | 80: result size grows with the square of the rate |
| join-dom50 | dom50 | `A(x,y) AND B(y,z)` | 0.43 | 0.43 | 0.11 | 13 | 0.37 | 0.37 | 0.10 | 22 | 0.38 | 0.38 | 0.11 | 21 | 0.85 | yes | small domain: many matches per key |
| join-dom1000 | dom1000 | `A(x,y) AND B(y,z)` | 0.38 | 0.38 | 0.05 | 13 | 0.32 | 0.32 | 0.05 | 22 | 0.33 | 0.33 | 0.05 | 21 | 0.82 | yes | large domain: few matches, more distinct keys |
| tri-base | base | `A(x,y) AND B(y,z) AND A(z,x)` | 0.46 | 0.46 | 0.12 | 13 | 0.40 | 0.40 | 0.13 | 22 | 0.40 | 0.40 | 0.11 | 21 | 0.88 | yes | a triangle over 40 tuples per operand: almost no result |
| tri-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,x)` | 0.48 | 0.48 | 0.16 | 13 | 0.44 | 0.44 | 0.18 | 22 | 0.43 | 0.43 | 0.16 | 21 | 0.92 | yes | a small domain: more partial results |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 0.22 | 0.22 | 0.19 | 25 | 0.17 | 0.16 | 0.13 | 28 | 0.23 | 0.23 | 0.20 | 34 | 0.74 | yes | uniform: the pairwise join has five times the tuples of an operand |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 1.28 | 1.28 | 1.25 | 57 | 0.32 | 0.31 | 0.28 | 30 | 1.37 | 1.36 | 1.33 | 54 | 0.25 | yes | skewed: a few nodes with most of the edges make the pairwise join large |
| cyc4-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,x)` | 0.57 | 0.57 | 0.25 | 13 | 0.53 | 0.53 | 0.26 | 22 | 0.52 | 0.52 | 0.25 | 21 | 0.93 | yes | a cycle of four over small tables |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | 1.17 | 1.17 | 1.14 | 45 | 0.63 | 0.62 | 0.59 | 32 | 1.19 | 1.19 | 1.16 | 57 | 0.53 | yes | a cycle of four: two joins grow before the last operand closes it |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.62 | 0.62 | 0.56 | 15 | 0.06 | 0.06 | 0.00 | 21 | 0.68 | 0.68 | 0.61 | 22 | 0.10 | yes | the first two operands share no column: a cross product in the order of the formula |
| order-window | tp250 | `(ONCE[0,20] A(x,y)) AND (ONCE[0,20] B(y,z)) AND C(x)` | 0.57 | 0.57 | 0.55 | 17 | 0.12 | 0.11 | 0.09 | 24 | 0.57 | 0.57 | 0.55 | 25 | 0.20 | yes | two windows are joined before the small table that restricts them |
| andnot-both | base | `A(x,y) AND NOT B(x,y)` | 0.40 | 0.40 | 0.06 | 13 | 0.35 | 0.34 | 0.07 | 22 | 0.34 | 0.34 | 0.06 | 21 | 0.86 | yes | difference on both columns |
| andnot-one | base | `A(x,y) AND NOT C(x)` | 0.33 | 0.33 | 0.07 | 13 | 0.26 | 0.26 | 0.05 | 21 | 0.27 | 0.27 | 0.06 | 20 | 0.77 | yes | anti-join on one column |
| andnot-swap | base | `A(x,y) AND NOT B(y,x)` | 0.45 | 0.45 | 0.11 | 13 | 0.39 | 0.39 | 0.11 | 22 | 0.40 | 0.40 | 0.11 | 21 | 0.86 | yes | permuted |
| andnot-exists | base | `A(x,y) AND NOT (EXISTS z. B(x,z))` | 0.47 | 0.47 | 0.13 | 13 | 0.40 | 0.40 | 0.12 | 22 | 0.41 | 0.41 | 0.12 | 21 | 0.85 | yes | projection, then anti-join |
| andnot-wide | base | `D(x,y,z) AND NOT A(x,y)` | 0.29 | 0.29 | 0.02 | 13 | 0.24 | 0.23 | 0.02 | 21 | 0.24 | 0.24 | 0.02 | 20 | 0.80 | yes | ternary minus binary |
| andnot-chain | base | `A(x,y) AND B(y,z) AND NOT A(z,x)` | 0.48 | 0.48 | 0.14 | 13 | 0.41 | 0.41 | 0.14 | 22 | 0.43 | 0.42 | 0.14 | 21 | 0.86 | yes | anti-join after a join |
| andnot-dom50 | dom50 | `A(x,y) AND NOT B(x,y)` | 0.38 | 0.38 | 0.06 | 13 | 0.33 | 0.33 | 0.07 | 22 | 0.33 | 0.33 | 0.06 | 21 | 0.86 | yes | small domain: most tuples are removed |
| andnot-dom1000 | dom1000 | `A(x,y) AND NOT B(x,y)` | 0.39 | 0.39 | 0.05 | 13 | 0.33 | 0.32 | 0.06 | 22 | 0.34 | 0.33 | 0.05 | 21 | 0.84 | yes | large domain: almost nothing is removed |
| rel-lt | base | `A(x,y) AND x < y` | 0.28 | 0.27 | 0.03 | 13 | 0.21 | 0.21 | 0.02 | 21 | 0.21 | 0.21 | 0.02 | 20 | 0.74 | yes | a filter that keeps half |
| rel-eq | base | `A(x,y) AND x = y` | 0.24 | 0.24 | 0.00 | 13 | 0.18 | 0.18 | -0.01 | 21 | 0.19 | 0.19 | -0.00 | 20 | 0.76 | yes | a filter that keeps almost nothing |
| rel-const | base | `A(x,y) AND x < 20` | 0.25 | 0.25 | 0.01 | 13 | 0.19 | 0.19 | -0.00 | 21 | 0.20 | 0.19 | 0.00 | 20 | 0.76 | yes | constant bound |
| rel-notlt | base | `A(x,y) AND NOT x < y` | 0.27 | 0.27 | 0.03 | 13 | 0.21 | 0.21 | 0.02 | 21 | 0.22 | 0.22 | 0.03 | 20 | 0.77 | yes | negated constraint |
| rel-assign | base | `A(x,y) AND z = x + y` | 0.32 | 0.32 | 0.08 | 13 | 0.26 | 0.26 | 0.07 | 21 | 0.26 | 0.26 | 0.07 | 20 | 0.82 | yes | an assignment adds a column |
| rel-assign2 | base | `A(x,y) AND B(y,z) AND w = x + z` | 0.41 | 0.41 | 0.07 | 13 | 0.34 | 0.34 | 0.07 | 22 | 0.36 | 0.36 | 0.07 | 21 | 0.84 | yes | assignment after a join |
| rel-joinlt | base | `A(x,y) AND B(y,z) AND x < z` | 0.41 | 0.40 | 0.07 | 13 | 0.34 | 0.34 | 0.07 | 22 | 0.36 | 0.35 | 0.07 | 21 | 0.83 | yes | constraint across a join |
| rel-two | base | `A(x,y) AND x < y AND y < 100` | 0.30 | 0.30 | 0.06 | 13 | 0.22 | 0.22 | 0.03 | 21 | 0.23 | 0.23 | 0.04 | 20 | 0.74 | yes | two constraints |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.44 | 0.44 | 0.10 | 13 | 0.38 | 0.37 | 0.10 | 21 | 0.39 | 0.39 | 0.10 | 21 | 0.85 | yes | union |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.43 | 0.43 | 0.09 | 13 | 0.36 | 0.36 | 0.08 | 21 | 0.37 | 0.37 | 0.08 | 21 | 0.83 | yes | union of filtered operands |
| exists-one | base | `EXISTS y. A(x,y)` | 0.36 | 0.35 | 0.11 | 13 | 0.29 | 0.29 | 0.10 | 21 | 0.29 | 0.29 | 0.10 | 20 | 0.81 | yes | projection |
| exists-join | base | `(EXISTS x. A(x,y)) AND B(y,z)` | 0.41 | 0.40 | 0.07 | 13 | 0.34 | 0.34 | 0.07 | 22 | 0.35 | 0.35 | 0.07 | 21 | 0.84 | yes | projection feeding a join |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.42 | 0.42 | 0.06 | 13 | 0.36 | 0.36 | 0.07 | 22 | 0.36 | 0.36 | 0.06 | 21 | 0.86 | yes | quantifier over a join, guarded |
| exists-wide | base | `(EXISTS z. D(x,y,z)) AND NOT A(x,y)` | 0.34 | 0.32 | 0.05 | 13 | 0.28 | 0.26 | 0.05 | 21 | 0.27 | 0.27 | 0.05 | 21 | 0.82 | yes | projection of a ternary, then anti-join |
| prev-unary | base | `PREV[0,1] C(x)` | 0.19 | 0.19 | 0.02 | 13 | 0.14 | 0.13 | 0.02 | 20 | 0.13 | 0.13 | 0.02 | 19 | 0.72 | yes | one time point back |
| next-unary | base | `NEXT[0,1] C(x)` | 0.19 | 0.19 | 0.02 | 13 | 0.13 | 0.13 | 0.01 | 20 | 0.13 | 0.13 | 0.02 | 19 | 0.67 | yes | one time point ahead: a one-step buffer |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.36 | 0.36 | 0.02 | 13 | 0.29 | 0.29 | 0.02 | 22 | 0.32 | 0.32 | 0.03 | 21 | 0.81 | yes | joined with the previous table |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.36 | 0.36 | 0.02 | 13 | 0.30 | 0.30 | 0.03 | 22 | 0.31 | 0.31 | 0.03 | 21 | 0.84 | yes | joined with the next table |
| prev-first | base | `A(x,y) AND NOT PREV[0,1] A(x,y)` | 0.33 | 0.33 | 0.09 | 13 | 0.28 | 0.28 | 0.09 | 22 | 0.28 | 0.28 | 0.09 | 21 | 0.83 | yes | tuples new since the previous time point |
| prev-join3 | base | `A(x,y) AND PREV[0,1] (B(x,z) AND C(z))` | 0.40 | 0.40 | 0.05 | 13 | 0.33 | 0.33 | 0.04 | 22 | 0.34 | 0.34 | 0.04 | 21 | 0.82 | yes | Prev of a join |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.38 | 0.38 | 0.04 | 13 | 0.32 | 0.31 | 0.04 | 22 | 0.33 | 0.31 | 0.03 | 21 | 0.83 | yes | previous time point with the same timestamp |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.37 | 0.37 | 0.03 | 13 | 0.31 | 0.31 | 0.03 | 22 | 0.31 | 0.31 | 0.03 | 21 | 0.83 | yes | next time point with the same timestamp |
| once-raw0 | base | `ONCE[0,0] C(x)` | 0.22 | 0.22 | 0.05 | 13 | 0.16 | 0.15 | 0.04 | 20 | 0.16 | 0.15 | 0.04 | 20 | 0.73 | yes | the current time point only |
| once-raw5 | base | `ONCE[0,5] C(x)` | 0.26 | 0.26 | 0.09 | 13 | 0.19 | 0.19 | 0.08 | 21 | 0.19 | 0.19 | 0.08 | 20 | 0.73 | yes | unguarded, small predicate: the verdict is the window |
| once-raw20 | base | `ONCE[0,20] C(x)` | 0.31 | 0.30 | 0.14 | 13 | 0.23 | 0.23 | 0.12 | 22 | 0.24 | 0.24 | 0.13 | 21 | 0.75 | yes | window of 200 tuples, at most 200 distinct |
| once-g1 | base | `A(x,y) AND ONCE[0,1] B(x,y)` | 0.54 | 0.54 | 0.20 | 14 | 0.50 | 0.49 | 0.21 | 22 | 0.49 | 0.49 | 0.20 | 21 | 0.92 | yes | guarded: the window is probed, not printed |
| once-g5 | base | `A(x,y) AND ONCE[0,5] B(x,y)` | 0.63 | 0.63 | 0.30 | 14 | 0.58 | 0.58 | 0.31 | 22 | 0.60 | 0.60 | 0.31 | 22 | 0.92 | yes | 240 tuples in the window |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.95 | 0.95 | 0.61 | 17 | 0.93 | 0.93 | 0.66 | 25 | 0.95 | 0.95 | 0.67 | 23 | 0.98 | yes | 2000 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.69 | 1.69 | 1.35 | 35 | 1.69 | 1.69 | 1.42 | 43 | 1.69 | 1.69 | 1.40 | 42 | 1.00 | yes | 20000: half of the 40000 possible tuples |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | 1.49 | 1.49 | 1.16 | 85 | 1.45 | 1.45 | 1.17 | 94 | 1.47 | 1.47 | 1.18 | 92 | 0.97 | yes | the window saturates: every tuple has been seen |
| once-first5 | base | `A(x,y) AND NOT ONCE[1,5] A(x,y)` | 0.60 | 0.60 | 0.36 | 14 | 0.55 | 0.55 | 0.36 | 22 | 0.57 | 0.57 | 0.38 | 22 | 0.92 | yes | first occurrence within the window |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | 0.90 | 0.90 | 0.66 | 16 | 0.85 | 0.85 | 0.66 | 25 | 0.87 | 0.87 | 0.68 | 24 | 0.95 | yes |  |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | 1.55 | 1.55 | 1.31 | 36 | 1.46 | 1.46 | 1.27 | 45 | 1.50 | 1.50 | 1.31 | 44 | 0.94 | yes |  |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | 1.05 | 1.05 | 0.78 | 15 | 0.92 | 0.92 | 0.72 | 24 | 1.02 | 1.01 | 0.80 | 23 | 0.88 | yes | positive lower bound: entries wait before they count |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | 0.98 | 0.98 | 0.71 | 26 | 0.87 | 0.87 | 0.66 | 34 | 0.95 | 0.94 | 0.73 | 34 | 0.88 | yes | a long wait, a short window |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | 1.14 | 1.14 | 0.81 | 88 | 1.08 | 1.07 | 0.80 | 93 | 1.13 | 1.12 | 0.83 | 92 | 0.94 | yes | unbounded: the window only grows |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | 0.94 | 0.93 | 0.69 | 79 | 0.85 | 0.85 | 0.66 | 90 | 0.88 | 0.88 | 0.69 | 89 | 0.91 | yes | first occurrence ever |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | 0.95 | 0.95 | 0.61 | 16 | 0.89 | 0.89 | 0.62 | 25 | 0.93 | 0.93 | 0.64 | 24 | 0.94 | yes | half-open interval |
| onceex-5 | base | `C(x) AND (EXISTS y. ONCE[0,5] A(x,y))` | 0.50 | 0.50 | 0.24 | 13 | 0.44 | 0.44 | 0.24 | 22 | 0.45 | 0.45 | 0.24 | 21 | 0.88 | yes | the window is projected before the guard applies |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | 0.49 | 0.49 | 0.23 | 14 | 0.43 | 0.43 | 0.22 | 23 | 0.44 | 0.44 | 0.23 | 22 | 0.87 | yes |  |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | 0.49 | 0.49 | 0.23 | 15 | 0.42 | 0.42 | 0.22 | 23 | 0.43 | 0.43 | 0.22 | 22 | 0.86 | yes |  |
| onceex-not5 | base | `C(x) AND NOT (EXISTS y. ONCE[1,5] A(x,y))` | 0.50 | 0.50 | 0.24 | 14 | 0.44 | 0.44 | 0.23 | 22 | 0.44 | 0.44 | 0.23 | 21 | 0.87 | yes | negated |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | 0.48 | 0.48 | 0.21 | 15 | 0.41 | 0.41 | 0.20 | 23 | 0.41 | 0.41 | 0.20 | 22 | 0.85 | yes |  |
| once-rate10 | rate10 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.17 | 0.17 | 0.08 | 14 | 0.16 | 0.16 | 0.08 | 22 | 0.16 | 0.16 | 0.07 | 21 | 0.92 | yes | 200 tuples in the window |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | 1.77 | 1.76 | 1.10 | 16 | 1.67 | 1.67 | 1.13 | 25 | 1.75 | 1.75 | 1.18 | 24 | 0.95 | yes | 1600 |
| once-dom50 | dom50 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.76 | 0.75 | 0.43 | 15 | 0.72 | 0.72 | 0.45 | 23 | 0.75 | 0.74 | 0.47 | 23 | 0.95 | yes | 2500 possible tuples: the window nearly saturates |
| once-dom1000 | dom1000 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.74 | 0.74 | 0.41 | 15 | 0.68 | 0.68 | 0.42 | 24 | 0.69 | 0.69 | 0.41 | 22 | 0.92 | yes | a million possible: every tuple new |
| since-bb5 | base | `A(x,y) SINCE[0,5] B(x,y)` | 0.48 | 0.48 | 0.14 | 14 | 0.42 | 0.42 | 0.15 | 22 | 0.42 | 0.42 | 0.14 | 21 | 0.88 | yes | both binary: the left operand must hold at every time point |
| since-bb50 | base | `A(x,y) SINCE[0,50] B(x,y)` | 0.51 | 0.51 | 0.18 | 15 | 0.45 | 0.45 | 0.18 | 24 | 0.46 | 0.46 | 0.18 | 23 | 0.88 | yes |  |
| since-bb500 | base | `A(x,y) SINCE[0,500] B(x,y)` | 0.51 | 0.51 | 0.18 | 26 | 0.46 | 0.46 | 0.18 | 33 | 0.46 | 0.46 | 0.18 | 33 | 0.89 | yes |  |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 0.55 | 0.55 | 0.19 | 14 | 0.47 | 0.47 | 0.18 | 22 | 0.49 | 0.49 | 0.19 | 21 | 0.87 | yes | unary left operand |
| since-u50 | base | `B(x,y) AND (C(x) SINCE[0,50] A(x,y))` | 0.58 | 0.58 | 0.23 | 15 | 0.51 | 0.51 | 0.22 | 23 | 0.52 | 0.52 | 0.22 | 23 | 0.88 | yes |  |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 0.58 | 0.58 | 0.22 | 26 | 0.51 | 0.51 | 0.22 | 34 | 0.53 | 0.53 | 0.22 | 33 | 0.88 | yes |  |
| since-nu5 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,5] A(x,y))` | 0.86 | 0.86 | 0.50 | 14 | 0.81 | 0.81 | 0.52 | 23 | 0.82 | 0.82 | 0.52 | 22 | 0.94 | yes | negated unary left operand |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 0.93 | 0.93 | 0.57 | 16 | 0.91 | 0.91 | 0.62 | 24 | 0.91 | 0.91 | 0.61 | 23 | 0.98 | yes |  |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | 1.02 | 1.00 | 0.64 | 26 | 0.97 | 0.96 | 0.67 | 34 | 0.97 | 0.96 | 0.66 | 33 | 0.95 | yes |  |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | 0.81 | 0.81 | 0.46 | 14 | 0.75 | 0.75 | 0.46 | 22 | 0.77 | 0.77 | 0.47 | 22 | 0.93 | yes | negated binary left operand |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | 1.27 | 1.27 | 0.92 | 15 | 1.17 | 1.16 | 0.87 | 24 | 1.26 | 1.23 | 0.93 | 23 | 0.91 | yes |  |
| since-lb | base | `A(x,y) SINCE[2,500] B(x,y)` | 0.60 | 0.60 | 0.27 | 26 | 0.55 | 0.55 | 0.28 | 35 | 0.55 | 0.55 | 0.27 | 33 | 0.92 | yes | positive lower bound |
| since-inf | base | `C(x) SINCE[5,*) A(x,y)` | 0.48 | 0.48 | 0.21 | 46 | 0.40 | 0.40 | 0.19 | 54 | 0.42 | 0.42 | 0.21 | 54 | 0.84 | yes | unbounded |
| ev-g1 | base | `A(x,y) AND EVENTUALLY[0,1] B(x,y)` | 0.54 | 0.54 | 0.21 | 14 | 0.49 | 0.49 | 0.22 | 22 | 0.50 | 0.50 | 0.22 | 21 | 0.91 | yes | one time point of delay |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 0.83 | 0.83 | 0.50 | 16 | 0.79 | 0.79 | 0.52 | 24 | 0.81 | 0.81 | 0.52 | 24 | 0.95 | yes | verdicts delayed by 20 time points |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.84 | 1.83 | 1.49 | 47 | 1.81 | 1.81 | 1.53 | 57 | 1.83 | 1.83 | 1.55 | 55 | 0.98 | yes | 500 time points buffered |
| ev-n1 | base | `A(x,y) AND NOT EVENTUALLY[0,1] B(x,y)` | 0.59 | 0.59 | 0.25 | 14 | 0.54 | 0.54 | 0.26 | 22 | 0.55 | 0.55 | 0.26 | 21 | 0.92 | yes | negated (the P2 shape) |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 0.89 | 0.89 | 0.55 | 16 | 0.88 | 0.85 | 0.58 | 24 | 0.87 | 0.87 | 0.58 | 24 | 0.98 | yes |  |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | 1.91 | 1.89 | 1.55 | 47 | 1.89 | 1.87 | 1.60 | 56 | 1.96 | 1.89 | 1.60 | 55 | 0.99 | yes |  |
| ev-raw5 | base | `EVENTUALLY[0,5] C(x)` | 0.25 | 0.25 | 0.08 | 13 | 0.18 | 0.18 | 0.07 | 21 | 0.19 | 0.19 | 0.08 | 20 | 0.74 | yes | unguarded, small predicate |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | 0.50 | 0.50 | 0.23 | 14 | 0.43 | 0.43 | 0.23 | 22 | 0.45 | 0.44 | 0.23 | 22 | 0.87 | yes | quantifier over the future window |
| until-bb5 | base | `A(x,y) UNTIL[0,5] B(x,y)` | 0.49 | 0.49 | 0.16 | 14 | 0.43 | 0.43 | 0.16 | 22 | 0.44 | 0.44 | 0.15 | 22 | 0.88 | yes | both binary |
| until-bb50 | base | `A(x,y) UNTIL[0,50] B(x,y)` | 0.54 | 0.53 | 0.20 | 16 | 0.46 | 0.46 | 0.19 | 24 | 0.48 | 0.48 | 0.19 | 23 | 0.86 | yes |  |
| until-bb500 | base | `A(x,y) UNTIL[0,500] B(x,y)` | 0.53 | 0.53 | 0.20 | 30 | 0.47 | 0.47 | 0.20 | 38 | 0.49 | 0.49 | 0.20 | 37 | 0.88 | yes |  |
| until-u5 | base | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.51 | 0.50 | 0.15 | 14 | 0.44 | 0.44 | 0.15 | 22 | 0.45 | 0.45 | 0.15 | 22 | 0.86 | yes | unary left operand |
| until-u50 | base | `B(x,y) AND (C(x) UNTIL[0,50] A(x,y))` | 0.56 | 0.56 | 0.20 | 16 | 0.50 | 0.50 | 0.21 | 25 | 0.51 | 0.51 | 0.21 | 24 | 0.89 | yes |  |
| until-nu20 | base | `B(x,y) AND ((NOT C(x)) UNTIL[0,20] A(x,y))` | 0.99 | 0.98 | 0.63 | 16 | 0.95 | 0.95 | 0.66 | 24 | 0.95 | 0.95 | 0.65 | 24 | 0.97 | yes | negated unary left operand |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 0.86 | 0.86 | 0.52 | 17 | 0.85 | 0.84 | 0.57 | 26 | 0.86 | 0.85 | 0.57 | 25 | 0.99 | yes | the same timestamp only: 60 time points |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | 1.21 | 1.21 | 0.87 | 23 | 1.18 | 1.18 | 0.91 | 32 | 1.19 | 1.19 | 0.91 | 30 | 0.98 | yes | 180 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.58 | 1.58 | 1.24 | 43 | 1.60 | 1.59 | 1.32 | 46 | 1.64 | 1.64 | 1.36 | 46 | 1.01 | yes | 660 time points buffered under the conjunction |
| burst-p2 | burst | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,5] C(y)` | 0.36 | 0.36 | 0.09 | 17 | 0.29 | 0.29 | 0.09 | 25 | 0.30 | 0.30 | 0.09 | 24 | 0.82 | yes | the P2 policy shape |
| burst-u1 | burst | `A(x,y) UNTIL[0,1] B(x,y)` | 0.52 | 0.52 | 0.18 | 16 | 0.46 | 0.46 | 0.19 | 24 | 0.46 | 0.46 | 0.18 | 24 | 0.89 | yes | Until over 120 time points |
| burst-u5 | burst | `A(x,y) UNTIL[0,5] B(x,y)` | 0.52 | 0.52 | 0.18 | 20 | 0.46 | 0.46 | 0.19 | 29 | 0.47 | 0.47 | 0.19 | 28 | 0.89 | yes |  |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.58 | 0.57 | 0.22 | 24 | 0.50 | 0.50 | 0.23 | 34 | 0.52 | 0.51 | 0.23 | 33 | 0.87 | yes | unary left operand |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | 1.35 | 1.35 | 1.01 | 22 | 1.27 | 1.27 | 1.00 | 32 | 1.29 | 1.29 | 1.01 | 32 | 0.94 | yes | the past on the same log, for comparison |
| burst-p3 | burst | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.52 | 0.52 | 0.18 | 24 | 0.45 | 0.45 | 0.17 | 32 | 0.47 | 0.47 | 0.18 | 31 | 0.87 | yes | the P3 policy shape |
| nest-oo5 | base | `A(x,y) AND ONCE[0,5] (B(y,z) AND ONCE[0,5] C(z))` | 0.59 | 0.58 | 0.23 | 14 | 0.52 | 0.52 | 0.23 | 22 | 0.54 | 0.54 | 0.24 | 21 | 0.89 | yes | a window over a window |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | 1.40 | 1.39 | 1.03 | 15 | 1.23 | 1.22 | 0.93 | 23 | 1.39 | 1.37 | 1.06 | 23 | 0.88 | yes |  |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | 2.35 | 2.35 | 1.99 | 16 | 2.08 | 2.07 | 1.78 | 24 | 2.41 | 2.41 | 2.11 | 24 | 0.88 | yes |  |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | 0.96 | 0.96 | 0.85 | 16 | 0.40 | 0.40 | 0.31 | 24 | 0.99 | 0.99 | 0.89 | 23 | 0.42 | yes | a long outer window, on the thin log |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | 1.39 | 1.39 | 1.03 | 16 | 1.26 | 1.26 | 0.97 | 24 | 1.39 | 1.39 | 1.09 | 23 | 0.91 | yes | future over past |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | 1.43 | 1.43 | 1.08 | 16 | 1.31 | 1.31 | 1.02 | 25 | 1.48 | 1.48 | 1.18 | 24 | 0.91 | yes | past over future |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | 1.17 | 1.17 | 0.82 | 16 | 1.12 | 1.12 | 0.83 | 25 | 1.15 | 1.14 | 0.84 | 24 | 0.96 | yes | a window as the left operand of Since |
| nest-notso | base | `A(x,y) AND NOT ((B(x,y) SINCE[0,20] A(x,y)) AND ONCE[0,20] C(y))` | 0.65 | 0.65 | 0.29 | 14 | 0.59 | 0.59 | 0.30 | 23 | 0.60 | 0.60 | 0.30 | 22 | 0.92 | yes | negated Since |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 0.62 | 0.62 | 0.27 | 14 | 0.56 | 0.55 | 0.27 | 23 | 0.58 | 0.58 | 0.28 | 22 | 0.89 | yes | anti-join with a Since |
| nest-notuntil | base | `A(x,y) AND NOT (C(x) UNTIL[0,20] B(x,y))` | 0.61 | 0.61 | 0.25 | 15 | 0.56 | 0.56 | 0.27 | 24 | 0.57 | 0.57 | 0.27 | 23 | 0.93 | yes | anti-join with an Until |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | 1.40 | 1.40 | 1.07 | 19 | 1.37 | 1.37 | 1.09 | 28 | 1.37 | 1.37 | 1.09 | 27 | 0.98 | yes | last occurrence: past and future together |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 0.40 | 0.40 | 0.16 | 13 | 0.33 | 0.33 | 0.14 | 22 | 0.34 | 0.34 | 0.15 | 21 | 0.83 | yes | grouped count, about 200 groups |
| agg-sum | base | `r <- SUM y; x A(x,y)` | 0.40 | 0.40 | 0.16 | 13 | 0.33 | 0.33 | 0.14 | 22 | 0.33 | 0.33 | 0.14 | 21 | 0.83 | yes |  |
| agg-min | base | `r <- MIN y; x A(x,y)` | 0.38 | 0.38 | 0.14 | 13 | 0.31 | 0.31 | 0.12 | 22 | 0.32 | 0.32 | 0.13 | 21 | 0.82 | yes |  |
| agg-max | base | `r <- MAX y; x A(x,y)` | 0.38 | 0.38 | 0.14 | 13 | 0.31 | 0.31 | 0.12 | 21 | 0.32 | 0.32 | 0.13 | 21 | 0.82 | yes |  |
| agg-avg | base | `r <- AVG y; x A(x,y)` | 0.51 | 0.50 | 0.26 | 13 | 0.44 | 0.44 | 0.25 | 22 | 0.44 | 0.44 | 0.25 | 21 | 0.86 | yes |  |
| agg-med | base | `r <- MED y; x A(x,y)` | 0.53 | 0.53 | 0.29 | 13 | 0.46 | 0.46 | 0.27 | 22 | 0.46 | 0.46 | 0.27 | 22 | 0.86 | yes | the median needs the whole group |
| agg-nogroup | base | `r <- CNT y A(x,y)` | 0.25 | 0.25 | 0.01 | 13 | 0.19 | 0.19 | 0.00 | 21 | 0.20 | 0.20 | 0.01 | 20 | 0.76 | yes | one group |
| agg-join | base | `r <- CNT z; x (A(x,y) AND B(y,z))` | 0.45 | 0.45 | 0.11 | 13 | 0.38 | 0.38 | 0.11 | 22 | 0.39 | 0.39 | 0.11 | 21 | 0.85 | yes | aggregation of a join |
| aggonce-cnt5 | base | `r <- CNT y; x ONCE[0,5] A(x,y)` | 0.75 | 0.75 | 0.51 | 14 | 0.68 | 0.68 | 0.49 | 22 | 0.70 | 0.70 | 0.51 | 22 | 0.90 | yes | grouped count of the window |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | 1.05 | 1.04 | 0.80 | 16 | 0.98 | 0.98 | 0.79 | 24 | 1.00 | 1.00 | 0.81 | 23 | 0.93 | yes |  |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | 1.55 | 1.55 | 1.31 | 31 | 1.44 | 1.44 | 1.25 | 40 | 1.48 | 1.48 | 1.29 | 39 | 0.93 | yes |  |
| aggonce-sum5 | base | `r <- SUM y; x ONCE[0,5] A(x,y)` | 0.76 | 0.76 | 0.52 | 14 | 0.68 | 0.68 | 0.49 | 22 | 0.69 | 0.69 | 0.50 | 22 | 0.90 | yes |  |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | 1.05 | 1.05 | 0.81 | 16 | 0.96 | 0.96 | 0.78 | 24 | 0.97 | 0.97 | 0.78 | 24 | 0.91 | yes |  |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | 1.55 | 1.55 | 1.31 | 31 | 1.43 | 1.43 | 1.24 | 40 | 1.48 | 1.47 | 1.28 | 39 | 0.92 | yes |  |
| aggonce-min5 | base | `r <- MIN y; x ONCE[0,5] A(x,y)` | 0.89 | 0.89 | 0.65 | 14 | 0.82 | 0.82 | 0.64 | 23 | 0.85 | 0.85 | 0.66 | 22 | 0.92 | yes | the extremum leaves with its tuple: an order per group |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | 1.22 | 1.22 | 0.98 | 17 | 1.15 | 1.15 | 0.97 | 26 | 1.16 | 1.16 | 0.97 | 25 | 0.95 | yes |  |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | 1.22 | 1.22 | 0.98 | 17 | 1.17 | 1.17 | 0.98 | 26 | 1.16 | 1.16 | 0.97 | 25 | 0.96 | yes |  |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | 1.20 | 1.20 | 0.96 | 14 | 1.11 | 1.11 | 0.92 | 23 | 1.10 | 1.10 | 0.91 | 22 | 0.92 | yes |  |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | 1.75 | 1.75 | 1.51 | 16 | 1.67 | 1.67 | 1.48 | 25 | 1.65 | 1.65 | 1.46 | 24 | 0.95 | yes |  |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | 1.48 | 1.48 | 1.24 | 15 | 1.37 | 1.37 | 1.18 | 23 | 1.40 | 1.40 | 1.21 | 22 | 0.93 | yes |  |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | 2.08 | 2.07 | 1.83 | 15 | 1.95 | 1.95 | 1.76 | 24 | 1.97 | 1.97 | 1.78 | 23 | 0.94 | yes |  |
| aggonce-c5 | base | `r <- CNT x ONCE[0,5] C(x)` | 0.21 | 0.21 | 0.05 | 13 | 0.15 | 0.15 | 0.04 | 21 | 0.15 | 0.15 | 0.04 | 21 | 0.70 | yes | closed left operand, no group: the fused window |
| aggonce-c50 | base | `r <- CNT x ONCE[0,50] C(x)` | 0.23 | 0.23 | 0.06 | 14 | 0.17 | 0.17 | 0.05 | 22 | 0.16 | 0.16 | 0.05 | 21 | 0.71 | yes |  |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.22 | 0.22 | 0.06 | 16 | 0.16 | 0.16 | 0.05 | 24 | 0.16 | 0.16 | 0.05 | 23 | 0.72 | yes |  |
| aggonce-c2000 | base | `r <- CNT x ONCE[0,2000] C(x)` | 0.22 | 0.22 | 0.05 | 19 | 0.15 | 0.15 | 0.04 | 27 | 0.15 | 0.15 | 0.04 | 26 | 0.72 | yes |  |
| aggonce-wide | base | `r <- CNT z; x,y ONCE[0,5] D(x,y,z)` | 0.34 | 0.34 | 0.16 | 13 | 0.29 | 0.29 | 0.16 | 22 | 0.30 | 0.30 | 0.17 | 21 | 0.85 | yes | two group columns over a ternary window |
| aggonce-rate10 | rate10 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.38 | 0.38 | 0.31 | 14 | 0.36 | 0.36 | 0.30 | 23 | 0.36 | 0.36 | 0.30 | 21 | 0.94 | yes | the same sum as the rate and the domain grow |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.63 | 1.63 | 1.15 | 16 | 1.45 | 1.45 | 1.08 | 24 | 1.50 | 1.50 | 1.12 | 24 | 0.89 | yes |  |
| aggonce-dom50 | dom50 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.61 | 0.61 | 0.39 | 15 | 0.53 | 0.53 | 0.36 | 23 | 0.54 | 0.54 | 0.36 | 23 | 0.87 | yes | 50 groups, many tuples each |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.93 | 1.92 | 1.69 | 15 | 1.78 | 1.78 | 1.61 | 24 | 1.81 | 1.81 | 1.63 | 23 | 0.92 | yes | up to 840 groups of one or two tuples |
| aggev-cnt5 | base | `r <- CNT y; x EVENTUALLY[0,5] A(x,y)` | 0.87 | 0.87 | 0.63 | 14 | 0.82 | 0.82 | 0.63 | 23 | 0.85 | 0.85 | 0.66 | 22 | 0.94 | yes | the window completes late |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | 1.10 | 1.10 | 0.86 | 15 | 1.03 | 1.03 | 0.84 | 23 | 1.05 | 1.05 | 0.86 | 23 | 0.93 | yes |  |
| aggguard-cnt | base | `A(x,y) AND (r <- CNT z; y B(y,z)) AND r < 3` | 0.52 | 0.52 | 0.18 | 13 | 0.47 | 0.46 | 0.19 | 22 | 0.48 | 0.47 | 0.18 | 21 | 0.90 | yes | aggregate joined and filtered |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | 0.83 | 0.83 | 0.56 | 15 | 0.73 | 0.73 | 0.53 | 24 | 0.74 | 0.74 | 0.53 | 23 | 0.89 | yes | aggregate of a window, guarded |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | 1.11 | 1.11 | 0.85 | 15 | 1.02 | 1.02 | 0.81 | 24 | 1.06 | 1.05 | 0.84 | 23 | 0.92 | yes | aggregate of a window, anti-joined |
| let-once | base | `LET P(x) = ONCE[0,50] C(x) IN A(x,y) AND P(x)` | 0.38 | 0.38 | 0.11 | 14 | 0.31 | 0.31 | 0.10 | 22 | 0.32 | 0.32 | 0.11 | 21 | 0.82 | yes | a window bound once, used as a predicate |
| let-twice | base | `LET Q(x,y) = A(x,y) AND B(y,x) IN Q(x,y) AND ONCE[0,50] Q(y,x)` | 0.38 | 0.38 | 0.05 | 13 | 0.32 | 0.32 | 0.05 | 22 | 0.33 | 0.33 | 0.04 | 21 | 0.84 | yes | one definition used twice, permuted |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.43 | 0.43 | 0.08 | 13 | 0.36 | 0.36 | 0.08 | 22 | 0.37 | 0.37 | 0.07 | 21 | 0.84 | yes | a negated definition |
| let-nested | base | `LET P(x,y) = A(x,y) AND NOT B(x,y) IN LET Q(x) = EXISTS y. P(x,y) IN C(x) AND Q(x)` | 0.45 | 0.45 | 0.09 | 13 | 0.39 | 0.38 | 0.10 | 22 | 0.39 | 0.39 | 0.09 | 21 | 0.86 | yes | two levels |
| wide-once5 | base | `D(x,y,z) AND ONCE[0,5] D(x,y,z)` | 0.26 | 0.26 | 0.07 | 13 | 0.20 | 0.20 | 0.08 | 21 | 0.21 | 0.21 | 0.08 | 21 | 0.79 | yes | three-column tuples in the window |
| wide-once50 | base | `D(x,y,z) AND ONCE[0,50] D(x,y,z)` | 0.32 | 0.32 | 0.13 | 14 | 0.26 | 0.26 | 0.13 | 23 | 0.26 | 0.26 | 0.13 | 22 | 0.81 | yes |  |
| wide-once500 | base | `D(x,y,z) AND ONCE[0,500] D(x,y,z)` | 0.47 | 0.47 | 0.28 | 20 | 0.41 | 0.41 | 0.28 | 29 | 0.41 | 0.41 | 0.28 | 28 | 0.87 | yes |  |
| wide-first | base | `D(x,y,z) AND NOT ONCE[1,50] D(x,y,z)` | 0.32 | 0.32 | 0.14 | 14 | 0.26 | 0.26 | 0.13 | 23 | 0.26 | 0.26 | 0.13 | 22 | 0.82 | yes | first occurrence of a ternary tuple |
| wide-ev | base | `D(x,y,z) AND EVENTUALLY[0,20] D(x,y,z)` | 0.29 | 0.29 | 0.10 | 14 | 0.23 | 0.23 | 0.10 | 22 | 0.24 | 0.24 | 0.11 | 21 | 0.80 | yes |  |
| wide-since | base | `D(x,y,z) SINCE[0,20] D(z,y,x)` | 0.23 | 0.23 | 0.05 | 13 | 0.17 | 0.17 | 0.04 | 22 | 0.18 | 0.18 | 0.05 | 21 | 0.74 | yes | Since with permuted ternary operands |
| wide-until | base | `D(x,y,z) UNTIL[0,20] D(z,y,x)` | 0.24 | 0.24 | 0.06 | 13 | 0.18 | 0.18 | 0.05 | 22 | 0.19 | 0.19 | 0.06 | 21 | 0.76 | yes |  |
| wide-oncejoin | base | `D(x,y,z) AND ONCE[0,50] (A(x,y) AND B(y,z))` | 0.52 | 0.52 | 0.17 | 14 | 0.47 | 0.46 | 0.17 | 23 | 0.49 | 0.49 | 0.18 | 22 | 0.89 | yes | a join inside the window |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 0.64 | 0.64 | 0.26 | 13 | 0.58 | 0.58 | 0.27 | 22 | 0.58 | 0.58 | 0.26 | 21 | 0.90 | yes | 88 tuples in the window |
| long-g100 | long | `A(x,y) AND ONCE[0,100] B(x,y)` | 0.89 | 0.89 | 0.51 | 15 | 0.84 | 0.83 | 0.53 | 23 | 0.88 | 0.86 | 0.55 | 23 | 0.94 | yes | 808 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | 1.65 | 1.65 | 1.27 | 23 | 1.60 | 1.58 | 1.28 | 32 | 1.61 | 1.60 | 1.29 | 31 | 0.97 | yes | 8008 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.60 | 1.60 | 1.22 | 88 | 1.51 | 1.51 | 1.20 | 97 | 1.53 | 1.53 | 1.21 | 96 | 0.95 | yes | 80008: twice the 40000 possible tuples |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | 0.87 | 0.87 | 0.58 | 15 | 0.80 | 0.79 | 0.58 | 23 | 0.81 | 0.80 | 0.58 | 23 | 0.92 | yes |  |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | 1.35 | 1.35 | 1.06 | 86 | 1.28 | 1.28 | 1.06 | 96 | 1.29 | 1.29 | 1.07 | 96 | 0.95 | yes |  |
| long-ev100 | long | `A(x,y) AND NOT EVENTUALLY[0,100] B(x,y)` | 1.01 | 1.01 | 0.63 | 15 | 0.95 | 0.94 | 0.64 | 24 | 0.97 | 0.97 | 0.66 | 23 | 0.94 | yes | 100 time points buffered |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | 1.81 | 1.81 | 1.43 | 28 | 1.75 | 1.75 | 1.44 | 38 | 1.77 | 1.76 | 1.45 | 37 | 0.97 | yes | 1000 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 0.53 | 0.53 | 0.20 | 14 | 0.43 | 0.43 | 0.18 | 22 | 0.45 | 0.45 | 0.20 | 22 | 0.82 | yes |  |
| long-cnt100 | long | `r <- CNT x ONCE[0,100] C(x)` | 0.38 | 0.38 | 0.15 | 14 | 0.29 | 0.29 | 0.12 | 22 | 0.28 | 0.28 | 0.12 | 21 | 0.75 | yes | the fused count over 400 tuples |
| long-cnt10000 | long | `r <- CNT x ONCE[0,10000] C(x)` | 0.36 | 0.36 | 0.12 | 28 | 0.27 | 0.27 | 0.11 | 35 | 0.27 | 0.27 | 0.11 | 33 | 0.76 | yes | over 40000 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | 2.56 | 2.55 | 2.27 | 15 | 2.42 | 2.41 | 2.20 | 24 | 2.47 | 2.46 | 2.24 | 23 | 0.94 | yes | grouped sum over 800 tuples |
| pol-p2 | base | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,6] C(y)` | 0.35 | 0.35 | 0.08 | 14 | 0.29 | 0.29 | 0.08 | 22 | 0.30 | 0.30 | 0.09 | 21 | 0.83 | yes | P2: no report within six seconds |
| pol-p3 | base | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.53 | 0.53 | 0.19 | 14 | 0.46 | 0.46 | 0.18 | 23 | 0.48 | 0.48 | 0.19 | 22 | 0.86 | yes | P3: no earlier authorisation |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | 1.18 | 1.18 | 0.82 | 17 | 1.12 | 1.12 | 0.83 | 25 | 1.15 | 1.15 | 0.85 | 24 | 0.95 | yes | an A without a matching B in the window |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | 0.70 | 0.70 | 0.34 | 14 | 0.63 | 0.62 | 0.34 | 22 | 0.65 | 0.65 | 0.35 | 22 | 0.90 | yes | a nested chain of conditions |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | 0.65 | 0.65 | 0.41 | 16 | 0.57 | 0.57 | 0.38 | 25 | 0.58 | 0.58 | 0.39 | 24 | 0.88 | yes | a count over a window against a threshold |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.72 | 0.72 | 0.45 | 16 | 0.65 | 0.65 | 0.44 | 25 | 0.65 | 0.64 | 0.43 | 24 | 0.90 | yes | a sum over a window, anti-joined and thresholded |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | 0.60 | 0.60 | 0.26 | 15 | 0.53 | 0.53 | 0.26 | 23 | 0.56 | 0.56 | 0.27 | 22 | 0.89 | yes | first occurrence of a joined pair |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 1.15 | 1.15 | 0.79 | 19 | 1.13 | 1.13 | 0.84 | 28 | 1.14 | 1.14 | 0.84 | 27 | 0.99 | yes | past and future conditions together |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 1.45 | 1.44 | 1.10 | 34 | 1.40 | 1.40 | 1.13 | 42 | 1.32 | 1.31 | 1.03 | 45 | 0.97 | yes | the same on the bursty log |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 0.39 | 0.39 | 0.13 | 14 | 0.33 | 0.33 | 0.12 | 22 | 0.34 | 0.34 | 0.13 | 21 | 0.83 | yes | a Let-bound condition used positively and negatively |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.34 | 0.34 | 0.01 | 13 | 0.28 | 0.28 | 0.01 | 22 | 0.29 | 0.29 | 0.00 | 21 | 0.82 | yes | a one-test past regex, guarded |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.38 | 0.38 | 0.05 | 14 | 0.31 | 0.31 | 0.04 | 22 | 0.32 | 0.32 | 0.04 | 21 | 0.81 | yes | the same over a longer window |
| match-palt | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? + B(x,y)?)` | 0.44 | 0.43 | 0.10 | 14 | 0.37 | 0.37 | 0.10 | 22 | 0.38 | 0.38 | 0.09 | 21 | 0.85 | yes | a choice: two tables per step |
| match-pseq | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? . B(x,y)?)` | 0.39 | 0.39 | 0.06 | 13 | 0.32 | 0.32 | 0.05 | 22 | 0.34 | 0.34 | 0.05 | 21 | 0.81 | yes | a concatenation: the derivative walks two states |
| match-pstar | base | `A(x,y) AND MATCHP[0,10] (B(x,y)? . (A(x,y)? . B(x,y)?)*)` | 0.50 | 0.50 | 0.16 | 13 | 0.41 | 0.41 | 0.14 | 22 | 0.42 | 0.42 | 0.13 | 21 | 0.83 | yes | a star: the derivative set grows |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.38 | 0.38 | 0.04 | 14 | 0.32 | 0.32 | 0.04 | 23 | 0.32 | 0.32 | 0.03 | 22 | 0.84 | yes | the future twin, which buffers the window |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 0.49 | 0.49 | 0.15 | 15 | 0.43 | 0.43 | 0.16 | 23 | 0.45 | 0.44 | 0.15 | 22 | 0.88 | yes | a choice in the future |
| match-fseq | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? . B(x,y)?)` | 0.39 | 0.39 | 0.05 | 14 | 0.33 | 0.33 | 0.05 | 23 | 0.34 | 0.34 | 0.05 | 22 | 0.83 | yes | a concatenation in the future |
| match-fburst | burst | `A(x,y) AND MATCHF[0,3] B(x,y)?` | 0.71 | 0.71 | 0.37 | 20 | 0.56 | 0.56 | 0.28 | 29 | 0.63 | 0.62 | 0.34 | 27 | 0.78 | yes | the future regex on the bursty log |
| match-pnarrow | base | `C(x) AND MATCHP[0,20] (EXISTS y. A(x,y))?` | 0.35 | 0.35 | 0.09 | 13 | 0.29 | 0.29 | 0.08 | 22 | 0.29 | 0.29 | 0.08 | 21 | 0.82 | yes | the operand is narrower than the node's frame |
| match-pcnt | base | `r <- CNT x MATCHP[0,20] C(x)?` | 0.20 | 0.20 | 0.04 | 13 | 0.14 | 0.14 | 0.02 | 21 | 0.14 | 0.14 | 0.02 | 20 | 0.68 | yes | an aggregate over a past regex |
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | 0.45 | 0.45 | 0.12 | 14 | 0.38 | 0.38 | 0.11 | 22 | 0.40 | 0.40 | 0.11 | 21 | 0.85 | yes | a short window, the trigger at the conjunct's frame |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | 0.48 | 0.48 | 0.14 | 15 | 0.42 | 0.41 | 0.14 | 24 | 0.42 | 0.42 | 0.14 | 22 | 0.87 | yes | a longer window |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | 0.67 | 0.67 | 0.34 | 14 | 0.62 | 0.62 | 0.34 | 23 | 0.62 | 0.62 | 0.34 | 22 | 0.91 | yes | a positive lower bound: the window starts empty |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | 0.47 | 0.47 | 0.13 | 47 | 0.40 | 0.40 | 0.13 | 55 | 0.42 | 0.41 | 0.13 | 55 | 0.86 | yes | unbounded |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | 0.49 | 0.49 | 0.14 | 14 | 0.42 | 0.42 | 0.13 | 22 | 0.43 | 0.43 | 0.13 | 22 | 0.86 | yes | the trigger narrower than the conjunct |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.27 | 0.27 | -0.00 | 22 | 0.28 | 0.28 | -0.01 | 21 | - | yes | PAST_ALWAYS as a conjunct: the left operand B(x,y) AND FALSE |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.47 | 4.46 | 4.13 | 17 | 0.40 | 0.40 | 0.12 | 22 | 0.41 | 0.41 | 0.12 | 21 | 0.09 | NO | the release twin of atrig-5 |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | - | - | - | 0.45 | 0.44 | 0.17 | 23 | 0.46 | 0.46 | 0.18 | 22 | - | yes | a longer window |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | - | - | - | 0.63 | 0.63 | 0.36 | 23 | 0.65 | 0.65 | 0.36 | 22 | - | yes | a positive lower bound |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.29 | 2.27 | 1.91 | 17 | 0.45 | 0.45 | 0.16 | 23 | 0.46 | 0.46 | 0.16 | 22 | 0.19 | NO | the release narrower than the conjunct |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.42 | 4.41 | 4.08 | 17 | 0.36 | 0.36 | 0.09 | 22 | 0.38 | 0.38 | 0.09 | 21 | 0.08 | NO | releases that decide the verdict |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | - | - | - | 0.91 | 0.91 | 0.64 | 99 | 0.93 | 0.93 | 0.64 | 99 | - | yes | a negated left operand through the freeze rewrite |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.95 | 0.95 | 0.68 | 24 | 0.99 | 0.99 | 0.70 | 24 | - | yes | a temporal conjunct |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.29 | 0.29 | 0.01 | 23 | 0.29 | 0.29 | 0.00 | 22 | - | yes | ALWAYS as a conjunct: the left operand B(x,y) AND FALSE (Rewriting.thy) |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 20 | 0.03 | 0.03 | 0.00 | 20 | 0.94 | yes | no temporal operator under the freeze: the cost of FRZ itself |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.06 | 0.06 | 0.03 | 21 | 0.94 | yes | a past window over the frozen predicate |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.09 | 0.09 | 0.06 | 14 | 0.08 | 0.08 | 0.06 | 23 | 0.09 | 0.09 | 0.06 | 22 | 0.91 | yes | a wider one |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | 0.24 | 0.24 | 0.21 | 19 | 0.14 | 0.14 | 0.11 | 28 | 0.24 | 0.24 | 0.21 | 27 | 0.57 | yes | wider still |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 0.17 | 0.17 | 0.15 | 24 | 0.13 | 0.13 | 0.11 | 31 | 0.14 | 0.14 | 0.12 | 32 | 0.76 | yes | the unbounded past |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.07 | 0.07 | 0.04 | 14 | 0.06 | 0.06 | 0.04 | 22 | 0.07 | 0.07 | 0.04 | 22 | 0.95 | yes | a window that misses the current time point |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 20 | 0.03 | 0.03 | 0.00 | 20 | 0.89 | yes | the previous time point |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.01 | 14 | 0.05 | 0.05 | 0.01 | 22 | 0.05 | 0.05 | 0.02 | 21 | 0.94 | yes | a Since whose interval misses the current time point |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.06 | 0.06 | 0.03 | 22 | 0.06 | 0.06 | 0.04 | 21 | 0.91 | yes | the future dual of frz-oncelb |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.00 | 13 | 0.04 | 0.03 | 0.00 | 21 | 0.04 | 0.04 | 0.00 | 20 | 0.94 | yes | and of frz-sincelb |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.09 | 0.09 | 0.06 | 16 | 0.09 | 0.08 | 0.06 | 25 | 0.09 | 0.09 | 0.06 | 24 | 0.96 | yes | a frozen formula that lags: the window is replayed |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.19 | 0.19 | 0.16 | 19 | 0.19 | 0.19 | 0.16 | 28 | 0.19 | 0.19 | 0.17 | 27 | 0.98 | yes | it lags, and the frozen predicate is negated: nothing to hoist |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.16 | 0.16 | 0.13 | 18 | 0.15 | 0.15 | 0.13 | 26 | 0.16 | 0.16 | 0.13 | 26 | 0.97 | yes | it lags, and the frozen predicate is the left operand of a Since |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.09 | 0.09 | 0.06 | 17 | 0.09 | 0.09 | 0.06 | 26 | 0.09 | 0.09 | 0.07 | 25 | 0.94 | yes | frz-neglag with a lag of 30 time points: many pending verdicts |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.19 | 0.19 | 0.16 | 19 | 0.19 | 0.18 | 0.16 | 27 | 0.19 | 0.19 | 0.16 | 26 | 0.99 | yes | and frz-sincelag |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.02 | 0.02 | -0.00 | 20 | 0.03 | 0.03 | 0.00 | 20 | 0.88 | yes | the next time point |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.06 | 0.06 | 0.03 | 21 | 0.95 | yes | a future window |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.01 | 14 | 0.05 | 0.05 | 0.01 | 22 | 0.05 | 0.05 | 0.01 | 21 | 0.97 | yes | the frozen predicate in Since's right operand |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.03 | 0.03 | 0.01 | 13 | 0.03 | 0.03 | 0.01 | 21 | 0.03 | 0.03 | 0.01 | 20 | 0.98 | yes | and in Until's |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.04 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.05 | 0.05 | 0.04 | 21 | 0.96 | yes | a temporal formula frozen |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.04 | 0.04 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 21 | 0.04 | 0.04 | 0.02 | 21 | 1.00 | yes | two freezes, nested |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 0.06 | 0.06 | 0.03 | 14 | 0.06 | 0.06 | 0.03 | 22 | 0.06 | 0.06 | 0.03 | 21 | 0.96 | yes | a binary frozen predicate |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | 0.08 | 0.08 | 0.05 | 14 | 0.08 | 0.08 | 0.05 | 22 | 0.08 | 0.08 | 0.05 | 22 | 0.94 | yes | an aggregation over the frozen window |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 21 | 0.05 | 0.05 | 0.02 | 21 | 0.96 | yes | a projection over it |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 0.05 | 0.05 | 0.02 | 13 | 0.05 | 0.05 | 0.02 | 21 | 0.05 | 0.05 | 0.02 | 21 | 0.94 | yes | the freeze under a conjunction |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.05 | 0.05 | 0.03 | 22 | 0.96 | yes | frz-once20 on 250 time points |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.18 | 0.18 | 0.13 | 15 | 0.16 | 0.16 | 0.11 | 23 | 0.17 | 0.17 | 0.13 | 23 | 0.88 | yes | and on 1000 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 20 | 0.02 | 0.02 | 0.00 | 20 | 0.99 | yes | frz-now on 250 time points |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.00 | 13 | 0.04 | 0.04 | 0.00 | 21 | 0.04 | 0.04 | 0.00 | 20 | 0.84 | yes | and on 1000 |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | 1.43 | 1.42 | 1.25 | 38 | 0.64 | 0.64 | 0.52 | 33 | 0.60 | 0.60 | 0.49 | 32 | 0.45 | yes | nested releases with 0 in their intervals below a freeze: the right operands are shared |
| frzrw-once | base | `C(x) AND ONCE[0,5] NOT B(x,x)` | 0.26 | 0.26 | 0.01 | 13 | 0.21 | 0.21 | 0.01 | 21 | 0.21 | 0.20 | 0.01 | 21 | 0.79 | yes | the guard frozen into a past window |
| frzrw-once20 | base | `C(x) AND ONCE[0,20] NOT B(x,x)` | 0.26 | 0.26 | 0.01 | 13 | 0.20 | 0.20 | 0.01 | 21 | 0.21 | 0.21 | 0.01 | 21 | 0.77 | yes | a wider one |
| frzrw-oncelb | base | `C(x) AND ONCE[2,10] NOT B(x,x)` | 0.45 | 0.45 | 0.20 | 22 | 0.43 | 0.43 | 0.24 | 24 | 0.41 | 0.41 | 0.21 | 24 | 0.94 | yes | a window that misses the current time point |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | 0.36 | 0.36 | 0.03 | 14 | 0.30 | 0.30 | 0.03 | 22 | 0.31 | 0.31 | 0.02 | 21 | 0.83 | yes | a binary guard |
| frzrw-sincer | base | `C(x) AND (C(x) SINCE[0,5] NOT B(x,x))` | 0.27 | 0.27 | 0.02 | 13 | 0.21 | 0.21 | 0.01 | 22 | 0.21 | 0.21 | 0.01 | 21 | 0.77 | yes | into Since's right operand |
| frzrw-sincelb | base | `C(x) AND ((EXISTS y. A(x,y)) SINCE[1,5] NOT B(x,x))` | 0.92 | 0.91 | 0.56 | 52 | 0.79 | 0.79 | 0.50 | 23 | 0.82 | 0.81 | 0.51 | 22 | 0.86 | yes | and with an interval that misses the current time point |
| frzrw-ev | base | `C(x) AND EVENTUALLY[0,5] NOT B(x,x)` | 0.27 | 0.27 | 0.02 | 13 | 0.21 | 0.21 | 0.02 | 22 | 0.22 | 0.22 | 0.02 | 21 | 0.78 | yes | into a future window |
| frzrw-untilr | base | `C(x) AND (C(x) UNTIL[0,5] NOT B(x,x))` | 0.28 | 0.28 | 0.03 | 13 | 0.22 | 0.22 | 0.02 | 22 | 0.22 | 0.22 | 0.02 | 21 | 0.78 | yes | into Until's right operand |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | 0.82 | 0.82 | 0.47 | 62 | 0.48 | 0.48 | 0.19 | 22 | 0.49 | 0.49 | 0.19 | 22 | 0.59 | yes | a rare guard outside a negated Since, whose left operand restricts the right one by NEXT |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | 0.75 | 0.75 | 0.38 | 20 | 0.41 | 0.41 | 0.10 | 22 | 0.42 | 0.42 | 0.10 | 22 | 0.55 | yes | and outside a disjunction |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | - | - | - | 0.55 | 0.55 | 0.25 | 52 | 0.56 | 0.56 | 0.25 | 50 | - | yes | a rare guard outside a Since with a large left operand: frozen |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | 1.85 | 1.85 | 1.51 | 86 | 0.45 | 0.45 | 0.17 | 22 | 0.46 | 0.46 | 0.18 | 22 | 0.24 | yes | an interval without 0: the left operand restricts the right one, without a guard |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | 1.33 | 1.32 | 0.99 | 15 | 0.42 | 0.42 | 0.15 | 22 | 0.42 | 0.42 | 0.14 | 21 | 0.32 | yes | and its future dual |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 3.28 | 3.28 | 3.10 | 142 | 0.22 | 0.22 | 0.08 | 22 | 0.23 | 0.23 | 0.08 | 22 | 0.07 | yes | below a past window, a frequent guard outside |
| rst-since1-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y))` | 2.44 | 2.43 | 2.07 | 147 | 0.51 | 0.51 | 0.22 | 22 | 0.52 | 0.52 | 0.22 | 22 | 0.21 | yes | and a rare guard outside |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 2.39 | 2.38 | 2.20 | 126 | 0.23 | 0.23 | 0.09 | 22 | 0.23 | 0.23 | 0.09 | 21 | 0.10 | yes | an interval with 0: only distance 0 needs the frequent guard |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 2.17 | 2.16 | 1.81 | 156 | 0.44 | 0.44 | 0.15 | 22 | 0.46 | 0.46 | 0.15 | 21 | 0.20 | yes | and a rare guard outside |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 1.67 | 1.67 | 1.49 | 82 | 0.32 | 0.32 | 0.17 | 25 | 0.32 | 0.32 | 0.17 | 24 | 0.19 | yes | a comparison as the right operand |
| rst-since0-d | base | `D(x,x,y) AND ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] x > 100)` | 0.62 | 0.62 | 0.27 | 26 | 0.45 | 0.45 | 0.16 | 22 | 0.46 | 0.46 | 0.16 | 22 | 0.73 | yes | and directly under a rare guard, where the split gains nothing |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 2.42 | 2.41 | 2.24 | 138 | 0.24 | 0.24 | 0.10 | 22 | 0.25 | 0.25 | 0.10 | 21 | 0.10 | yes | rst-since0-o with Until |
| inf-since | base | `A(x,y) SINCE[0,*) B(x,y)` | 0.47 | 0.47 | 0.13 | 46 | 0.41 | 0.41 | 0.14 | 55 | 0.42 | 0.42 | 0.13 | 54 | 0.88 | yes | unbounded Since |
| inf-sincelb | base | `A(x,y) SINCE[5,*) B(x,y)` | 0.44 | 0.44 | 0.11 | 47 | 0.39 | 0.38 | 0.11 | 54 | 0.40 | 0.40 | 0.11 | 54 | 0.87 | yes | with a lower bound |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | 1.44 | 1.43 | 1.17 | 75 | 1.33 | 1.32 | 1.11 | 81 | 1.38 | 1.38 | 1.17 | 84 | 0.92 | yes | with a negated left operand |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.33 | 0.33 | -0.01 | 13 | 0.27 | 0.27 | -0.01 | 22 | 0.28 | 0.28 | -0.01 | 21 | 0.82 | yes | Prev with an unbounded interval |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | 1.12 | 1.11 | 0.87 | 86 | 1.04 | 1.04 | 0.85 | 89 | 1.06 | 1.06 | 0.87 | 98 | 0.93 | yes | an aggregation over the whole past |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 0.41 | 0.41 | 0.06 | 13 | 0.34 | 0.34 | 0.05 | 22 | 0.35 | 0.35 | 0.05 | 21 | 0.83 | yes | an implication under a guard |
| der-forall | base | `C(x) AND FORALL y. (A(x,y) IMPLIES y < 150)` | 0.32 | 0.32 | 0.05 | 13 | 0.26 | 0.26 | 0.05 | 22 | 0.26 | 0.26 | 0.05 | 21 | 0.80 | yes | a universal quantifier: an anti-join with a filter |
| der-true | base | `A(x,y) AND TRUE` | 0.27 | 0.26 | 0.02 | 13 | 0.21 | 0.21 | 0.02 | 21 | 0.21 | 0.21 | 0.02 | 21 | 0.78 | yes | a trivially true conjunct |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.34 | 0.34 | 0.00 | 13 | 0.28 | 0.28 | 0.00 | 22 | 0.29 | 0.29 | -0.00 | 21 | 0.82 | yes | a trivially false disjunct |
| der-guardhist | base | `C(x) AND HISTORICALLY[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.58 | 0.58 | 0.23 | 14 | 0.51 | 0.51 | 0.22 | 22 | 0.52 | 0.51 | 0.21 | 21 | 0.89 | yes | a guarded past Always |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.59 | 0.59 | 0.24 | 14 | 0.52 | 0.52 | 0.23 | 22 | 0.53 | 0.53 | 0.23 | 22 | 0.88 | yes | a guarded future Always |
| term-mul | base | `A(x,y) AND z = x * y` | 0.31 | 0.31 | 0.07 | 13 | 0.26 | 0.26 | 0.07 | 21 | 0.26 | 0.26 | 0.07 | 20 | 0.82 | yes | multiplication |
| term-mod | base | `A(x,y) AND z = x MOD 7` | 0.31 | 0.31 | 0.07 | 13 | 0.25 | 0.25 | 0.06 | 21 | 0.25 | 0.25 | 0.06 | 20 | 0.81 | yes | remainder |
| term-div | base | `A(x,y) AND z = x / 3` | 0.31 | 0.31 | 0.07 | 13 | 0.26 | 0.26 | 0.07 | 21 | 0.26 | 0.26 | 0.07 | 20 | 0.83 | yes | division |
| term-neg | base | `A(x,y) AND z = -x` | 0.30 | 0.30 | 0.06 | 13 | 0.25 | 0.25 | 0.06 | 21 | 0.25 | 0.25 | 0.06 | 20 | 0.81 | yes | negation |
| term-i2f | base | `A(x,y) AND z = i2f(x)` | 0.39 | 0.39 | 0.15 | 13 | 0.34 | 0.34 | 0.15 | 21 | 0.34 | 0.34 | 0.15 | 21 | 0.86 | yes | to a float |
| term-f2i | base | `A(x,y) AND z = f2i(i2f(x) + 0.5)` | 0.31 | 0.31 | 0.07 | 13 | 0.25 | 0.25 | 0.07 | 21 | 0.26 | 0.26 | 0.07 | 21 | 0.81 | yes | float arithmetic and back |
| term-modfilt | base | `A(x,y) AND x MOD 10 = 0` | 0.25 | 0.25 | 0.01 | 13 | 0.19 | 0.19 | 0.00 | 21 | 0.20 | 0.20 | 0.01 | 20 | 0.77 | yes | a constraint over a term |
| term-chain | base | `A(x,y) AND z = x + y AND w = z * 2 AND w < 300` | 0.36 | 0.36 | 0.12 | 13 | 0.30 | 0.30 | 0.11 | 21 | 0.30 | 0.30 | 0.11 | 21 | 0.85 | yes | assignments feeding assignments and a filter |
| term-tp | base | `A(x,y) AND tp(i)` | 0.31 | 0.31 | 0.07 | 13 | 0.25 | 0.25 | 0.06 | 21 | 0.26 | 0.25 | 0.07 | 21 | 0.80 | yes | the time point as a column |
| term-ts | base | `A(x,y) AND ts(t) AND t MOD 10 = 0` | 0.29 | 0.29 | 0.05 | 13 | 0.23 | 0.23 | 0.04 | 21 | 0.24 | 0.24 | 0.05 | 21 | 0.79 | yes | the timestamp as a column, filtered |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | 1.63 | 1.62 | 1.38 | 15 | 1.50 | 1.50 | 1.31 | 24 | 1.54 | 1.54 | 1.35 | 23 | 0.92 | yes | AVG over a past window |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | 2.33 | 2.33 | 2.09 | 17 | 2.21 | 2.21 | 2.02 | 26 | 2.23 | 2.23 | 2.04 | 25 | 0.95 | yes | MED over a wide one |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 0.70 | 0.70 | 0.37 | 14 | 0.65 | 0.64 | 0.36 | 22 | 0.64 | 0.64 | 0.35 | 22 | 0.93 | yes | over a Since |
| agg-until | base | `r <- SUM y; x (B(x,y) UNTIL[0,5] A(x,y))` | 0.68 | 0.68 | 0.35 | 14 | 0.62 | 0.62 | 0.35 | 23 | 0.63 | 0.63 | 0.34 | 22 | 0.91 | yes | over an Until |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | 1.75 | 1.75 | 1.51 | 15 | 1.67 | 1.67 | 1.48 | 24 | 1.72 | 1.71 | 1.52 | 23 | 0.95 | yes | AVG over a future window |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | 1.28 | 1.28 | 1.04 | 15 | 1.17 | 1.17 | 0.99 | 24 | 1.23 | 1.23 | 1.04 | 23 | 0.91 | yes | MIN over a future window |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | 0.84 | 0.84 | 0.60 | 14 | 0.77 | 0.76 | 0.58 | 23 | 0.78 | 0.78 | 0.59 | 22 | 0.92 | yes | an aggregation of an aggregation |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | 0.48 | 0.48 | 0.24 | 14 | 0.40 | 0.40 | 0.21 | 22 | 0.41 | 0.41 | 0.22 | 21 | 0.84 | yes | over a projected window |
| agg-empty | base | `r <- CNT y ONCE[0,5] (A(x,y) AND x < 0)` | 0.25 | 0.25 | 0.01 | 13 | 0.18 | 0.18 | -0.00 | 21 | 0.19 | 0.19 | 0.00 | 21 | 0.75 | yes | over an always empty table: the default value |
| agg-float | base | `r <- SUM z; x (A(x,y) AND z = i2f(y))` | 0.63 | 0.63 | 0.39 | 14 | 0.56 | 0.56 | 0.37 | 22 | 0.57 | 0.57 | 0.38 | 22 | 0.89 | yes | a sum of floats |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | 0.38 | 0.38 | 0.05 | 14 | 0.32 | 0.32 | 0.04 | 22 | 0.33 | 0.33 | 0.05 | 21 | 0.83 | yes | Trigger |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | 0.41 | 0.41 | 0.08 | 14 | 0.35 | 0.34 | 0.07 | 22 | 0.36 | 0.35 | 0.07 | 21 | 0.84 | yes | with a negated left operand |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | 0.39 | 0.39 | 0.14 | 34 | 0.33 | 0.33 | 0.14 | 41 | 0.33 | 0.33 | 0.13 | 40 | 0.84 | yes | over the unbounded past |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | 0.35 | 0.35 | 0.02 | 14 | 0.29 | 0.29 | 0.02 | 22 | 0.30 | 0.30 | 0.01 | 21 | 0.83 | yes | Release |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | 0.44 | 0.44 | 0.11 | 14 | 0.38 | 0.38 | 0.11 | 22 | 0.40 | 0.40 | 0.11 | 21 | 0.86 | yes | with a negated left operand |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | 0.29 | 0.29 | 0.02 | 13 | 0.23 | 0.22 | 0.02 | 22 | 0.24 | 0.23 | 0.02 | 21 | 0.78 | yes | recursion through the past: reachability along A |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | 0.29 | 0.29 | 0.02 | 13 | 0.22 | 0.22 | 0.02 | 22 | 0.23 | 0.23 | 0.02 | 21 | 0.78 | yes | with a bounded step |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | 0.44 | 0.44 | 0.18 | 14 | 0.38 | 0.38 | 0.18 | 22 | 0.39 | 0.39 | 0.18 | 21 | 0.86 | yes | through a window |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.40 | 0.40 | 0.15 | 13 | 0.34 | 0.34 | 0.15 | 22 | 0.34 | 0.34 | 0.14 | 21 | 0.85 | yes | a state kept until B resets it |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | 2.43 | 2.43 | 2.37 | 26 | 2.03 | 2.03 | 1.98 | 34 | 2.26 | 2.26 | 2.21 | 34 | 0.84 | yes | a binary state; on a short log, its cost grows faster than the log |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | 0.33 | 0.32 | 0.10 | 13 | 0.27 | 0.27 | 0.10 | 22 | 0.27 | 0.27 | 0.09 | 21 | 0.83 | yes | unguarded past Always |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | 0.16 | 0.16 | 0.01 | 13 | 0.11 | 0.11 | 0.00 | 21 | 0.11 | 0.11 | 0.01 | 21 | 0.65 | yes | over a wider window |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | 0.33 | 0.33 | 0.10 | 13 | 0.27 | 0.27 | 0.10 | 22 | 0.28 | 0.28 | 0.10 | 21 | 0.82 | yes | unguarded future Always |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | 0.44 | 0.44 | 0.17 | 13 | 0.31 | 0.31 | 0.10 | 22 | 0.33 | 0.33 | 0.12 | 21 | 0.71 | yes | an equivalence |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | 0.27 | 0.27 | 0.02 | 13 | 0.21 | 0.21 | 0.02 | 22 | 0.22 | 0.22 | 0.02 | 21 | 0.78 | yes | the rewriter's freeze into a trigger |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | 0.29 | 0.29 | 0.04 | 13 | 0.23 | 0.23 | 0.04 | 22 | 0.24 | 0.23 | 0.03 | 21 | 0.81 | yes | and into a release |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 0.27 | 0.27 | 0.22 | 17 | 0.23 | 0.23 | 0.20 | 25 | 0.27 | 0.27 | 0.23 | 24 | 0.87 | yes | unary guard, bounded window of about 2000 A tuples |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | 0.16 | 0.16 | 0.12 | 31 | 0.15 | 0.15 | 0.11 | 40 | 0.16 | 0.16 | 0.12 | 39 | 0.92 | yes | unary guard, unbounded window |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 0.19 | 0.19 | 0.13 | 34 | 0.18 | 0.18 | 0.13 | 39 | 0.19 | 0.19 | 0.13 | 40 | 0.96 | yes | the guard shares the window's second column |
| probe-once-eq | miss | `A(x,y) AND ONCE A(x,y)` | 0.15 | 0.15 | 0.10 | 27 | 0.14 | 0.14 | 0.10 | 35 | 0.15 | 0.15 | 0.11 | 34 | 0.95 | yes | control: the guard binds all of the window's columns |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.20 | 0.20 | 0.13 | 37 | 0.19 | 0.19 | 0.14 | 45 | 0.19 | 0.19 | 0.14 | 43 | 0.98 | yes | unary guard, unbounded SINCE |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.28 | 0.28 | 0.23 | 17 | 0.25 | 0.25 | 0.21 | 25 | 0.29 | 0.29 | 0.25 | 25 | 0.89 | yes | unary guard, bounded future window |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | 0.16 | 0.16 | 0.12 | 31 | 0.15 | 0.15 | 0.12 | 40 | 0.16 | 0.15 | 0.11 | 37 | 0.95 | yes | the window bound by LET |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 22 | 0.02 | 0.02 | 0.02 | 22 | - | yes | linear transitive closure, a chain of 100 edges: 100 rounds, 5050 pairs |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.08 | 0.08 | 0.07 | 29 | 0.08 | 0.08 | 0.07 | 29 | - | yes | 200 edges |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.34 | 0.33 | 0.33 | 59 | 0.37 | 0.36 | 0.36 | 61 | - | yes | 400 edges, 80200 pairs |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.04 | 24 | 0.04 | 0.04 | 0.04 | 23 | - | yes | a random graph, 300 edges over 200 nodes |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.26 | 0.26 | 0.25 | 47 | 0.28 | 0.28 | 0.27 | 49 | - | yes | the left-recursive mirror, also linear |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 24 | 0.04 | 0.04 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 22 | 0.02 | 0.02 | 0.02 | 21 | - | yes | the closure by squaring, which the preparation evaluates as the linear closure |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.04 | 24 | 0.04 | 0.04 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.33 | 0.33 | 0.33 | 59 | 0.36 | 0.36 | 0.35 | 62 | - | yes | 400 edges |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 22 | 0.02 | 0.02 | 0.02 | 21 | - | yes | both orders swapped |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.97 | 0.96 | 0.84 | 114 | 0.98 | 0.97 | 0.84 | 119 | - | yes | a chain of 100 edges beside 100 000 disjoint ones: the linear closure's 100 rounds each scan the large base relation |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error | - | - | - | 2.40 | 2.40 | 2.40 | 300 | 2.49 | 2.48 | 2.48 | 319 | - | yes | control: not a composition, stays naive |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error | - | - | - | 1.64 | 1.64 | 1.63 | 231 | 1.71 | 1.71 | 1.70 | 210 | - | yes | control: three factors, stays naive |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.33 | 0.33 | 0.33 | 55 | 0.35 | 0.34 | 0.34 | 56 | - | yes | a constant query: the whole closure is computed, then filtered |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 24 | 0.04 | 0.04 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.01 | 0.01 | 0.00 | 20 | 0.01 | 0.01 | 0.00 | 20 | - | yes | control: 3 edges per time point, the closure of each time point's own edges |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error | - | - | - | 0.65 | 0.65 | 0.65 | 37 | 0.67 | 0.66 | 0.66 | 39 | - | yes | reachability over all edges so far (600 by the end, over 600 nodes), recomputed at every time point |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error | - | - | - | 0.67 | 0.67 | 0.66 | 39 | 0.67 | 0.67 | 0.66 | 34 | - | yes | the same by squaring |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error | - | - | - | 0.03 | 0.02 | 0.02 | 23 | 0.03 | 0.03 | 0.02 | 22 | - | yes | single-source reachability on a chain of 4000 edges: 4000 rounds, each a one-tuple delta against the edge relation |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 23 | 0.04 | 0.04 | 0.03 | 23 | - | yes | the mirror: the edge relation is the first operand of the join |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error | - | - | - | 0.21 | 0.21 | 0.20 | 24 | 0.30 | 0.30 | 0.29 | 23 | - | yes | single-source reachability over a chain that grows by one edge per time point: the window is joined in every round |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error | - | - | - | 0.20 | 0.19 | 0.19 | 23 | 0.29 | 0.28 | 0.28 | 23 | - | yes | the same with the window bound by an outer LET |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | 2.95 | 2.94 | 2.71 | 17 | 1.20 | 1.20 | 1.01 | 23 | 1.32 | 1.31 | 1.12 | 23 | 0.41 | yes | the filter runs on each new A table, not on the window at every time point |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | 1.36 | 1.35 | 1.12 | 15 | 1.21 | 1.21 | 1.02 | 23 | 1.32 | 1.31 | 1.12 | 22 | 0.89 | yes | control: the comparison written inside by hand |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | 0.93 | 0.93 | 0.59 | 17 | 0.59 | 0.59 | 0.31 | 24 | 0.60 | 0.60 | 0.31 | 23 | 0.63 | yes | in a multiway conjunction |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 0.50 | 0.50 | 0.24 | 14 | 0.31 | 0.31 | 0.11 | 22 | 0.32 | 0.32 | 0.11 | 21 | 0.63 | yes | a unary left operand, a constant bound |
| cstr-until20 | base | `(C(x) UNTIL[0,20] A(x,y)) AND y < x` | 0.45 | 0.45 | 0.19 | 14 | 0.30 | 0.30 | 0.10 | 22 | 0.32 | 0.32 | 0.11 | 22 | 0.67 | yes | the future: filtered before it enters the Until's tables |
| cstr-burst-u5 | burst | `(A(x,y) UNTIL[0,5] B(x,y)) AND x < y` | 0.52 | 0.52 | 0.18 | 20 | 0.39 | 0.39 | 0.12 | 25 | 0.40 | 0.40 | 0.12 | 24 | 0.75 | yes | Until over many time points per timestamp |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.46 | 1.46 | 1.22 | 17 | 0.20 | 0.20 | 0.01 | 22 | 0.21 | 0.21 | 0.02 | 21 | 0.14 | yes | the constant instantiates A: the window holds only A(5,y) |
| ceq-once50-in | base | `ONCE[0,50] (A(x,y) AND x = 5)` | 0.26 | 0.26 | 0.02 | 13 | 0.19 | 0.19 | 0.00 | 22 | 0.20 | 0.20 | 0.01 | 21 | 0.75 | yes | control: the equality written inside by hand |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 0.44 | 0.44 | 0.26 | 14 | 0.13 | 0.13 | -0.00 | 21 | 0.13 | 0.13 | 0.00 | 20 | 0.29 | yes | two equalities instantiate one predicate |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 0.49 | 0.48 | 0.22 | 14 | 0.20 | 0.20 | -0.01 | 22 | 0.20 | 0.20 | -0.01 | 21 | 0.41 | yes | into the right operand of a Since |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 0.59 | 0.58 | 0.33 | 14 | 0.19 | 0.19 | 0.01 | 22 | 0.19 | 0.19 | -0.00 | 21 | 0.32 | yes | the future: instantiated before it enters the window |
| ceq-join | base | `A(x,y) AND B(y,z) AND x = 5` | 0.40 | 0.39 | 0.06 | 13 | 0.26 | 0.25 | -0.02 | 22 | 0.26 | 0.26 | -0.02 | 21 | 0.65 | yes | in a multiway conjunction, into the predicate binding x |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.74 | 1.71 | 1.47 | 17 | 0.20 | 0.20 | 0.01 | 22 | 0.20 | 0.20 | 0.01 | 21 | 0.11 | yes | an equality of two variables filters like x < y |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.15 | 1.15 | 1.13 | 25 | 0.09 | 0.09 | 0.07 | 31 | 1.12 | 1.12 | 1.10 | 33 | 0.08 | yes | the window itself: 10 of its 10000 tuples change per time point, 2 events probe it |
| state-flat-f | fast | `(ONCE[0,4] A(x,y)) AND B(y,z)` | 0.53 | 0.53 | 0.36 | 17 | 0.50 | 0.49 | 0.35 | 26 | 0.53 | 0.53 | 0.37 | 25 | 0.93 | yes | a fifth of 1500 tuples changes, 300 events probe |
| state-flat-m | mid | `(ONCE[0,39] A(x,y)) AND B(y,z)` | 0.47 | 0.47 | 0.43 | 20 | 0.39 | 0.38 | 0.34 | 29 | 0.48 | 0.48 | 0.44 | 28 | 0.81 | yes | in between: 100 of 4000 tuples change, 5 events probe |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 2.10 | 2.10 | 2.08 | 25 | 0.12 | 0.12 | 0.10 | 33 | 2.03 | 2.02 | 2.00 | 33 | 0.06 | yes | a LET whose two uses probe different columns |
| state-fraud-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.66 | 0.66 | 0.49 | 18 | 0.60 | 0.60 | 0.45 | 26 | 0.66 | 0.66 | 0.51 | 26 | 0.91 | yes | the same, changing fast |
| state-fraud-m | mid | `LET r(x,y) = ONCE[0,39] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.71 | 0.71 | 0.66 | 20 | 0.51 | 0.51 | 0.47 | 28 | 0.70 | 0.70 | 0.66 | 28 | 0.71 | yes | the same, in between |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | 1.11 | 1.11 | 1.09 | 37 | 0.12 | 0.12 | 0.10 | 36 | 1.08 | 1.08 | 1.06 | 45 | 0.11 | yes | a future window |
| state-since | slow | `((NOT C(x)) SINCE[0,1000] A(x,y)) AND B(y,z)` | 1.21 | 1.21 | 1.19 | 30 | 0.12 | 0.12 | 0.10 | 34 | 1.15 | 1.15 | 1.13 | 37 | 0.10 | yes | a window with removals by the left operand |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | 1.19 | 1.19 | 1.17 | 25 | 0.11 | 0.11 | 0.09 | 31 | 1.15 | 1.14 | 1.12 | 32 | 0.09 | yes | a union of the window with a few events |
| state-or-f | fast | `((ONCE[0,4] A(x,y)) OR A(y,x)) AND B(y,z)` | 0.63 | 0.63 | 0.46 | 18 | 0.59 | 0.59 | 0.44 | 27 | 0.63 | 0.63 | 0.48 | 26 | 0.93 | yes | the same, changing fast |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.16 | 1.16 | 1.14 | 25 | 0.09 | 0.09 | 0.07 | 31 | 1.13 | 1.12 | 1.10 | 33 | 0.08 | yes | the window of the previous time point |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.97 | 1.95 | 1.93 | 26 | 0.10 | 0.10 | 0.08 | 32 | 2.03 | 2.03 | 2.00 | 38 | 0.05 | yes | a comparison between the LET and the join |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | 1.05 | 1.04 | 1.02 | 25 | 0.09 | 0.09 | 0.07 | 31 | 1.02 | 1.02 | 1.00 | 33 | 0.09 | yes | a LET that permutes the window's columns |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 2.06 | 2.05 | 2.03 | 19 | 0.14 | 0.14 | 0.12 | 30 | 2.30 | 2.28 | 2.26 | 31 | 0.07 | yes | a use that permutes the LET's parameters: the bound variable is the first column |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 0.75 | 0.74 | 0.57 | 18 | 0.68 | 0.68 | 0.53 | 27 | 0.70 | 0.70 | 0.54 | 26 | 0.91 | yes | the same, changing fast |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | 1.54 | 1.54 | 1.52 | 17 | 0.17 | 0.17 | 0.15 | 30 | 1.61 | 1.61 | 1.59 | 29 | 0.11 | yes | uses in both orders |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.73 | 2.73 | 2.71 | 30 | 0.13 | 0.13 | 0.11 | 33 | 2.78 | 2.78 | 2.76 | 47 | 0.05 | yes | an anti-join that removes few tuples, in the LET's body |
| state-neg-f | fast | `LET r(x,y) = (ONCE[0,4] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 0.64 | 0.63 | 0.46 | 19 | 0.58 | 0.58 | 0.43 | 27 | 0.63 | 0.63 | 0.47 | 26 | 0.91 | yes | the same, changing fast |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 3.01 | 2.96 | 2.94 | 31 | 0.18 | 0.18 | 0.16 | 37 | 3.08 | 3.07 | 3.05 | 45 | 0.06 | yes | an anti-join with a small window |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | 1.16 | 1.16 | 1.14 | 24 | 0.09 | 0.09 | 0.07 | 31 | 1.12 | 1.11 | 1.09 | 33 | 0.08 | yes | the anti-join in the same conjunction as the join |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | 1.62 | 1.61 | 1.59 | 28 | 0.68 | 0.68 | 0.66 | 39 | 1.61 | 1.60 | 1.58 | 35 | 0.42 | yes | nested joins: two large windows in the LET's body |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | 1.65 | 1.62 | 1.60 | 18 | 1.01 | 1.01 | 0.99 | 29 | 1.63 | 1.61 | 1.60 | 26 | 0.61 | yes | two large windows joined: both sides are the result's size |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | 0.94 | 0.94 | 0.82 | 19 | 0.89 | 0.89 | 0.79 | 28 | 0.94 | 0.94 | 0.85 | 27 | 0.94 | yes | the same, changing fast |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 3.60 | 3.59 | 3.57 | 21 | 0.21 | 0.21 | 0.19 | 35 | 3.56 | 3.54 | 3.52 | 29 | 0.06 | yes | two large windows and a few events |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | 0.71 | 0.71 | 0.69 | 18 | 0.62 | 0.62 | 0.60 | 31 | 0.73 | 0.73 | 0.71 | 25 | 0.88 | yes | a triangle over windows: the closing step probes two of them |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.77 | 2.75 | 2.73 | 34 | 0.09 | 0.09 | 0.07 | 30 | 2.74 | 2.73 | 2.71 | 45 | 0.03 | yes | a state kept by a recursive definition |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | 2.52 | 2.51 | 2.46 | 61 | 0.37 | 0.37 | 0.33 | 58 | 2.48 | 2.48 | 2.43 | 75 | 0.15 | yes | the same with 100 insertions per time point |
| state-alt | alt | `(ONCE[0,49] A(x,y)) AND B(y,z)` | 1.18 | 1.17 | 1.08 | 30 | 0.96 | 0.96 | 0.88 | 37 | 1.12 | 1.12 | 1.04 | 37 | 0.82 | yes | 400 tuples enter at every second time point, none at the others |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.50 | 0.50 | 0.41 | 29 | 0.52 | 0.52 | 0.44 | 38 | 0.50 | 0.50 | 0.42 | 36 | 1.04 | yes | the same with two uses and no event that probes them: an index is a pure loss |
| state-jitter | jitter | `LET r(x,y) = ONCE[0,33] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.70 | 0.70 | 0.63 | 15 | 0.49 | 0.49 | 0.43 | 24 | 0.69 | 0.69 | 0.63 | 23 | 0.70 | yes | the change varies around the rate at which an index pays |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | 0.98 | 0.98 | 0.68 | 116 | 0.93 | 0.93 | 0.67 | 116 | 0.97 | 0.97 | 0.70 | 115 | 0.94 | yes | 300 tuples per time point that are nearly all in the window already |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | 0.82 | 0.82 | 0.53 | 103 | 0.79 | 0.79 | 0.54 | 120 | 0.82 | 0.82 | 0.56 | 120 | 0.97 | yes | the same, selected by an event |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.11 | 3.11 | 3.09 | 19 | 0.17 | 0.17 | 0.15 | 33 | 3.41 | 3.41 | 3.39 | 32 | 0.05 | yes | the first column of a window: 10 of 3000 tuples change |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.09 | 3.09 | 3.07 | 19 | 0.17 | 0.17 | 0.15 | 31 | 3.50 | 3.45 | 3.43 | 32 | 0.05 | yes | the same, negated |
| state-notex-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 0.82 | 0.82 | 0.64 | 18 | 0.81 | 0.80 | 0.66 | 26 | 0.80 | 0.79 | 0.64 | 25 | 0.99 | yes | the same, changing fast |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.72 | 2.72 | 2.70 | 18 | 0.17 | 0.16 | 0.14 | 33 | 3.07 | 3.07 | 3.05 | 31 | 0.06 | yes | the first column of the tuples that satisfy a comparison: a derived table of a derived table |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 1.99 | 1.99 | 1.97 | 20 | 0.14 | 0.14 | 0.12 | 30 | 2.26 | 2.25 | 2.23 | 34 | 0.07 | yes | an assignment between the LET and the join |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | - | - | - | 0.14 | 0.14 | 0.12 | 38 | timeout | - | - | - | - | yes | derived tables and no event that probes them |

## verimon against verimon/prev

| | verimon/prev | verimon |
|---|---|---|
| ok | 394 | 395 |
| timeout | 1 | 0 |
| refused | 0 | 0 |
| unmonitorable | 0 | 0 |
| error | 0 | 0 |

Over the 394 formulas both finish: geometric mean of verimon/verimon/prev = **0.88**, median 1.00, 239 where verimon is faster, 361 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/prev = **0.88**, median 0.99.
Peak RSS: geometric mean of verimon/verimon/prev = **1.01**, median 1.02, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: none

### By family

| family | n | both ok | geomean verimon/verimon/prev | min | max | CPU | RSS | verimon/prev timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.99 | 0.95 | 1.03 | 0.99 | 1.02 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 1.01 | 0.99 | 1.03 | 1.00 | 1.02 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.95 | 0.83 | 1.03 | 0.94 | 1.02 | 0 | 0 | 0 |
| andnot | 8 | 8 | 1.00 | 0.98 | 1.01 | 0.99 | 1.02 | 0 | 0 | 0 |
| rel | 8 | 8 | 1.00 | 0.98 | 1.03 | 1.00 | 1.01 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.99 | 0.97 | 1.01 | 0.99 | 1.02 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.99 | 0.97 | 1.01 | 0.99 | 1.02 | 0 | 0 | 0 |
| once | 16 | 16 | 1.00 | 0.97 | 1.01 | 1.00 | 1.01 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.99 | 0.98 | 1.00 | 0.99 | 1.02 | 0 | 0 | 0 |
| since | 13 | 13 | 0.99 | 0.97 | 1.02 | 0.99 | 1.01 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.99 | 0.95 | 1.01 | 0.99 | 1.02 | 0 | 0 | 0 |
| until | 6 | 6 | 0.99 | 0.97 | 1.02 | 0.99 | 1.02 | 0 | 0 | 0 |
| burst | 9 | 9 | 1.00 | 0.98 | 1.02 | 1.00 | 1.01 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.94 | 0.56 | 1.00 | 0.94 | 1.02 | 0 | 0 | 0 |
| agg | 8 | 8 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 1.01 | 0.96 | 1.03 | 1.01 | 1.02 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 1.00 | 1.00 | 1.02 | 1.00 | 1.02 | 0 | 0 | 0 |
| let | 4 | 4 | 0.98 | 0.96 | 0.99 | 0.98 | 1.02 | 0 | 0 | 0 |
| wide | 8 | 8 | 1.00 | 1.00 | 1.00 | 1.00 | 1.02 | 0 | 0 | 0 |
| long | 12 | 12 | 1.00 | 0.96 | 1.04 | 1.00 | 1.01 | 0 | 0 | 0 |
| policy | 10 | 10 | 1.00 | 0.96 | 1.07 | 1.00 | 1.01 | 0 | 0 | 0 |
| match | 11 | 11 | 0.99 | 0.95 | 1.02 | 0.99 | 1.02 | 0 | 0 | 0 |
| andtrigger | 6 | 6 | 1.00 | 0.99 | 1.01 | 1.00 | 1.02 | 0 | 0 | 0 |
| andrelease | 8 | 8 | 0.99 | 0.98 | 1.00 | 1.00 | 1.01 | 0 | 0 | 0 |
| frz | 30 | 30 | 0.99 | 0.74 | 1.03 | 0.99 | 1.02 | 0 | 0 | 0 |
| frz_rw | 11 | 11 | 0.99 | 0.96 | 1.02 | 0.99 | 1.02 | 0 | 0 | 0 |
| restrict | 9 | 9 | 0.98 | 0.96 | 1.02 | 0.98 | 1.02 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.99 | 0.96 | 1.00 | 0.99 | 0.99 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.98 | 0.96 | 1.01 | 0.98 | 1.02 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.99 | 0.96 | 1.02 | 0.99 | 1.01 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 1.01 | 0.98 | 1.06 | 1.01 | 1.02 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 1.00 | 0.96 | 1.02 | 1.00 | 1.02 | 0 | 0 | 0 |
| probe | 7 | 7 | 1.00 | 0.99 | 1.01 | 1.00 | 1.01 | 0 | 0 | 0 |
| letrec | 22 | 22 | 0.92 | 0.64 | 1.02 | 0.92 | 1.01 | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.99 | 0.98 | 1.01 | 0.99 | 1.02 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.99 | 0.97 | 1.02 | 0.99 | 1.02 | 0 | 0 | 0 |
| state | 38 | 37 | 0.27 | 0.04 | 1.08 | 0.27 | 0.98 | 1 | 0 | 0 |

### Where verimon is slowest relative to verimon/prev

| name | log | formula | verimon/prev s | verimon s | ratio |
|---|---|---|---|---|---|
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.50 | 0.54 | 1.08 |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 1.31 | 1.40 | 1.07 |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | 0.87 | 0.92 | 1.06 |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.68 | 0.72 | 1.05 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | 2.62 | 2.73 | 1.04 |
| rel-const | base | `A(x,y) AND x < 20` | 0.19 | 0.20 | 1.03 |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.05 | 0.06 | 1.03 |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | 0.96 | 0.99 | 1.03 |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.35 | 0.37 | 1.03 |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 0.73 | 0.76 | 1.03 |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 1.03 |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.16 | 0.16 | 1.03 |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 0.37 | 0.38 | 1.03 |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | 0.89 | 0.91 | 1.03 |
| order-window | tp250 | `(ONCE[0,20] A(x,y)) AND (ONCE[0,20] B(y,z)) AND C(x)` | 0.11 | 0.11 | 1.03 |

### Where verimon is fastest relative to verimon/prev

| name | log | formula | verimon/prev s | verimon s | ratio |
|---|---|---|---|---|---|
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.02 | 0.09 | 0.04 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 3.45 | 0.17 | 0.05 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 3.50 | 0.17 | 0.05 |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.97 | 0.17 | 0.06 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.27 | 0.13 | 0.06 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.81 | 0.11 | 0.06 |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 2.13 | 0.15 | 0.07 |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 2.30 | 0.17 | 0.07 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 2.34 | 0.18 | 0.08 |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 1.50 | 0.14 | 0.09 |

### Timeouts, refusals and errors

| name | log | formula | verimon/prev | verimon |
|---|---|---|---|---|
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.15 s |

### All formulas against verimon/prev

The best of the repetitions of the runs that have both; ratio is that of the CPU times.

| name | verimon/prev s | CPU s | MB | verimon s | CPU s | MB | ratio | agree |
|---|---|---|---|---|---|---|---|---|
| join-both | 0.30 | 0.300 | 21 | 0.29 | 0.293 | 22 | 0.98 | yes |
| join-one | 0.39 | 0.381 | 21 | 0.37 | 0.370 | 22 | 0.97 | yes |
| join-swap | 0.35 | 0.349 | 21 | 0.37 | 0.352 | 22 | 1.01 | yes |
| join-first | 0.41 | 0.409 | 21 | 0.41 | 0.405 | 22 | 0.99 | yes |
| join-chain3 | 0.34 | 0.335 | 21 | 0.33 | 0.329 | 22 | 0.98 | yes |
| join-chain4 | 0.41 | 0.408 | 21 | 0.40 | 0.403 | 22 | 0.99 | yes |
| join-ternary | 0.25 | 0.252 | 21 | 0.26 | 0.255 | 21 | 1.01 | yes |
| join-self3 | 0.16 | 0.155 | 20 | 0.15 | 0.151 | 20 | 0.98 | yes |
| join-star | 0.32 | 0.316 | 21 | 0.32 | 0.315 | 22 | 1.00 | yes |
| join-rate10 | 0.10 | 0.100 | 20 | 0.10 | 0.099 | 21 | 0.99 | yes |
| join-rate40 | 0.37 | 0.364 | 21 | 0.38 | 0.370 | 22 | 1.02 | yes |
| join-rate80 | 0.77 | 0.774 | 21 | 0.78 | 0.778 | 22 | 1.01 | yes |
| join-dom50 | 0.40 | 0.397 | 21 | 0.40 | 0.397 | 22 | 1.00 | yes |
| join-dom1000 | 0.35 | 0.344 | 21 | 0.34 | 0.342 | 22 | 0.99 | yes |
| tri-base | 0.50 | 0.501 | 21 | 0.42 | 0.413 | 22 | 0.83 | yes |
| tri-dom50 | 0.53 | 0.529 | 21 | 0.45 | 0.441 | 22 | 0.83 | yes |
| tri-uni | 0.16 | 0.163 | 28 | 0.16 | 0.163 | 28 | 1.00 | yes |
| tri-skew | 0.30 | 0.300 | 30 | 0.31 | 0.307 | 30 | 1.02 | yes |
| cyc4-dom50 | 0.56 | 0.560 | 21 | 0.50 | 0.501 | 22 | 0.89 | yes |
| cyc4-uni | 0.59 | 0.589 | 31 | 0.60 | 0.598 | 32 | 1.02 | yes |
| order-cross | 0.06 | 0.059 | 21 | 0.06 | 0.057 | 21 | 0.97 | yes |
| order-window | 0.11 | 0.109 | 23 | 0.11 | 0.112 | 24 | 1.03 | yes |
| andnot-both | 0.32 | 0.320 | 21 | 0.32 | 0.319 | 22 | 1.00 | yes |
| andnot-one | 0.24 | 0.243 | 21 | 0.24 | 0.242 | 21 | 1.00 | yes |
| andnot-swap | 0.37 | 0.367 | 21 | 0.37 | 0.365 | 22 | 0.99 | yes |
| andnot-exists | 0.38 | 0.383 | 21 | 0.37 | 0.374 | 22 | 0.98 | yes |
| andnot-wide | 0.22 | 0.221 | 21 | 0.22 | 0.222 | 21 | 1.00 | yes |
| andnot-chain | 0.39 | 0.388 | 21 | 0.39 | 0.390 | 22 | 1.01 | yes |
| andnot-dom50 | 0.32 | 0.316 | 21 | 0.31 | 0.313 | 22 | 0.99 | yes |
| andnot-dom1000 | 0.32 | 0.315 | 21 | 0.31 | 0.314 | 22 | 1.00 | yes |
| rel-lt | 0.21 | 0.209 | 21 | 0.21 | 0.213 | 21 | 1.02 | yes |
| rel-eq | 0.19 | 0.189 | 21 | 0.19 | 0.186 | 21 | 0.98 | yes |
| rel-const | 0.19 | 0.193 | 21 | 0.20 | 0.199 | 21 | 1.03 | yes |
| rel-notlt | 0.22 | 0.215 | 21 | 0.21 | 0.213 | 21 | 0.99 | yes |
| rel-assign | 0.26 | 0.259 | 21 | 0.26 | 0.260 | 21 | 1.01 | yes |
| rel-assign2 | 0.35 | 0.348 | 22 | 0.35 | 0.347 | 22 | 1.00 | yes |
| rel-joinlt | 0.33 | 0.334 | 21 | 0.33 | 0.334 | 22 | 1.00 | yes |
| rel-two | 0.20 | 0.204 | 21 | 0.20 | 0.204 | 21 | 1.00 | yes |
| or-plain | 0.35 | 0.347 | 21 | 0.35 | 0.348 | 21 | 1.00 | yes |
| or-filtered | 0.33 | 0.329 | 21 | 0.34 | 0.332 | 21 | 1.01 | yes |
| exists-one | 0.27 | 0.268 | 21 | 0.27 | 0.266 | 21 | 0.99 | yes |
| exists-join | 0.32 | 0.320 | 21 | 0.32 | 0.318 | 22 | 0.99 | yes |
| exists-guard | 0.34 | 0.342 | 21 | 0.33 | 0.330 | 22 | 0.96 | yes |
| exists-wide | 0.24 | 0.237 | 21 | 0.23 | 0.232 | 22 | 0.98 | yes |
| prev-unary | 0.12 | 0.120 | 20 | 0.12 | 0.120 | 20 | 1.00 | yes |
| next-unary | 0.12 | 0.119 | 20 | 0.12 | 0.120 | 20 | 1.01 | yes |
| prev-join | 0.28 | 0.278 | 21 | 0.27 | 0.273 | 22 | 0.98 | yes |
| next-join | 0.28 | 0.276 | 21 | 0.28 | 0.276 | 22 | 1.00 | yes |
| prev-first | 0.25 | 0.249 | 22 | 0.24 | 0.244 | 22 | 0.98 | yes |
| prev-join3 | 0.31 | 0.313 | 21 | 0.30 | 0.303 | 22 | 0.97 | yes |
| prev-burst | 0.27 | 0.274 | 21 | 0.27 | 0.271 | 22 | 0.99 | yes |
| next-burst | 0.28 | 0.275 | 21 | 0.27 | 0.271 | 22 | 0.99 | yes |
| once-raw0 | 0.14 | 0.136 | 20 | 0.14 | 0.137 | 20 | 1.01 | yes |
| once-raw5 | 0.19 | 0.186 | 21 | 0.19 | 0.184 | 21 | 0.99 | yes |
| once-raw20 | 0.23 | 0.227 | 21 | 0.23 | 0.226 | 22 | 1.00 | yes |
| once-g1 | 0.49 | 0.487 | 22 | 0.49 | 0.484 | 22 | 1.00 | yes |
| once-g5 | 0.60 | 0.600 | 22 | 0.60 | 0.597 | 22 | 1.00 | yes |
| once-g50 | 0.97 | 0.965 | 24 | 0.96 | 0.959 | 25 | 0.99 | yes |
| once-g500 | 1.85 | 1.833 | 43 | 1.79 | 1.786 | 44 | 0.97 | yes |
| once-g2000 | 1.58 | 1.571 | 93 | 1.53 | 1.530 | 94 | 0.97 | yes |
| once-first5 | 0.56 | 0.551 | 22 | 0.56 | 0.556 | 22 | 1.01 | yes |
| once-first50 | 0.86 | 0.860 | 25 | 0.86 | 0.862 | 25 | 1.00 | yes |
| once-first500 | 1.59 | 1.578 | 45 | 1.57 | 1.561 | 45 | 0.99 | yes |
| once-lb5 | 0.92 | 0.924 | 23 | 0.93 | 0.931 | 24 | 1.01 | yes |
| once-lb500 | 0.86 | 0.856 | 34 | 0.86 | 0.861 | 34 | 1.01 | yes |
| once-inf | 1.10 | 1.098 | 93 | 1.11 | 1.111 | 93 | 1.01 | yes |
| once-infnot | 0.87 | 0.867 | 93 | 0.88 | 0.876 | 90 | 1.01 | yes |
| once-half | 0.92 | 0.921 | 25 | 0.90 | 0.895 | 25 | 0.97 | yes |
| onceex-5 | 0.45 | 0.446 | 21 | 0.44 | 0.443 | 22 | 0.99 | yes |
| onceex-20 | 0.43 | 0.428 | 22 | 0.43 | 0.430 | 23 | 1.00 | yes |
| onceex-50 | 0.42 | 0.418 | 22 | 0.42 | 0.416 | 23 | 0.99 | yes |
| onceex-not5 | 0.44 | 0.442 | 22 | 0.44 | 0.440 | 22 | 1.00 | yes |
| onceex-not50 | 0.40 | 0.403 | 22 | 0.41 | 0.407 | 23 | 1.01 | yes |
| once-rate10 | 0.16 | 0.163 | 22 | 0.16 | 0.160 | 22 | 0.98 | yes |
| once-rate80 | 1.70 | 1.694 | 25 | 1.68 | 1.681 | 25 | 0.99 | yes |
| once-dom50 | 0.72 | 0.722 | 23 | 0.72 | 0.715 | 23 | 0.99 | yes |
| once-dom1000 | 0.69 | 0.693 | 23 | 0.70 | 0.689 | 24 | 0.99 | yes |
| since-bb5 | 0.42 | 0.417 | 22 | 0.42 | 0.415 | 22 | 1.00 | yes |
| since-bb50 | 0.46 | 0.456 | 23 | 0.45 | 0.447 | 24 | 0.98 | yes |
| since-bb500 | 0.46 | 0.457 | 33 | 0.45 | 0.454 | 33 | 0.99 | yes |
| since-u5 | 0.49 | 0.485 | 22 | 0.49 | 0.485 | 22 | 1.00 | yes |
| since-u50 | 0.51 | 0.510 | 23 | 0.51 | 0.505 | 23 | 0.99 | yes |
| since-u500 | 0.53 | 0.525 | 33 | 0.52 | 0.516 | 34 | 0.98 | yes |
| since-nu5 | 0.82 | 0.816 | 23 | 0.81 | 0.810 | 23 | 0.99 | yes |
| since-nu50 | 0.91 | 0.909 | 24 | 0.91 | 0.908 | 24 | 1.00 | yes |
| since-nu500 | 0.95 | 0.951 | 34 | 0.95 | 0.952 | 34 | 1.00 | yes |
| since-nb5 | 0.74 | 0.736 | 22 | 0.76 | 0.751 | 23 | 1.02 | yes |
| since-nb20 | 1.13 | 1.124 | 23 | 1.15 | 1.146 | 24 | 1.02 | yes |
| since-lb | 0.55 | 0.551 | 35 | 0.54 | 0.534 | 35 | 0.97 | yes |
| since-inf | 0.40 | 0.398 | 54 | 0.39 | 0.393 | 55 | 0.99 | yes |
| ev-g1 | 0.49 | 0.488 | 21 | 0.49 | 0.487 | 22 | 1.00 | yes |
| ev-g20 | 0.80 | 0.796 | 24 | 0.80 | 0.795 | 24 | 1.00 | yes |
| ev-g500 | 1.88 | 1.868 | 55 | 1.83 | 1.827 | 57 | 0.98 | yes |
| ev-n1 | 0.53 | 0.532 | 22 | 0.53 | 0.532 | 22 | 1.00 | yes |
| ev-n20 | 0.85 | 0.851 | 24 | 0.85 | 0.844 | 25 | 0.99 | yes |
| ev-n500 | 1.93 | 1.910 | 55 | 1.83 | 1.829 | 56 | 0.96 | yes |
| ev-raw5 | 0.18 | 0.183 | 21 | 0.18 | 0.184 | 21 | 1.00 | yes |
| ev-exists20 | 0.44 | 0.435 | 22 | 0.43 | 0.432 | 22 | 0.99 | yes |
| until-bb5 | 0.43 | 0.425 | 21 | 0.43 | 0.433 | 22 | 1.02 | yes |
| until-bb50 | 0.48 | 0.479 | 24 | 0.47 | 0.466 | 24 | 0.97 | yes |
| until-bb500 | 0.47 | 0.474 | 38 | 0.47 | 0.472 | 38 | 1.00 | yes |
| until-u5 | 0.44 | 0.442 | 22 | 0.43 | 0.433 | 22 | 0.98 | yes |
| until-u50 | 0.50 | 0.503 | 25 | 0.50 | 0.496 | 25 | 0.99 | yes |
| until-nu20 | 0.94 | 0.931 | 24 | 0.93 | 0.924 | 24 | 0.99 | yes |
| burst-n0 | 0.78 | 0.774 | 26 | 0.77 | 0.767 | 26 | 0.99 | yes |
| burst-n2 | 1.10 | 1.104 | 30 | 1.10 | 1.097 | 32 | 0.99 | yes |
| burst-n10 | 1.60 | 1.596 | 47 | 1.62 | 1.616 | 46 | 1.01 | yes |
| burst-p2 | 0.30 | 0.296 | 25 | 0.30 | 0.298 | 25 | 1.01 | yes |
| burst-u1 | 0.46 | 0.463 | 24 | 0.46 | 0.462 | 24 | 1.00 | yes |
| burst-u5 | 0.47 | 0.464 | 29 | 0.46 | 0.459 | 29 | 0.99 | yes |
| burst-uu5 | 0.50 | 0.498 | 33 | 0.50 | 0.494 | 34 | 0.99 | yes |
| burst-once5 | 1.27 | 1.267 | 32 | 1.28 | 1.274 | 32 | 1.01 | yes |
| burst-p3 | 0.45 | 0.454 | 32 | 0.45 | 0.450 | 32 | 0.99 | yes |
| nest-oo5 | 0.52 | 0.521 | 22 | 0.52 | 0.516 | 22 | 0.99 | yes |
| nest-oo20 | 1.22 | 1.215 | 23 | 1.22 | 1.213 | 23 | 1.00 | yes |
| nest-oo50 | 2.07 | 2.064 | 24 | 2.06 | 2.056 | 24 | 1.00 | yes |
| nest-oo500 | 0.71 | 0.709 | 23 | 0.40 | 0.396 | 24 | 0.56 | yes |
| nest-eo | 1.27 | 1.262 | 24 | 1.24 | 1.239 | 24 | 0.98 | yes |
| nest-oe | 1.27 | 1.265 | 25 | 1.25 | 1.243 | 25 | 0.98 | yes |
| nest-so | 1.12 | 1.120 | 24 | 1.11 | 1.113 | 25 | 0.99 | yes |
| nest-notso | 0.59 | 0.593 | 23 | 0.59 | 0.590 | 23 | 1.00 | yes |
| nest-notsince | 0.57 | 0.567 | 23 | 0.56 | 0.562 | 23 | 0.99 | yes |
| nest-notuntil | 0.56 | 0.560 | 24 | 0.56 | 0.559 | 24 | 1.00 | yes |
| nest-pastfut | 1.37 | 1.370 | 28 | 1.37 | 1.372 | 28 | 1.00 | yes |
| agg-cnt | 0.33 | 0.331 | 22 | 0.33 | 0.331 | 22 | 1.00 | yes |
| agg-sum | 0.33 | 0.327 | 21 | 0.33 | 0.328 | 22 | 1.00 | yes |
| agg-min | 0.31 | 0.312 | 21 | 0.31 | 0.310 | 21 | 1.00 | yes |
| agg-max | 0.31 | 0.310 | 21 | 0.31 | 0.311 | 22 | 1.00 | yes |
| agg-avg | 0.44 | 0.439 | 22 | 0.44 | 0.436 | 22 | 0.99 | yes |
| agg-med | 0.46 | 0.454 | 22 | 0.46 | 0.456 | 22 | 1.00 | yes |
| agg-nogroup | 0.19 | 0.191 | 21 | 0.19 | 0.193 | 21 | 1.01 | yes |
| agg-join | 0.38 | 0.379 | 22 | 0.38 | 0.376 | 22 | 0.99 | yes |
| aggonce-cnt5 | 0.68 | 0.681 | 22 | 0.68 | 0.681 | 23 | 1.00 | yes |
| aggonce-cnt50 | 0.96 | 0.959 | 24 | 0.99 | 0.985 | 24 | 1.03 | yes |
| aggonce-cnt500 | 1.48 | 1.478 | 39 | 1.50 | 1.495 | 40 | 1.01 | yes |
| aggonce-sum5 | 0.67 | 0.671 | 22 | 0.68 | 0.677 | 22 | 1.01 | yes |
| aggonce-sum50 | 0.98 | 0.978 | 24 | 0.97 | 0.966 | 24 | 0.99 | yes |
| aggonce-sum500 | 1.44 | 1.434 | 39 | 1.45 | 1.448 | 40 | 1.01 | yes |
| aggonce-min5 | 0.83 | 0.827 | 23 | 0.84 | 0.837 | 23 | 1.01 | yes |
| aggonce-min50 | 1.20 | 1.198 | 25 | 1.15 | 1.144 | 26 | 0.95 | yes |
| aggonce-max50 | 1.17 | 1.163 | 25 | 1.17 | 1.169 | 26 | 1.01 | yes |
| aggonce-avg5 | 1.10 | 1.094 | 22 | 1.10 | 1.099 | 23 | 1.00 | yes |
| aggonce-avg50 | 1.66 | 1.659 | 25 | 1.68 | 1.677 | 25 | 1.01 | yes |
| aggonce-med5 | 1.36 | 1.353 | 23 | 1.36 | 1.353 | 23 | 1.00 | yes |
| aggonce-med20 | 1.93 | 1.922 | 24 | 1.96 | 1.949 | 24 | 1.01 | yes |
| aggonce-c5 | 0.15 | 0.148 | 21 | 0.15 | 0.149 | 21 | 1.01 | yes |
| aggonce-c50 | 0.16 | 0.164 | 22 | 0.17 | 0.166 | 22 | 1.01 | yes |
| aggonce-c500 | 0.16 | 0.158 | 23 | 0.16 | 0.163 | 24 | 1.03 | yes |
| aggonce-c2000 | 0.15 | 0.154 | 27 | 0.16 | 0.157 | 27 | 1.02 | yes |
| aggonce-wide | 0.30 | 0.295 | 22 | 0.30 | 0.297 | 22 | 1.01 | yes |
| aggonce-rate10 | 0.35 | 0.354 | 22 | 0.36 | 0.357 | 23 | 1.01 | yes |
| aggonce-rate80 | 1.49 | 1.475 | 24 | 1.47 | 1.459 | 25 | 0.99 | yes |
| aggonce-dom50 | 0.54 | 0.539 | 23 | 0.54 | 0.537 | 23 | 1.00 | yes |
| aggonce-dom1000 | 1.86 | 1.800 | 24 | 1.82 | 1.805 | 24 | 1.00 | yes |
| aggev-cnt5 | 0.82 | 0.822 | 22 | 0.83 | 0.825 | 23 | 1.00 | yes |
| aggev-sum20 | 1.02 | 1.017 | 23 | 1.04 | 1.033 | 23 | 1.02 | yes |
| aggguard-cnt | 0.45 | 0.452 | 22 | 0.45 | 0.450 | 22 | 0.99 | yes |
| aggguard-sum | 0.74 | 0.731 | 23 | 0.73 | 0.733 | 24 | 1.00 | yes |
| aggguard-not | 1.03 | 1.031 | 23 | 1.04 | 1.031 | 24 | 1.00 | yes |
| let-once | 0.31 | 0.314 | 22 | 0.31 | 0.309 | 22 | 0.99 | yes |
| let-twice | 0.33 | 0.328 | 22 | 0.32 | 0.322 | 22 | 0.98 | yes |
| let-neg | 0.39 | 0.379 | 21 | 0.37 | 0.370 | 22 | 0.98 | yes |
| let-nested | 0.40 | 0.397 | 21 | 0.40 | 0.395 | 22 | 1.00 | yes |
| wide-once5 | 0.20 | 0.203 | 22 | 0.20 | 0.203 | 21 | 1.00 | yes |
| wide-once50 | 0.26 | 0.261 | 23 | 0.26 | 0.259 | 23 | 0.99 | yes |
| wide-once500 | 0.40 | 0.404 | 28 | 0.40 | 0.402 | 29 | 1.00 | yes |
| wide-first | 0.26 | 0.258 | 22 | 0.26 | 0.261 | 23 | 1.01 | yes |
| wide-ev | 0.23 | 0.229 | 22 | 0.23 | 0.229 | 22 | 1.00 | yes |
| wide-since | 0.17 | 0.173 | 22 | 0.17 | 0.173 | 22 | 1.00 | yes |
| wide-until | 0.18 | 0.183 | 21 | 0.18 | 0.182 | 22 | 1.00 | yes |
| wide-oncejoin | 0.46 | 0.461 | 22 | 0.46 | 0.461 | 22 | 1.00 | yes |
| long-g10 | 0.57 | 0.574 | 22 | 0.57 | 0.570 | 22 | 0.99 | yes |
| long-g100 | 0.84 | 0.837 | 23 | 0.83 | 0.827 | 23 | 0.99 | yes |
| long-g1000 | 1.60 | 1.595 | 31 | 1.62 | 1.599 | 32 | 1.00 | yes |
| long-g10000 | 1.73 | 1.706 | 96 | 1.78 | 1.697 | 97 | 0.99 | yes |
| long-first100 | 0.88 | 0.873 | 23 | 0.88 | 0.877 | 23 | 1.01 | yes |
| long-first10000 | 1.55 | 1.543 | 95 | 1.49 | 1.484 | 96 | 0.96 | yes |
| long-ev100 | 1.04 | 1.037 | 24 | 1.03 | 1.026 | 24 | 0.99 | yes |
| long-ev1000 | 1.90 | 1.899 | 37 | 1.89 | 1.881 | 38 | 0.99 | yes |
| long-since100 | 0.46 | 0.463 | 22 | 0.47 | 0.467 | 22 | 1.01 | yes |
| long-cnt100 | 0.30 | 0.302 | 22 | 0.30 | 0.297 | 22 | 0.98 | yes |
| long-cnt10000 | 0.29 | 0.287 | 34 | 0.29 | 0.294 | 35 | 1.02 | yes |
| long-sum100 | 2.62 | 2.617 | 23 | 2.73 | 2.721 | 24 | 1.04 | yes |
| pol-p2 | 0.32 | 0.323 | 22 | 0.32 | 0.320 | 22 | 0.99 | yes |
| pol-p3 | 0.51 | 0.508 | 23 | 0.49 | 0.489 | 23 | 0.96 | yes |
| pol-unmatched | 1.25 | 1.251 | 24 | 1.25 | 1.246 | 25 | 1.00 | yes |
| pol-chain | 0.71 | 0.706 | 22 | 0.70 | 0.694 | 22 | 0.98 | yes |
| pol-threshold | 0.67 | 0.668 | 24 | 0.65 | 0.648 | 25 | 0.97 | yes |
| pol-sumfilter | 0.68 | 0.682 | 25 | 0.72 | 0.715 | 25 | 1.05 | yes |
| pol-repeat | 0.59 | 0.588 | 23 | 0.59 | 0.583 | 23 | 0.99 | yes |
| pol-sincefut | 1.29 | 1.286 | 28 | 1.32 | 1.314 | 28 | 1.02 | yes |
| pol-sincefutb | 1.31 | 1.301 | 45 | 1.40 | 1.404 | 42 | 1.08 | yes |
| pol-let | 0.37 | 0.372 | 22 | 0.37 | 0.367 | 22 | 0.99 | yes |
| match-p1 | 0.35 | 0.337 | 21 | 0.33 | 0.323 | 22 | 0.96 | yes |
| match-p50 | 0.36 | 0.360 | 22 | 0.36 | 0.361 | 22 | 1.00 | yes |
| match-palt | 0.44 | 0.431 | 22 | 0.45 | 0.438 | 22 | 1.02 | yes |
| match-pseq | 0.38 | 0.373 | 21 | 0.37 | 0.365 | 22 | 0.98 | yes |
| match-pstar | 0.47 | 0.467 | 22 | 0.47 | 0.464 | 22 | 1.00 | yes |
| match-f1 | 0.35 | 0.353 | 22 | 0.35 | 0.353 | 23 | 1.00 | yes |
| match-falt | 0.51 | 0.500 | 22 | 0.52 | 0.496 | 23 | 0.99 | yes |
| match-fseq | 0.37 | 0.362 | 22 | 0.35 | 0.353 | 23 | 0.98 | yes |
| match-fburst | 0.59 | 0.584 | 27 | 0.58 | 0.575 | 29 | 0.98 | yes |
| match-pnarrow | 0.30 | 0.295 | 21 | 0.29 | 0.292 | 22 | 0.99 | yes |
| match-pcnt | 0.14 | 0.136 | 20 | 0.14 | 0.137 | 21 | 1.01 | yes |
| atrig-5 | 0.39 | 0.391 | 21 | 0.39 | 0.389 | 22 | 0.99 | yes |
| atrig-50 | 0.41 | 0.408 | 23 | 0.41 | 0.413 | 24 | 1.01 | yes |
| atrig-lb | 0.62 | 0.616 | 22 | 0.62 | 0.617 | 23 | 1.00 | yes |
| atrig-inf | 0.41 | 0.405 | 55 | 0.40 | 0.402 | 55 | 0.99 | yes |
| atrig-narrow | 0.42 | 0.423 | 21 | 0.42 | 0.423 | 22 | 1.00 | yes |
| atrig-hist | 0.28 | 0.275 | 22 | 0.27 | 0.272 | 22 | 0.99 | yes |
| arel-5 | 0.41 | 0.399 | 22 | 0.41 | 0.403 | 22 | 1.01 | yes |
| arel-20 | 0.44 | 0.436 | 23 | 0.43 | 0.434 | 23 | 0.99 | yes |
| arel-lb | 0.64 | 0.640 | 23 | 0.64 | 0.641 | 23 | 1.00 | yes |
| arel-narrow | 0.45 | 0.453 | 22 | 0.45 | 0.445 | 23 | 0.98 | yes |
| arel-b5 | 0.37 | 0.368 | 22 | 0.37 | 0.369 | 22 | 1.00 | yes |
| arel-neg | 0.93 | 0.930 | 99 | 0.92 | 0.919 | 99 | 0.99 | yes |
| arel-alpha | 0.98 | 0.969 | 24 | 0.97 | 0.969 | 24 | 1.00 | yes |
| arel-always | 0.29 | 0.286 | 22 | 0.28 | 0.283 | 23 | 0.99 | yes |
| frz-now | 0.03 | 0.025 | 20 | 0.03 | 0.025 | 20 | 1.00 | yes |
| frz-once5 | 0.05 | 0.054 | 21 | 0.06 | 0.056 | 22 | 1.03 | yes |
| frz-once20 | 0.08 | 0.082 | 23 | 0.08 | 0.084 | 23 | 1.02 | yes |
| frz-once100 | 0.19 | 0.190 | 27 | 0.14 | 0.140 | 28 | 0.74 | yes |
| frz-onceinf | 0.14 | 0.144 | 32 | 0.14 | 0.135 | 31 | 0.94 | yes |
| frz-oncelb | 0.06 | 0.062 | 22 | 0.06 | 0.064 | 22 | 1.02 | yes |
| frz-prev | 0.03 | 0.026 | 20 | 0.03 | 0.025 | 20 | 0.97 | yes |
| frz-sincelb | 0.05 | 0.048 | 22 | 0.05 | 0.047 | 22 | 1.00 | yes |
| frz-evlb | 0.06 | 0.058 | 21 | 0.06 | 0.058 | 22 | 1.01 | yes |
| frz-untillb | 0.03 | 0.034 | 21 | 0.04 | 0.035 | 21 | 1.01 | yes |
| frz-lagphi | 0.09 | 0.087 | 24 | 0.08 | 0.084 | 25 | 0.98 | yes |
| frz-neglag | 0.19 | 0.189 | 27 | 0.18 | 0.183 | 28 | 0.97 | yes |
| frz-sincelag | 0.15 | 0.153 | 26 | 0.16 | 0.155 | 26 | 1.01 | yes |
| frz-neglag30 | 0.09 | 0.088 | 25 | 0.09 | 0.085 | 26 | 0.97 | yes |
| frz-sincelag30 | 0.19 | 0.188 | 27 | 0.19 | 0.186 | 27 | 0.99 | yes |
| frz-next | 0.03 | 0.025 | 20 | 0.03 | 0.024 | 20 | 0.96 | yes |
| frz-ev5 | 0.06 | 0.056 | 21 | 0.06 | 0.056 | 22 | 1.00 | yes |
| frz-since | 0.05 | 0.045 | 22 | 0.05 | 0.046 | 22 | 1.02 | yes |
| frz-until | 0.03 | 0.027 | 21 | 0.03 | 0.027 | 21 | 0.98 | yes |
| frz-tbody | 0.05 | 0.050 | 21 | 0.05 | 0.050 | 22 | 1.00 | yes |
| frz-nested | 0.04 | 0.036 | 21 | 0.04 | 0.037 | 21 | 1.01 | yes |
| frz-binary | 0.06 | 0.063 | 22 | 0.06 | 0.062 | 22 | 0.99 | yes |
| frz-agg | 0.08 | 0.075 | 22 | 0.08 | 0.077 | 22 | 1.02 | yes |
| frz-exists | 0.05 | 0.045 | 21 | 0.05 | 0.045 | 21 | 0.99 | yes |
| frz-outer | 0.05 | 0.046 | 21 | 0.05 | 0.046 | 21 | 1.01 | yes |
| frz-len250 | 0.05 | 0.046 | 22 | 0.05 | 0.046 | 22 | 1.01 | yes |
| frz-len1000 | 0.16 | 0.155 | 22 | 0.16 | 0.157 | 23 | 1.01 | yes |
| frz-now250 | 0.02 | 0.016 | 20 | 0.02 | 0.016 | 20 | 0.99 | yes |
| frz-now1000 | 0.04 | 0.042 | 20 | 0.04 | 0.042 | 21 | 1.00 | yes |
| frz-relnest | 0.64 | 0.637 | 33 | 0.63 | 0.634 | 33 | 0.99 | yes |
| frzrw-once | 0.21 | 0.206 | 21 | 0.21 | 0.206 | 21 | 1.00 | yes |
| frzrw-once20 | 0.21 | 0.207 | 21 | 0.21 | 0.212 | 21 | 1.02 | yes |
| frzrw-oncelb | 0.43 | 0.426 | 24 | 0.43 | 0.428 | 24 | 1.00 | yes |
| frzrw-once2 | 0.31 | 0.305 | 21 | 0.30 | 0.303 | 22 | 0.99 | yes |
| frzrw-sincer | 0.21 | 0.206 | 21 | 0.21 | 0.207 | 22 | 1.01 | yes |
| frzrw-sincelb | 0.79 | 0.792 | 22 | 0.79 | 0.785 | 23 | 0.99 | yes |
| frzrw-ev | 0.21 | 0.214 | 21 | 0.21 | 0.209 | 22 | 0.98 | yes |
| frzrw-untilr | 0.22 | 0.218 | 21 | 0.22 | 0.216 | 22 | 0.99 | yes |
| frzrw-negs | 0.49 | 0.486 | 22 | 0.48 | 0.479 | 22 | 0.99 | yes |
| frzrw-ors | 0.43 | 0.427 | 22 | 0.41 | 0.410 | 22 | 0.96 | yes |
| frzrw-large | 0.55 | 0.551 | 51 | 0.55 | 0.551 | 52 | 1.00 | yes |
| rst-since1 | 0.47 | 0.464 | 22 | 0.46 | 0.456 | 22 | 0.98 | yes |
| rst-until1 | 0.42 | 0.423 | 22 | 0.42 | 0.419 | 22 | 0.99 | yes |
| rst-since1-o | 0.23 | 0.228 | 22 | 0.22 | 0.222 | 22 | 0.97 | yes |
| rst-since1-r | 0.52 | 0.520 | 22 | 0.51 | 0.510 | 22 | 0.98 | yes |
| rst-since0-o | 0.23 | 0.233 | 22 | 0.23 | 0.227 | 22 | 0.98 | yes |
| rst-since0-r | 0.45 | 0.446 | 21 | 0.44 | 0.442 | 22 | 0.99 | yes |
| rst-since0-c | 0.32 | 0.323 | 24 | 0.33 | 0.328 | 25 | 1.02 | yes |
| rst-since0-d | 0.47 | 0.469 | 22 | 0.45 | 0.450 | 22 | 0.96 | yes |
| rst-until0-o | 0.25 | 0.248 | 22 | 0.24 | 0.242 | 22 | 0.98 | yes |
| inf-since | 0.42 | 0.422 | 55 | 0.42 | 0.422 | 55 | 1.00 | yes |
| inf-sincelb | 0.39 | 0.384 | 54 | 0.39 | 0.385 | 54 | 1.00 | yes |
| inf-negsince | 1.34 | 1.341 | 82 | 1.33 | 1.323 | 81 | 0.99 | yes |
| inf-prev | 0.31 | 0.312 | 21 | 0.31 | 0.310 | 22 | 0.99 | yes |
| inf-agg | 1.28 | 1.265 | 95 | 1.23 | 1.227 | 89 | 0.97 | yes |
| der-implies | 0.39 | 0.387 | 22 | 0.38 | 0.378 | 22 | 0.98 | yes |
| der-forall | 0.29 | 0.287 | 21 | 0.28 | 0.279 | 22 | 0.97 | yes |
| der-true | 0.23 | 0.231 | 21 | 0.23 | 0.228 | 21 | 0.99 | yes |
| der-false | 0.32 | 0.313 | 21 | 0.32 | 0.313 | 22 | 1.00 | yes |
| der-guardhist | 0.57 | 0.566 | 22 | 0.57 | 0.567 | 22 | 1.00 | yes |
| der-guardalw | 0.60 | 0.597 | 22 | 0.58 | 0.576 | 22 | 0.96 | yes |
| term-mul | 0.30 | 0.295 | 21 | 0.28 | 0.284 | 21 | 0.96 | yes |
| term-mod | 0.27 | 0.273 | 21 | 0.28 | 0.279 | 21 | 1.02 | yes |
| term-div | 0.28 | 0.277 | 21 | 0.28 | 0.274 | 21 | 0.99 | yes |
| term-neg | 0.27 | 0.271 | 21 | 0.26 | 0.261 | 21 | 0.96 | yes |
| term-i2f | 0.36 | 0.358 | 21 | 0.36 | 0.363 | 21 | 1.01 | yes |
| term-f2i | 0.27 | 0.270 | 21 | 0.28 | 0.275 | 21 | 1.02 | yes |
| term-modfilt | 0.21 | 0.208 | 21 | 0.21 | 0.205 | 21 | 0.98 | yes |
| term-chain | 0.33 | 0.330 | 21 | 0.33 | 0.331 | 22 | 1.00 | yes |
| term-tp | 0.28 | 0.274 | 21 | 0.28 | 0.272 | 21 | 0.99 | yes |
| term-ts | 0.25 | 0.253 | 21 | 0.25 | 0.245 | 21 | 0.97 | yes |
| agg-avgonce | 1.68 | 1.675 | 23 | 1.68 | 1.652 | 24 | 0.99 | yes |
| agg-medonce | 2.46 | 2.434 | 26 | 2.50 | 2.485 | 26 | 1.02 | yes |
| agg-since | 0.70 | 0.700 | 22 | 0.70 | 0.697 | 23 | 1.00 | yes |
| agg-until | 0.66 | 0.662 | 22 | 0.67 | 0.670 | 23 | 1.01 | yes |
| agg-avgev | 1.83 | 1.833 | 23 | 1.85 | 1.850 | 24 | 1.01 | yes |
| agg-minev | 1.29 | 1.283 | 24 | 1.30 | 1.303 | 24 | 1.02 | yes |
| agg-nested | 0.87 | 0.867 | 23 | 0.92 | 0.896 | 23 | 1.03 | yes |
| agg-exists | 0.46 | 0.456 | 22 | 0.46 | 0.459 | 22 | 1.01 | yes |
| agg-empty | 0.21 | 0.210 | 21 | 0.21 | 0.209 | 21 | 0.99 | yes |
| agg-float | 0.67 | 0.664 | 22 | 0.65 | 0.651 | 22 | 0.98 | yes |
| trig-plain | 0.36 | 0.364 | 21 | 0.36 | 0.361 | 22 | 0.99 | yes |
| trig-neg | 0.37 | 0.371 | 21 | 0.37 | 0.368 | 22 | 0.99 | yes |
| trig-inf | 0.35 | 0.352 | 41 | 0.35 | 0.351 | 41 | 1.00 | yes |
| rel-plain | 0.32 | 0.318 | 21 | 0.31 | 0.309 | 22 | 0.97 | yes |
| rel-neg | 0.42 | 0.422 | 22 | 0.42 | 0.418 | 22 | 0.99 | yes |
| lp-reach | 0.24 | 0.235 | 21 | 0.24 | 0.238 | 22 | 1.01 | yes |
| lp-reach5 | 0.24 | 0.236 | 21 | 0.24 | 0.240 | 22 | 1.02 | yes |
| lp-once | 0.44 | 0.435 | 22 | 0.44 | 0.438 | 22 | 1.01 | yes |
| lp-count | 0.39 | 0.390 | 22 | 0.40 | 0.396 | 22 | 1.01 | yes |
| lp-chain | 2.01 | 1.997 | 36 | 2.05 | 2.042 | 34 | 1.02 | yes |
| der-hist5 | 0.30 | 0.292 | 21 | 0.29 | 0.286 | 22 | 0.98 | yes |
| der-hist20 | 0.11 | 0.106 | 21 | 0.11 | 0.106 | 21 | 1.00 | yes |
| der-always5 | 0.29 | 0.291 | 21 | 0.29 | 0.290 | 22 | 1.00 | yes |
| der-equiv | 0.34 | 0.337 | 22 | 0.33 | 0.327 | 22 | 0.97 | yes |
| vm-frztrig | 0.23 | 0.225 | 21 | 0.22 | 0.222 | 22 | 0.99 | yes |
| vm-frzrel | 0.24 | 0.238 | 21 | 0.24 | 0.238 | 22 | 1.00 | yes |
| probe-once50-c | 0.24 | 0.244 | 25 | 0.25 | 0.247 | 25 | 1.01 | yes |
| probe-once-c | 0.15 | 0.154 | 40 | 0.15 | 0.153 | 40 | 0.99 | yes |
| probe-once-b | 0.18 | 0.183 | 40 | 0.18 | 0.184 | 39 | 1.01 | yes |
| probe-once-eq | 0.15 | 0.146 | 34 | 0.15 | 0.147 | 35 | 1.01 | yes |
| probe-since-c | 0.19 | 0.193 | 44 | 0.19 | 0.192 | 45 | 1.00 | yes |
| probe-ev50-c | 0.24 | 0.241 | 24 | 0.24 | 0.244 | 25 | 1.01 | yes |
| probe-let-c | 0.16 | 0.156 | 37 | 0.15 | 0.155 | 40 | 0.99 | yes |
| lr-tc-c100 | 0.02 | 0.024 | 22 | 0.02 | 0.023 | 22 | 0.95 | yes |
| lr-tc-c200 | 0.08 | 0.076 | 28 | 0.08 | 0.076 | 29 | 1.00 | yes |
| lr-tc-c400 | 0.34 | 0.341 | 59 | 0.34 | 0.339 | 59 | 0.99 | yes |
| lr-tc-rand | 0.04 | 0.043 | 24 | 0.04 | 0.043 | 24 | 1.00 | yes |
| lr-tcl-c400 | 0.26 | 0.259 | 46 | 0.26 | 0.258 | 47 | 1.00 | yes |
| lr-tcl-rand | 0.04 | 0.039 | 23 | 0.04 | 0.039 | 24 | 1.00 | yes |
| lr-tc2-c100 | 0.03 | 0.026 | 22 | 0.03 | 0.026 | 22 | 0.98 | yes |
| lr-tc2-rand | 0.05 | 0.048 | 24 | 0.05 | 0.047 | 24 | 0.98 | yes |
| lr-tc2-c400 | 0.38 | 0.380 | 59 | 0.38 | 0.376 | 59 | 0.99 | yes |
| lr-tc2r-c100 | 0.03 | 0.027 | 22 | 0.03 | 0.026 | 22 | 0.98 | yes |
| lr-tc2-iso | 1.09 | 1.080 | 113 | 0.96 | 0.962 | 113 | 0.89 | yes |
| lr-cosucc-c100 | 2.39 | 2.382 | 299 | 2.43 | 2.421 | 300 | 1.02 | yes |
| lr-tc3-c100 | 1.64 | 1.626 | 231 | 1.66 | 1.653 | 231 | 1.02 | yes |
| lr-const-c400 | 0.32 | 0.324 | 55 | 0.33 | 0.323 | 55 | 0.99 | yes |
| lr-const-rand | 0.04 | 0.040 | 23 | 0.04 | 0.040 | 24 | 1.00 | yes |
| lr-tc-grow | 0.01 | 0.011 | 20 | 0.01 | 0.010 | 20 | 0.92 | yes |
| lr-reach-grow | 0.66 | 0.658 | 38 | 0.66 | 0.656 | 37 | 1.00 | yes |
| lr-reach2-grow | 0.65 | 0.654 | 39 | 0.66 | 0.659 | 39 | 1.01 | yes |
| lr-reach1-c4000 | 0.04 | 0.035 | 23 | 0.03 | 0.025 | 23 | 0.70 | yes |
| lr-reach1l-c4000 | 0.04 | 0.036 | 23 | 0.03 | 0.029 | 23 | 0.80 | yes |
| lr-reach1-gchain | 0.32 | 0.319 | 23 | 0.21 | 0.204 | 24 | 0.64 | yes |
| lr-reach1-let | 0.31 | 0.306 | 23 | 0.20 | 0.197 | 23 | 0.64 | yes |
| cstr-once50 | 1.23 | 1.228 | 22 | 1.22 | 1.215 | 23 | 0.99 | yes |
| cstr-once50-in | 1.23 | 1.229 | 22 | 1.21 | 1.204 | 23 | 0.98 | yes |
| cstr-gonce50 | 0.60 | 0.596 | 23 | 0.59 | 0.592 | 24 | 0.99 | yes |
| cstr-since20 | 0.31 | 0.313 | 22 | 0.32 | 0.315 | 22 | 1.01 | yes |
| cstr-until20 | 0.31 | 0.310 | 22 | 0.31 | 0.307 | 22 | 0.99 | yes |
| cstr-burst-u5 | 0.39 | 0.392 | 25 | 0.39 | 0.387 | 25 | 0.99 | yes |
| ceq-once50 | 0.21 | 0.205 | 22 | 0.20 | 0.204 | 22 | 0.99 | yes |
| ceq-once50-in | 0.20 | 0.197 | 21 | 0.19 | 0.194 | 22 | 0.98 | yes |
| ceq-twice50 | 0.13 | 0.126 | 20 | 0.13 | 0.126 | 21 | 1.00 | yes |
| ceq-since20 | 0.20 | 0.201 | 21 | 0.20 | 0.196 | 22 | 0.98 | yes |
| ceq-ev5 | 0.19 | 0.193 | 21 | 0.19 | 0.188 | 22 | 0.98 | yes |
| ceq-join | 0.27 | 0.265 | 21 | 0.26 | 0.257 | 22 | 0.97 | yes |
| ceq-varvar50 | 0.20 | 0.204 | 21 | 0.21 | 0.207 | 22 | 1.02 | yes |
| state-flat | 0.84 | 0.842 | 33 | 0.10 | 0.100 | 31 | 0.12 | yes |
| state-flat-f | 0.53 | 0.531 | 25 | 0.53 | 0.529 | 26 | 1.00 | yes |
| state-flat-m | 0.45 | 0.446 | 28 | 0.44 | 0.437 | 29 | 0.98 | yes |
| state-fraud | 1.50 | 1.491 | 33 | 0.14 | 0.136 | 33 | 0.09 | yes |
| state-fraud-f | 0.65 | 0.650 | 26 | 0.64 | 0.643 | 26 | 0.99 | yes |
| state-fraud-m | 0.63 | 0.624 | 26 | 0.57 | 0.569 | 28 | 0.91 | yes |
| state-ev | 0.84 | 0.839 | 41 | 0.14 | 0.139 | 36 | 0.17 | yes |
| state-since | 0.94 | 0.943 | 37 | 0.14 | 0.139 | 34 | 0.15 | yes |
| state-or | 0.91 | 0.893 | 33 | 0.12 | 0.125 | 31 | 0.14 | yes |
| state-or-f | 0.59 | 0.588 | 25 | 0.60 | 0.594 | 27 | 1.01 | yes |
| state-prev | 0.87 | 0.865 | 33 | 0.10 | 0.096 | 31 | 0.11 | yes |
| state-sel | 1.81 | 1.799 | 39 | 0.11 | 0.108 | 32 | 0.06 | yes |
| state-swap | 0.75 | 0.727 | 33 | 0.10 | 0.097 | 31 | 0.13 | yes |
| state-perm | 2.30 | 2.303 | 32 | 0.17 | 0.171 | 30 | 0.07 | yes |
| state-perm-f | 0.73 | 0.734 | 26 | 0.76 | 0.749 | 27 | 1.02 | yes |
| state-both | 1.58 | 1.573 | 29 | 0.20 | 0.203 | 30 | 0.13 | yes |
| state-neg | 2.27 | 2.245 | 44 | 0.13 | 0.130 | 33 | 0.06 | yes |
| state-neg-f | 0.59 | 0.585 | 26 | 0.58 | 0.584 | 27 | 1.00 | yes |
| state-negwin | 2.34 | 2.323 | 44 | 0.18 | 0.183 | 37 | 0.08 | yes |
| state-negflat | 0.77 | 0.763 | 32 | 0.09 | 0.092 | 31 | 0.12 | yes |
| state-semi | 1.21 | 1.207 | 35 | 0.68 | 0.682 | 39 | 0.56 | yes |
| state-two | 1.46 | 1.457 | 26 | 1.00 | 0.997 | 29 | 0.68 | yes |
| state-two-f | 0.89 | 0.890 | 27 | 0.91 | 0.906 | 28 | 1.02 | yes |
| state-three | 0.42 | 0.420 | 27 | 0.22 | 0.215 | 35 | 0.51 | yes |
| state-tri | 1.30 | 1.298 | 26 | 0.64 | 0.640 | 31 | 0.49 | yes |
| state-letpast | 2.02 | 2.002 | 46 | 0.09 | 0.089 | 30 | 0.04 | yes |
| state-letpast-m | 1.83 | 1.824 | 64 | 0.39 | 0.385 | 58 | 0.21 | yes |
| state-alt | 0.98 | 0.975 | 38 | 0.99 | 0.987 | 37 | 1.01 | yes |
| state-alt-idle | 0.50 | 0.496 | 37 | 0.54 | 0.537 | 38 | 1.08 | yes |
| state-jitter | 0.50 | 0.498 | 24 | 0.50 | 0.500 | 24 | 1.01 | yes |
| state-sat | 0.96 | 0.954 | 115 | 0.96 | 0.954 | 116 | 1.00 | yes |
| state-sat-semi | 0.82 | 0.821 | 117 | 0.81 | 0.811 | 120 | 0.99 | yes |
| state-ex | 3.45 | 3.441 | 32 | 0.17 | 0.166 | 33 | 0.05 | yes |
| state-notex | 3.50 | 3.495 | 32 | 0.17 | 0.171 | 31 | 0.05 | yes |
| state-notex-f | 0.80 | 0.800 | 27 | 0.81 | 0.808 | 26 | 1.01 | yes |
| state-ex-sel | 2.97 | 2.966 | 31 | 0.17 | 0.168 | 33 | 0.06 | yes |
| state-assign | 2.13 | 2.131 | 33 | 0.15 | 0.148 | 30 | 0.07 | yes |
| state-idle-key | timeout | - | - | 0.15 | 0.150 | 38 | - | yes |

## verimon against verimon/ix

| | verimon/ix | verimon |
|---|---|---|
| ok | 395 | 395 |
| timeout | 0 | 0 |
| refused | 0 | 0 |
| unmonitorable | 0 | 0 |
| error | 0 | 0 |

Over the 395 formulas both finish: geometric mean of verimon/verimon/ix = **0.99**, median 1.00, 244 where verimon is faster, 379 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/ix = **0.98**, median 1.00.
Peak RSS: geometric mean of verimon/verimon/ix = **1.00**, median 1.00, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: none

### By family

| family | n | both ok | geomean verimon/verimon/ix | min | max | CPU | RSS | verimon/ix timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.99 | 0.96 | 1.04 | 0.99 | 1.00 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.99 | 0.98 | 1.01 | 0.99 | 1.00 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 1.01 | 0.99 | 1.04 | 1.01 | 1.00 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.99 | 0.96 | 1.01 | 0.99 | 1.00 | 0 | 0 | 0 |
| rel | 8 | 8 | 1.00 | 0.97 | 1.03 | 1.00 | 1.00 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.99 | 0.98 | 1.02 | 0.99 | 1.00 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.99 | 0.97 | 1.00 | 0.99 | 1.00 | 0 | 0 | 0 |
| once | 16 | 16 | 1.00 | 0.98 | 1.02 | 1.00 | 1.00 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 1.00 | 0.99 | 1.00 | 1.00 | 1.00 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 1.00 | 0.99 | 1.01 | 1.00 | 1.00 | 0 | 0 | 0 |
| since | 13 | 13 | 0.99 | 0.95 | 1.03 | 0.99 | 1.00 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.99 | 0.96 | 1.01 | 0.99 | 1.00 | 0 | 0 | 0 |
| until | 6 | 6 | 0.99 | 0.97 | 1.01 | 0.99 | 1.00 | 0 | 0 | 0 |
| burst | 9 | 9 | 1.00 | 0.98 | 1.02 | 1.00 | 1.00 | 0 | 0 | 0 |
| nested | 11 | 11 | 1.00 | 0.97 | 1.02 | 1.00 | 1.00 | 0 | 0 | 0 |
| agg | 8 | 8 | 1.00 | 0.98 | 1.01 | 1.00 | 1.00 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 1.00 | 0.97 | 1.02 | 1.00 | 1.00 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 1.00 | 0.98 | 1.01 | 1.00 | 1.00 | 0 | 0 | 0 |
| let | 4 | 4 | 0.99 | 0.98 | 1.01 | 0.99 | 1.00 | 0 | 0 | 0 |
| wide | 8 | 8 | 1.00 | 0.98 | 1.01 | 0.99 | 1.00 | 0 | 0 | 0 |
| long | 12 | 12 | 1.00 | 0.95 | 1.06 | 1.00 | 1.00 | 0 | 0 | 0 |
| policy | 10 | 10 | 1.00 | 0.97 | 1.02 | 1.00 | 1.00 | 0 | 0 | 0 |
| match | 11 | 11 | 1.00 | 0.97 | 1.03 | 0.99 | 1.00 | 0 | 0 | 0 |
| andtrigger | 6 | 6 | 0.99 | 0.99 | 1.00 | 0.99 | 1.00 | 0 | 0 | 0 |
| andrelease | 8 | 8 | 1.00 | 0.98 | 1.02 | 1.00 | 1.00 | 0 | 0 | 0 |
| frz | 30 | 30 | 1.00 | 0.87 | 1.04 | 0.99 | 1.00 | 0 | 0 | 0 |
| frz_rw | 11 | 11 | 0.99 | 0.98 | 1.01 | 0.99 | 1.00 | 0 | 0 | 0 |
| restrict | 9 | 9 | 1.00 | 0.98 | 1.03 | 1.00 | 1.00 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.99 | 0.97 | 1.00 | 0.99 | 1.00 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.99 | 0.97 | 1.01 | 0.99 | 1.00 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.99 | 0.94 | 1.01 | 0.99 | 1.00 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 1.01 | 0.98 | 1.06 | 1.01 | 1.00 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 1.00 | 0.97 | 1.02 | 1.00 | 1.00 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.93 | 0.85 | 1.01 | 0.93 | 1.00 | 0 | 0 | 0 |
| letrec | 22 | 22 | 1.00 | 0.96 | 1.04 | 1.00 | 0.99 | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.99 | 0.99 | 1.01 | 0.99 | 1.00 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.99 | 0.98 | 1.00 | 0.99 | 1.00 | 0 | 0 | 0 |
| state | 38 | 38 | 0.90 | 0.59 | 1.03 | 0.90 | 0.98 | 0 | 0 | 0 |

### Where verimon is slowest relative to verimon/ix

| name | log | formula | verimon/ix s | verimon s | ratio |
|---|---|---|---|---|---|
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | 0.87 | 0.92 | 1.06 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.68 | 1.78 | 1.06 |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.04 | 0.05 | 1.04 |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.35 | 0.37 | 1.04 |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 0.16 | 0.16 | 1.04 |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | 1.62 | 1.68 | 1.04 |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | 2.41 | 2.50 | 1.04 |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | 0.05 | 0.05 | 1.04 |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.52 | 0.54 | 1.03 |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 0.32 | 0.33 | 1.03 |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 0.68 | 0.70 | 1.03 |
| order-window | tp250 | `(ONCE[0,20] A(x,y)) AND (ONCE[0,20] B(y,z)) AND C(x)` | 0.11 | 0.11 | 1.03 |
| rel-const | base | `A(x,y) AND x < 20` | 0.20 | 0.20 | 1.03 |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 0.47 | 0.49 | 1.03 |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 0.50 | 0.52 | 1.03 |

### Where verimon is fastest relative to verimon/ix

| name | log | formula | verimon/ix s | verimon s | ratio |
|---|---|---|---|---|---|
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 0.28 | 0.17 | 0.59 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 0.28 | 0.17 | 0.61 |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 0.27 | 0.17 | 0.63 |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | 0.23 | 0.15 | 0.67 |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 0.22 | 0.15 | 0.68 |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 0.23 | 0.17 | 0.73 |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | 0.28 | 0.20 | 0.74 |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | 0.18 | 0.14 | 0.77 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 0.13 | 0.11 | 0.85 |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.23 | 0.19 | 0.85 |

### All formulas against verimon/ix

The best of the repetitions of the runs that have both; ratio is that of the CPU times.

| name | verimon/ix s | CPU s | MB | verimon s | CPU s | MB | ratio | agree |
|---|---|---|---|---|---|---|---|---|
| join-both | 0.31 | 0.306 | 22 | 0.29 | 0.293 | 22 | 0.96 | yes |
| join-one | 0.37 | 0.369 | 22 | 0.37 | 0.370 | 22 | 1.00 | yes |
| join-swap | 0.35 | 0.348 | 22 | 0.37 | 0.352 | 22 | 1.01 | yes |
| join-first | 0.42 | 0.413 | 22 | 0.41 | 0.405 | 22 | 0.98 | yes |
| join-chain3 | 0.33 | 0.326 | 22 | 0.33 | 0.329 | 22 | 1.01 | yes |
| join-chain4 | 0.41 | 0.404 | 22 | 0.40 | 0.403 | 22 | 1.00 | yes |
| join-ternary | 0.26 | 0.254 | 21 | 0.26 | 0.255 | 21 | 1.00 | yes |
| join-self3 | 0.16 | 0.154 | 20 | 0.15 | 0.151 | 20 | 0.98 | yes |
| join-star | 0.32 | 0.324 | 22 | 0.32 | 0.315 | 22 | 0.97 | yes |
| join-rate10 | 0.10 | 0.101 | 21 | 0.10 | 0.099 | 21 | 0.98 | yes |
| join-rate40 | 0.37 | 0.371 | 22 | 0.38 | 0.370 | 22 | 1.00 | yes |
| join-rate80 | 0.79 | 0.789 | 22 | 0.78 | 0.778 | 22 | 0.99 | yes |
| join-dom50 | 0.40 | 0.402 | 22 | 0.40 | 0.397 | 22 | 0.99 | yes |
| join-dom1000 | 0.35 | 0.346 | 22 | 0.34 | 0.342 | 22 | 0.99 | yes |
| tri-base | 0.42 | 0.415 | 22 | 0.42 | 0.413 | 22 | 1.00 | yes |
| tri-dom50 | 0.44 | 0.440 | 22 | 0.45 | 0.441 | 22 | 1.00 | yes |
| tri-uni | 0.16 | 0.158 | 28 | 0.16 | 0.163 | 28 | 1.03 | yes |
| tri-skew | 0.30 | 0.303 | 30 | 0.31 | 0.307 | 30 | 1.01 | yes |
| cyc4-dom50 | 0.50 | 0.498 | 22 | 0.50 | 0.501 | 22 | 1.01 | yes |
| cyc4-uni | 0.60 | 0.596 | 32 | 0.60 | 0.598 | 32 | 1.00 | yes |
| order-cross | 0.06 | 0.058 | 21 | 0.06 | 0.057 | 21 | 0.99 | yes |
| order-window | 0.11 | 0.109 | 24 | 0.11 | 0.112 | 24 | 1.03 | yes |
| andnot-both | 0.32 | 0.316 | 22 | 0.32 | 0.319 | 22 | 1.01 | yes |
| andnot-one | 0.24 | 0.244 | 21 | 0.24 | 0.242 | 21 | 0.99 | yes |
| andnot-swap | 0.37 | 0.365 | 22 | 0.37 | 0.365 | 22 | 1.00 | yes |
| andnot-exists | 0.39 | 0.387 | 22 | 0.37 | 0.374 | 22 | 0.97 | yes |
| andnot-wide | 0.22 | 0.223 | 21 | 0.22 | 0.222 | 21 | 1.00 | yes |
| andnot-chain | 0.39 | 0.389 | 22 | 0.39 | 0.390 | 22 | 1.00 | yes |
| andnot-dom50 | 0.31 | 0.314 | 22 | 0.31 | 0.313 | 22 | 1.00 | yes |
| andnot-dom1000 | 0.32 | 0.316 | 22 | 0.31 | 0.314 | 22 | 0.99 | yes |
| rel-lt | 0.21 | 0.211 | 21 | 0.21 | 0.213 | 21 | 1.01 | yes |
| rel-eq | 0.19 | 0.189 | 21 | 0.19 | 0.186 | 21 | 0.99 | yes |
| rel-const | 0.20 | 0.195 | 21 | 0.20 | 0.199 | 21 | 1.02 | yes |
| rel-notlt | 0.21 | 0.213 | 21 | 0.21 | 0.213 | 21 | 1.00 | yes |
| rel-assign | 0.26 | 0.263 | 21 | 0.26 | 0.260 | 21 | 0.99 | yes |
| rel-assign2 | 0.35 | 0.347 | 22 | 0.35 | 0.347 | 22 | 1.00 | yes |
| rel-joinlt | 0.34 | 0.339 | 22 | 0.33 | 0.334 | 22 | 0.98 | yes |
| rel-two | 0.21 | 0.208 | 21 | 0.20 | 0.204 | 21 | 0.98 | yes |
| or-plain | 0.35 | 0.353 | 21 | 0.35 | 0.348 | 21 | 0.99 | yes |
| or-filtered | 0.33 | 0.328 | 22 | 0.34 | 0.332 | 21 | 1.01 | yes |
| exists-one | 0.27 | 0.268 | 21 | 0.27 | 0.266 | 21 | 0.99 | yes |
| exists-join | 0.32 | 0.318 | 22 | 0.32 | 0.318 | 22 | 1.00 | yes |
| exists-guard | 0.34 | 0.336 | 22 | 0.33 | 0.330 | 22 | 0.98 | yes |
| exists-wide | 0.24 | 0.237 | 22 | 0.23 | 0.232 | 22 | 0.98 | yes |
| prev-unary | 0.12 | 0.121 | 20 | 0.12 | 0.120 | 20 | 0.99 | yes |
| next-unary | 0.12 | 0.121 | 20 | 0.12 | 0.120 | 20 | 0.99 | yes |
| prev-join | 0.28 | 0.276 | 22 | 0.27 | 0.273 | 22 | 0.99 | yes |
| next-join | 0.28 | 0.276 | 22 | 0.28 | 0.276 | 22 | 1.00 | yes |
| prev-first | 0.24 | 0.245 | 22 | 0.24 | 0.244 | 22 | 1.00 | yes |
| prev-join3 | 0.31 | 0.311 | 22 | 0.30 | 0.303 | 22 | 0.97 | yes |
| prev-burst | 0.28 | 0.275 | 22 | 0.27 | 0.271 | 22 | 0.98 | yes |
| next-burst | 0.28 | 0.276 | 22 | 0.27 | 0.271 | 22 | 0.98 | yes |
| once-raw0 | 0.14 | 0.137 | 20 | 0.14 | 0.137 | 20 | 1.00 | yes |
| once-raw5 | 0.18 | 0.184 | 21 | 0.19 | 0.184 | 21 | 1.00 | yes |
| once-raw20 | 0.23 | 0.227 | 22 | 0.23 | 0.226 | 22 | 1.00 | yes |
| once-g1 | 0.48 | 0.479 | 22 | 0.49 | 0.484 | 22 | 1.01 | yes |
| once-g5 | 0.59 | 0.587 | 22 | 0.60 | 0.597 | 22 | 1.02 | yes |
| once-g50 | 0.97 | 0.963 | 25 | 0.96 | 0.959 | 25 | 1.00 | yes |
| once-g500 | 1.83 | 1.817 | 44 | 1.79 | 1.786 | 44 | 0.98 | yes |
| once-g2000 | 1.50 | 1.491 | 94 | 1.53 | 1.530 | 94 | 1.03 | yes |
| once-first5 | 0.55 | 0.552 | 22 | 0.56 | 0.556 | 22 | 1.01 | yes |
| once-first50 | 0.86 | 0.858 | 25 | 0.86 | 0.862 | 25 | 1.01 | yes |
| once-first500 | 1.55 | 1.546 | 45 | 1.57 | 1.561 | 45 | 1.01 | yes |
| once-lb5 | 0.94 | 0.938 | 24 | 0.93 | 0.931 | 24 | 0.99 | yes |
| once-lb500 | 0.87 | 0.873 | 34 | 0.86 | 0.861 | 34 | 0.99 | yes |
| once-inf | 1.11 | 1.107 | 93 | 1.11 | 1.111 | 93 | 1.00 | yes |
| once-infnot | 0.89 | 0.885 | 91 | 0.88 | 0.876 | 90 | 0.99 | yes |
| once-half | 0.90 | 0.896 | 25 | 0.90 | 0.895 | 25 | 1.00 | yes |
| onceex-5 | 0.45 | 0.444 | 22 | 0.44 | 0.443 | 22 | 1.00 | yes |
| onceex-20 | 0.43 | 0.430 | 23 | 0.43 | 0.430 | 23 | 1.00 | yes |
| onceex-50 | 0.42 | 0.417 | 23 | 0.42 | 0.416 | 23 | 1.00 | yes |
| onceex-not5 | 0.44 | 0.440 | 22 | 0.44 | 0.440 | 22 | 1.00 | yes |
| onceex-not50 | 0.41 | 0.409 | 23 | 0.41 | 0.407 | 23 | 1.00 | yes |
| once-rate10 | 0.16 | 0.162 | 22 | 0.16 | 0.160 | 22 | 0.99 | yes |
| once-rate80 | 1.68 | 1.677 | 25 | 1.68 | 1.681 | 25 | 1.00 | yes |
| once-dom50 | 0.72 | 0.715 | 23 | 0.72 | 0.715 | 23 | 1.00 | yes |
| once-dom1000 | 0.69 | 0.679 | 24 | 0.70 | 0.689 | 24 | 1.01 | yes |
| since-bb5 | 0.42 | 0.418 | 22 | 0.42 | 0.415 | 22 | 0.99 | yes |
| since-bb50 | 0.45 | 0.451 | 24 | 0.45 | 0.447 | 24 | 0.99 | yes |
| since-bb500 | 0.46 | 0.455 | 34 | 0.45 | 0.454 | 33 | 1.00 | yes |
| since-u5 | 0.47 | 0.474 | 22 | 0.49 | 0.485 | 22 | 1.02 | yes |
| since-u50 | 0.51 | 0.507 | 23 | 0.51 | 0.505 | 23 | 1.00 | yes |
| since-u500 | 0.52 | 0.516 | 34 | 0.52 | 0.516 | 34 | 1.00 | yes |
| since-nu5 | 0.82 | 0.814 | 23 | 0.81 | 0.810 | 23 | 0.99 | yes |
| since-nu50 | 0.91 | 0.908 | 24 | 0.91 | 0.908 | 24 | 1.00 | yes |
| since-nu500 | 0.95 | 0.950 | 34 | 0.95 | 0.952 | 34 | 1.00 | yes |
| since-nb5 | 0.79 | 0.790 | 23 | 0.76 | 0.751 | 23 | 0.95 | yes |
| since-nb20 | 1.19 | 1.186 | 24 | 1.15 | 1.146 | 24 | 0.97 | yes |
| since-lb | 0.54 | 0.538 | 35 | 0.54 | 0.534 | 35 | 0.99 | yes |
| since-inf | 0.40 | 0.394 | 55 | 0.39 | 0.393 | 55 | 1.00 | yes |
| ev-g1 | 0.49 | 0.489 | 22 | 0.49 | 0.487 | 22 | 1.00 | yes |
| ev-g20 | 0.79 | 0.791 | 24 | 0.80 | 0.795 | 24 | 1.01 | yes |
| ev-g500 | 1.91 | 1.891 | 57 | 1.83 | 1.827 | 57 | 0.97 | yes |
| ev-n1 | 0.53 | 0.533 | 22 | 0.53 | 0.532 | 22 | 1.00 | yes |
| ev-n20 | 0.85 | 0.847 | 24 | 0.85 | 0.844 | 25 | 1.00 | yes |
| ev-n500 | 1.89 | 1.882 | 56 | 1.83 | 1.829 | 56 | 0.97 | yes |
| ev-raw5 | 0.18 | 0.184 | 21 | 0.18 | 0.184 | 21 | 1.00 | yes |
| ev-exists20 | 0.44 | 0.441 | 22 | 0.43 | 0.432 | 22 | 0.98 | yes |
| until-bb5 | 0.44 | 0.435 | 22 | 0.43 | 0.433 | 22 | 0.99 | yes |
| until-bb50 | 0.47 | 0.467 | 24 | 0.47 | 0.466 | 24 | 1.00 | yes |
| until-bb500 | 0.48 | 0.475 | 38 | 0.47 | 0.472 | 38 | 0.99 | yes |
| until-u5 | 0.45 | 0.445 | 22 | 0.43 | 0.433 | 22 | 0.97 | yes |
| until-u50 | 0.50 | 0.497 | 25 | 0.50 | 0.496 | 25 | 1.00 | yes |
| until-nu20 | 0.92 | 0.922 | 25 | 0.93 | 0.924 | 24 | 1.00 | yes |
| burst-n0 | 0.77 | 0.770 | 26 | 0.77 | 0.767 | 26 | 1.00 | yes |
| burst-n2 | 1.11 | 1.108 | 32 | 1.10 | 1.097 | 32 | 0.99 | yes |
| burst-n10 | 1.63 | 1.629 | 46 | 1.62 | 1.616 | 46 | 0.99 | yes |
| burst-p2 | 0.30 | 0.296 | 25 | 0.30 | 0.298 | 25 | 1.01 | yes |
| burst-u1 | 0.47 | 0.463 | 24 | 0.46 | 0.462 | 24 | 1.00 | yes |
| burst-u5 | 0.47 | 0.468 | 29 | 0.46 | 0.459 | 29 | 0.98 | yes |
| burst-uu5 | 0.50 | 0.494 | 34 | 0.50 | 0.494 | 34 | 1.00 | yes |
| burst-once5 | 1.27 | 1.271 | 32 | 1.28 | 1.274 | 32 | 1.00 | yes |
| burst-p3 | 0.45 | 0.454 | 32 | 0.45 | 0.450 | 32 | 0.99 | yes |
| nest-oo5 | 0.52 | 0.516 | 22 | 0.52 | 0.516 | 22 | 1.00 | yes |
| nest-oo20 | 1.21 | 1.208 | 23 | 1.22 | 1.213 | 23 | 1.00 | yes |
| nest-oo50 | 2.05 | 2.052 | 24 | 2.06 | 2.056 | 24 | 1.00 | yes |
| nest-oo500 | 0.40 | 0.399 | 24 | 0.40 | 0.396 | 24 | 0.99 | yes |
| nest-eo | 1.24 | 1.236 | 24 | 1.24 | 1.239 | 24 | 1.00 | yes |
| nest-oe | 1.26 | 1.253 | 25 | 1.25 | 1.243 | 25 | 0.99 | yes |
| nest-so | 1.13 | 1.128 | 25 | 1.11 | 1.113 | 25 | 0.99 | yes |
| nest-notso | 0.61 | 0.598 | 23 | 0.59 | 0.590 | 23 | 0.99 | yes |
| nest-notsince | 0.57 | 0.564 | 23 | 0.56 | 0.562 | 23 | 1.00 | yes |
| nest-notuntil | 0.56 | 0.562 | 24 | 0.56 | 0.559 | 24 | 0.99 | yes |
| nest-pastfut | 1.35 | 1.352 | 28 | 1.37 | 1.372 | 28 | 1.02 | yes |
| agg-cnt | 0.33 | 0.330 | 22 | 0.33 | 0.331 | 22 | 1.00 | yes |
| agg-sum | 0.33 | 0.327 | 22 | 0.33 | 0.328 | 22 | 1.00 | yes |
| agg-min | 0.32 | 0.315 | 22 | 0.31 | 0.310 | 21 | 0.98 | yes |
| agg-max | 0.31 | 0.307 | 22 | 0.31 | 0.311 | 22 | 1.01 | yes |
| agg-avg | 0.44 | 0.437 | 22 | 0.44 | 0.436 | 22 | 1.00 | yes |
| agg-med | 0.46 | 0.456 | 22 | 0.46 | 0.456 | 22 | 1.00 | yes |
| agg-nogroup | 0.19 | 0.194 | 21 | 0.19 | 0.193 | 21 | 0.99 | yes |
| agg-join | 0.38 | 0.377 | 22 | 0.38 | 0.376 | 22 | 1.00 | yes |
| aggonce-cnt5 | 0.68 | 0.677 | 23 | 0.68 | 0.681 | 23 | 1.01 | yes |
| aggonce-cnt50 | 1.00 | 0.995 | 25 | 0.99 | 0.985 | 24 | 0.99 | yes |
| aggonce-cnt500 | 1.49 | 1.476 | 40 | 1.50 | 1.495 | 40 | 1.01 | yes |
| aggonce-sum5 | 0.68 | 0.679 | 23 | 0.68 | 0.677 | 22 | 1.00 | yes |
| aggonce-sum50 | 0.98 | 0.977 | 24 | 0.97 | 0.966 | 24 | 0.99 | yes |
| aggonce-sum500 | 1.46 | 1.461 | 40 | 1.45 | 1.448 | 40 | 0.99 | yes |
| aggonce-min5 | 0.84 | 0.835 | 23 | 0.84 | 0.837 | 23 | 1.00 | yes |
| aggonce-min50 | 1.15 | 1.146 | 26 | 1.15 | 1.144 | 26 | 1.00 | yes |
| aggonce-max50 | 1.19 | 1.176 | 26 | 1.17 | 1.169 | 26 | 0.99 | yes |
| aggonce-avg5 | 1.11 | 1.102 | 23 | 1.10 | 1.099 | 23 | 1.00 | yes |
| aggonce-avg50 | 1.69 | 1.688 | 25 | 1.68 | 1.677 | 25 | 0.99 | yes |
| aggonce-med5 | 1.38 | 1.370 | 23 | 1.36 | 1.353 | 23 | 0.99 | yes |
| aggonce-med20 | 1.94 | 1.941 | 24 | 1.96 | 1.949 | 24 | 1.00 | yes |
| aggonce-c5 | 0.15 | 0.148 | 21 | 0.15 | 0.149 | 21 | 1.01 | yes |
| aggonce-c50 | 0.17 | 0.165 | 22 | 0.17 | 0.166 | 22 | 1.00 | yes |
| aggonce-c500 | 0.16 | 0.164 | 24 | 0.16 | 0.163 | 24 | 0.99 | yes |
| aggonce-c2000 | 0.16 | 0.158 | 27 | 0.16 | 0.157 | 27 | 0.99 | yes |
| aggonce-wide | 0.30 | 0.293 | 22 | 0.30 | 0.297 | 22 | 1.01 | yes |
| aggonce-rate10 | 0.36 | 0.357 | 23 | 0.36 | 0.357 | 23 | 1.00 | yes |
| aggonce-rate80 | 1.47 | 1.463 | 25 | 1.47 | 1.459 | 25 | 1.00 | yes |
| aggonce-dom50 | 0.54 | 0.537 | 23 | 0.54 | 0.537 | 23 | 1.00 | yes |
| aggonce-dom1000 | 1.79 | 1.785 | 24 | 1.82 | 1.805 | 24 | 1.01 | yes |
| aggev-cnt5 | 0.82 | 0.817 | 23 | 0.83 | 0.825 | 23 | 1.01 | yes |
| aggev-sum20 | 1.04 | 1.027 | 24 | 1.04 | 1.033 | 23 | 1.01 | yes |
| aggguard-cnt | 0.45 | 0.451 | 22 | 0.45 | 0.450 | 22 | 1.00 | yes |
| aggguard-sum | 0.73 | 0.725 | 24 | 0.73 | 0.733 | 24 | 1.01 | yes |
| aggguard-not | 1.06 | 1.039 | 24 | 1.04 | 1.031 | 24 | 0.99 | yes |
| let-once | 0.31 | 0.314 | 22 | 0.31 | 0.309 | 22 | 0.98 | yes |
| let-twice | 0.32 | 0.319 | 22 | 0.32 | 0.322 | 22 | 1.01 | yes |
| let-neg | 0.38 | 0.377 | 22 | 0.37 | 0.370 | 22 | 0.98 | yes |
| let-nested | 0.40 | 0.395 | 22 | 0.40 | 0.395 | 22 | 1.00 | yes |
| wide-once5 | 0.21 | 0.205 | 22 | 0.20 | 0.203 | 21 | 0.99 | yes |
| wide-once50 | 0.26 | 0.257 | 23 | 0.26 | 0.259 | 23 | 1.01 | yes |
| wide-once500 | 0.41 | 0.409 | 29 | 0.40 | 0.402 | 29 | 0.98 | yes |
| wide-first | 0.26 | 0.261 | 23 | 0.26 | 0.261 | 23 | 1.00 | yes |
| wide-ev | 0.23 | 0.231 | 22 | 0.23 | 0.229 | 22 | 0.99 | yes |
| wide-since | 0.17 | 0.174 | 22 | 0.17 | 0.173 | 22 | 0.99 | yes |
| wide-until | 0.18 | 0.183 | 22 | 0.18 | 0.182 | 22 | 0.99 | yes |
| wide-oncejoin | 0.46 | 0.461 | 22 | 0.46 | 0.461 | 22 | 1.00 | yes |
| long-g10 | 0.58 | 0.577 | 22 | 0.57 | 0.570 | 22 | 0.99 | yes |
| long-g100 | 0.84 | 0.839 | 23 | 0.83 | 0.827 | 23 | 0.98 | yes |
| long-g1000 | 1.62 | 1.606 | 32 | 1.62 | 1.599 | 32 | 1.00 | yes |
| long-g10000 | 1.68 | 1.661 | 97 | 1.78 | 1.697 | 97 | 1.02 | yes |
| long-first100 | 0.87 | 0.867 | 23 | 0.88 | 0.877 | 23 | 1.01 | yes |
| long-first10000 | 1.58 | 1.574 | 96 | 1.49 | 1.484 | 96 | 0.94 | yes |
| long-ev100 | 1.02 | 1.019 | 24 | 1.03 | 1.026 | 24 | 1.01 | yes |
| long-ev1000 | 1.88 | 1.879 | 39 | 1.89 | 1.881 | 38 | 1.00 | yes |
| long-since100 | 0.46 | 0.461 | 22 | 0.47 | 0.467 | 22 | 1.01 | yes |
| long-cnt100 | 0.30 | 0.302 | 22 | 0.30 | 0.297 | 22 | 0.98 | yes |
| long-cnt10000 | 0.29 | 0.288 | 35 | 0.29 | 0.294 | 35 | 1.02 | yes |
| long-sum100 | 2.70 | 2.692 | 24 | 2.73 | 2.721 | 24 | 1.01 | yes |
| pol-p2 | 0.32 | 0.317 | 22 | 0.32 | 0.320 | 22 | 1.01 | yes |
| pol-p3 | 0.50 | 0.502 | 23 | 0.49 | 0.489 | 23 | 0.97 | yes |
| pol-unmatched | 1.22 | 1.221 | 25 | 1.25 | 1.246 | 25 | 1.02 | yes |
| pol-chain | 0.70 | 0.695 | 22 | 0.70 | 0.694 | 22 | 1.00 | yes |
| pol-threshold | 0.64 | 0.636 | 25 | 0.65 | 0.648 | 25 | 1.02 | yes |
| pol-sumfilter | 0.72 | 0.716 | 25 | 0.72 | 0.715 | 25 | 1.00 | yes |
| pol-repeat | 0.58 | 0.576 | 23 | 0.59 | 0.583 | 23 | 1.01 | yes |
| pol-sincefut | 1.30 | 1.301 | 28 | 1.32 | 1.314 | 28 | 1.01 | yes |
| pol-sincefutb | 1.41 | 1.410 | 42 | 1.40 | 1.404 | 42 | 1.00 | yes |
| pol-let | 0.37 | 0.369 | 22 | 0.37 | 0.367 | 22 | 1.00 | yes |
| match-p1 | 0.34 | 0.337 | 22 | 0.33 | 0.323 | 22 | 0.96 | yes |
| match-p50 | 0.36 | 0.359 | 22 | 0.36 | 0.361 | 22 | 1.01 | yes |
| match-palt | 0.45 | 0.437 | 22 | 0.45 | 0.438 | 22 | 1.00 | yes |
| match-pseq | 0.37 | 0.365 | 22 | 0.37 | 0.365 | 22 | 1.00 | yes |
| match-pstar | 0.47 | 0.468 | 22 | 0.47 | 0.464 | 22 | 0.99 | yes |
| match-f1 | 0.36 | 0.359 | 23 | 0.35 | 0.353 | 23 | 0.98 | yes |
| match-falt | 0.50 | 0.496 | 23 | 0.52 | 0.496 | 23 | 1.00 | yes |
| match-fseq | 0.36 | 0.351 | 23 | 0.35 | 0.353 | 23 | 1.01 | yes |
| match-fburst | 0.58 | 0.575 | 29 | 0.58 | 0.575 | 29 | 1.00 | yes |
| match-pnarrow | 0.30 | 0.296 | 22 | 0.29 | 0.292 | 22 | 0.99 | yes |
| match-pcnt | 0.14 | 0.138 | 21 | 0.14 | 0.137 | 21 | 0.99 | yes |
| atrig-5 | 0.39 | 0.394 | 22 | 0.39 | 0.389 | 22 | 0.99 | yes |
| atrig-50 | 0.41 | 0.413 | 24 | 0.41 | 0.413 | 24 | 1.00 | yes |
| atrig-lb | 0.63 | 0.624 | 23 | 0.62 | 0.617 | 23 | 0.99 | yes |
| atrig-inf | 0.41 | 0.406 | 55 | 0.40 | 0.402 | 55 | 0.99 | yes |
| atrig-narrow | 0.42 | 0.423 | 22 | 0.42 | 0.423 | 22 | 1.00 | yes |
| atrig-hist | 0.28 | 0.274 | 22 | 0.27 | 0.272 | 22 | 0.99 | yes |
| arel-5 | 0.41 | 0.406 | 22 | 0.41 | 0.403 | 22 | 0.99 | yes |
| arel-20 | 0.44 | 0.440 | 23 | 0.43 | 0.434 | 23 | 0.98 | yes |
| arel-lb | 0.64 | 0.638 | 23 | 0.64 | 0.641 | 23 | 1.00 | yes |
| arel-narrow | 0.45 | 0.449 | 23 | 0.45 | 0.445 | 23 | 0.99 | yes |
| arel-b5 | 0.37 | 0.367 | 22 | 0.37 | 0.369 | 22 | 1.00 | yes |
| arel-neg | 0.92 | 0.922 | 99 | 0.92 | 0.919 | 99 | 1.00 | yes |
| arel-alpha | 0.96 | 0.953 | 25 | 0.97 | 0.969 | 24 | 1.02 | yes |
| arel-always | 0.29 | 0.287 | 23 | 0.28 | 0.283 | 23 | 0.99 | yes |
| frz-now | 0.03 | 0.025 | 20 | 0.03 | 0.025 | 20 | 0.99 | yes |
| frz-once5 | 0.06 | 0.055 | 22 | 0.06 | 0.056 | 22 | 1.02 | yes |
| frz-once20 | 0.08 | 0.082 | 23 | 0.08 | 0.084 | 23 | 1.02 | yes |
| frz-once100 | 0.15 | 0.152 | 28 | 0.14 | 0.140 | 28 | 0.92 | yes |
| frz-onceinf | 0.16 | 0.154 | 33 | 0.14 | 0.135 | 31 | 0.88 | yes |
| frz-oncelb | 0.06 | 0.063 | 22 | 0.06 | 0.064 | 22 | 1.01 | yes |
| frz-prev | 0.03 | 0.026 | 20 | 0.03 | 0.025 | 20 | 0.98 | yes |
| frz-sincelb | 0.05 | 0.047 | 22 | 0.05 | 0.047 | 22 | 1.00 | yes |
| frz-evlb | 0.06 | 0.058 | 22 | 0.06 | 0.058 | 22 | 1.00 | yes |
| frz-untillb | 0.03 | 0.035 | 21 | 0.04 | 0.035 | 21 | 1.01 | yes |
| frz-lagphi | 0.08 | 0.084 | 25 | 0.08 | 0.084 | 25 | 1.00 | yes |
| frz-neglag | 0.19 | 0.185 | 28 | 0.18 | 0.183 | 28 | 0.99 | yes |
| frz-sincelag | 0.15 | 0.154 | 26 | 0.16 | 0.155 | 26 | 1.00 | yes |
| frz-neglag30 | 0.09 | 0.085 | 26 | 0.09 | 0.085 | 26 | 1.00 | yes |
| frz-sincelag30 | 0.18 | 0.184 | 27 | 0.19 | 0.186 | 27 | 1.01 | yes |
| frz-next | 0.03 | 0.026 | 20 | 0.03 | 0.024 | 20 | 0.94 | yes |
| frz-ev5 | 0.06 | 0.056 | 22 | 0.06 | 0.056 | 22 | 1.00 | yes |
| frz-since | 0.05 | 0.046 | 22 | 0.05 | 0.046 | 22 | 1.00 | yes |
| frz-until | 0.03 | 0.027 | 21 | 0.03 | 0.027 | 21 | 0.99 | yes |
| frz-tbody | 0.05 | 0.050 | 22 | 0.05 | 0.050 | 22 | 1.00 | yes |
| frz-nested | 0.04 | 0.037 | 21 | 0.04 | 0.037 | 21 | 0.99 | yes |
| frz-binary | 0.06 | 0.061 | 22 | 0.06 | 0.062 | 22 | 1.01 | yes |
| frz-agg | 0.08 | 0.076 | 22 | 0.08 | 0.077 | 22 | 1.00 | yes |
| frz-exists | 0.05 | 0.046 | 21 | 0.05 | 0.045 | 21 | 0.98 | yes |
| frz-outer | 0.05 | 0.046 | 21 | 0.05 | 0.046 | 21 | 1.01 | yes |
| frz-len250 | 0.04 | 0.044 | 22 | 0.05 | 0.046 | 22 | 1.04 | yes |
| frz-len1000 | 0.16 | 0.156 | 23 | 0.16 | 0.157 | 23 | 1.00 | yes |
| frz-now250 | 0.02 | 0.016 | 20 | 0.02 | 0.016 | 20 | 1.01 | yes |
| frz-now1000 | 0.04 | 0.042 | 21 | 0.04 | 0.042 | 21 | 1.01 | yes |
| frz-relnest | 0.63 | 0.627 | 33 | 0.63 | 0.634 | 33 | 1.01 | yes |
| frzrw-once | 0.21 | 0.207 | 22 | 0.21 | 0.206 | 21 | 0.99 | yes |
| frzrw-once20 | 0.21 | 0.210 | 21 | 0.21 | 0.212 | 21 | 1.01 | yes |
| frzrw-oncelb | 0.42 | 0.423 | 24 | 0.43 | 0.428 | 24 | 1.01 | yes |
| frzrw-once2 | 0.31 | 0.308 | 22 | 0.30 | 0.303 | 22 | 0.98 | yes |
| frzrw-sincer | 0.21 | 0.210 | 22 | 0.21 | 0.207 | 22 | 0.99 | yes |
| frzrw-sincelb | 0.80 | 0.792 | 23 | 0.79 | 0.785 | 23 | 0.99 | yes |
| frzrw-ev | 0.21 | 0.214 | 22 | 0.21 | 0.209 | 22 | 0.98 | yes |
| frzrw-untilr | 0.22 | 0.217 | 22 | 0.22 | 0.216 | 22 | 0.99 | yes |
| frzrw-negs | 0.48 | 0.482 | 22 | 0.48 | 0.479 | 22 | 0.99 | yes |
| frzrw-ors | 0.41 | 0.414 | 22 | 0.41 | 0.410 | 22 | 0.99 | yes |
| frzrw-large | 0.56 | 0.555 | 52 | 0.55 | 0.551 | 52 | 0.99 | yes |
| rst-since1 | 0.46 | 0.454 | 22 | 0.46 | 0.456 | 22 | 1.01 | yes |
| rst-until1 | 0.42 | 0.424 | 22 | 0.42 | 0.419 | 22 | 0.99 | yes |
| rst-since1-o | 0.22 | 0.224 | 22 | 0.22 | 0.222 | 22 | 0.99 | yes |
| rst-since1-r | 0.51 | 0.512 | 22 | 0.51 | 0.510 | 22 | 1.00 | yes |
| rst-since0-o | 0.23 | 0.228 | 22 | 0.23 | 0.227 | 22 | 1.00 | yes |
| rst-since0-r | 0.44 | 0.443 | 22 | 0.44 | 0.442 | 22 | 1.00 | yes |
| rst-since0-c | 0.32 | 0.319 | 25 | 0.33 | 0.328 | 25 | 1.03 | yes |
| rst-since0-d | 0.46 | 0.457 | 22 | 0.45 | 0.450 | 22 | 0.98 | yes |
| rst-until0-o | 0.24 | 0.243 | 22 | 0.24 | 0.242 | 22 | 1.00 | yes |
| inf-since | 0.42 | 0.420 | 55 | 0.42 | 0.422 | 55 | 1.00 | yes |
| inf-sincelb | 0.39 | 0.385 | 54 | 0.39 | 0.385 | 54 | 1.00 | yes |
| inf-negsince | 1.36 | 1.337 | 81 | 1.33 | 1.323 | 81 | 0.99 | yes |
| inf-prev | 0.32 | 0.316 | 22 | 0.31 | 0.310 | 22 | 0.98 | yes |
| inf-agg | 1.23 | 1.227 | 90 | 1.23 | 1.227 | 89 | 1.00 | yes |
| der-implies | 0.38 | 0.375 | 22 | 0.38 | 0.378 | 22 | 1.01 | yes |
| der-forall | 0.29 | 0.285 | 21 | 0.28 | 0.279 | 22 | 0.98 | yes |
| der-true | 0.24 | 0.234 | 21 | 0.23 | 0.228 | 21 | 0.97 | yes |
| der-false | 0.32 | 0.316 | 22 | 0.32 | 0.313 | 22 | 0.99 | yes |
| der-guardhist | 0.57 | 0.566 | 22 | 0.57 | 0.567 | 22 | 1.00 | yes |
| der-guardalw | 0.59 | 0.584 | 22 | 0.58 | 0.576 | 22 | 0.99 | yes |
| term-mul | 0.29 | 0.288 | 21 | 0.28 | 0.284 | 21 | 0.98 | yes |
| term-mod | 0.28 | 0.275 | 21 | 0.28 | 0.279 | 21 | 1.01 | yes |
| term-div | 0.28 | 0.276 | 21 | 0.28 | 0.274 | 21 | 0.99 | yes |
| term-neg | 0.26 | 0.259 | 21 | 0.26 | 0.261 | 21 | 1.01 | yes |
| term-i2f | 0.36 | 0.359 | 21 | 0.36 | 0.363 | 21 | 1.01 | yes |
| term-f2i | 0.28 | 0.280 | 21 | 0.28 | 0.275 | 21 | 0.98 | yes |
| term-modfilt | 0.22 | 0.217 | 21 | 0.21 | 0.205 | 21 | 0.94 | yes |
| term-chain | 0.33 | 0.331 | 21 | 0.33 | 0.331 | 22 | 1.00 | yes |
| term-tp | 0.28 | 0.276 | 21 | 0.28 | 0.272 | 21 | 0.98 | yes |
| term-ts | 0.25 | 0.253 | 21 | 0.25 | 0.245 | 21 | 0.97 | yes |
| agg-avgonce | 1.62 | 1.622 | 24 | 1.68 | 1.652 | 24 | 1.02 | yes |
| agg-medonce | 2.41 | 2.406 | 26 | 2.50 | 2.485 | 26 | 1.03 | yes |
| agg-since | 0.68 | 0.680 | 22 | 0.70 | 0.697 | 23 | 1.03 | yes |
| agg-until | 0.69 | 0.684 | 23 | 0.67 | 0.670 | 23 | 0.98 | yes |
| agg-avgev | 1.84 | 1.837 | 24 | 1.85 | 1.850 | 24 | 1.01 | yes |
| agg-minev | 1.32 | 1.319 | 24 | 1.30 | 1.303 | 24 | 0.99 | yes |
| agg-nested | 0.87 | 0.864 | 23 | 0.92 | 0.896 | 23 | 1.04 | yes |
| agg-exists | 0.46 | 0.457 | 22 | 0.46 | 0.459 | 22 | 1.00 | yes |
| agg-empty | 0.21 | 0.210 | 21 | 0.21 | 0.209 | 21 | 1.00 | yes |
| agg-float | 0.66 | 0.658 | 22 | 0.65 | 0.651 | 22 | 0.99 | yes |
| trig-plain | 0.37 | 0.364 | 22 | 0.36 | 0.361 | 22 | 0.99 | yes |
| trig-neg | 0.37 | 0.368 | 22 | 0.37 | 0.368 | 22 | 1.00 | yes |
| trig-inf | 0.35 | 0.349 | 41 | 0.35 | 0.351 | 41 | 1.00 | yes |
| rel-plain | 0.33 | 0.323 | 22 | 0.31 | 0.309 | 22 | 0.96 | yes |
| rel-neg | 0.42 | 0.418 | 22 | 0.42 | 0.418 | 22 | 1.00 | yes |
| lp-reach | 0.24 | 0.238 | 22 | 0.24 | 0.238 | 22 | 1.00 | yes |
| lp-reach5 | 0.24 | 0.242 | 22 | 0.24 | 0.240 | 22 | 0.99 | yes |
| lp-once | 0.43 | 0.430 | 22 | 0.44 | 0.438 | 22 | 1.02 | yes |
| lp-count | 0.39 | 0.390 | 22 | 0.40 | 0.396 | 22 | 1.01 | yes |
| lp-chain | 2.00 | 2.000 | 34 | 2.05 | 2.042 | 34 | 1.02 | yes |
| der-hist5 | 0.29 | 0.286 | 22 | 0.29 | 0.286 | 22 | 1.00 | yes |
| der-hist20 | 0.11 | 0.108 | 21 | 0.11 | 0.106 | 21 | 0.99 | yes |
| der-always5 | 0.29 | 0.292 | 22 | 0.29 | 0.290 | 22 | 0.99 | yes |
| der-equiv | 0.33 | 0.327 | 22 | 0.33 | 0.327 | 22 | 1.00 | yes |
| vm-frztrig | 0.23 | 0.226 | 22 | 0.22 | 0.222 | 22 | 0.98 | yes |
| vm-frzrel | 0.24 | 0.241 | 22 | 0.24 | 0.238 | 22 | 0.99 | yes |
| probe-once50-c | 0.24 | 0.244 | 24 | 0.25 | 0.247 | 25 | 1.01 | yes |
| probe-once-c | 0.17 | 0.170 | 38 | 0.15 | 0.153 | 40 | 0.90 | yes |
| probe-once-b | 0.21 | 0.205 | 42 | 0.18 | 0.184 | 39 | 0.90 | yes |
| probe-once-eq | 0.15 | 0.147 | 35 | 0.15 | 0.147 | 35 | 1.00 | yes |
| probe-since-c | 0.23 | 0.225 | 44 | 0.19 | 0.192 | 45 | 0.85 | yes |
| probe-ev50-c | 0.24 | 0.244 | 25 | 0.24 | 0.244 | 25 | 1.00 | yes |
| probe-let-c | 0.17 | 0.174 | 39 | 0.15 | 0.155 | 40 | 0.89 | yes |
| lr-tc-c100 | 0.02 | 0.023 | 22 | 0.02 | 0.023 | 22 | 0.99 | yes |
| lr-tc-c200 | 0.08 | 0.075 | 29 | 0.08 | 0.076 | 29 | 1.01 | yes |
| lr-tc-c400 | 0.34 | 0.336 | 59 | 0.34 | 0.339 | 59 | 1.01 | yes |
| lr-tc-rand | 0.04 | 0.043 | 24 | 0.04 | 0.043 | 24 | 1.01 | yes |
| lr-tcl-c400 | 0.26 | 0.257 | 47 | 0.26 | 0.258 | 47 | 1.01 | yes |
| lr-tcl-rand | 0.04 | 0.039 | 24 | 0.04 | 0.039 | 24 | 1.00 | yes |
| lr-tc2-c100 | 0.03 | 0.027 | 22 | 0.03 | 0.026 | 22 | 0.97 | yes |
| lr-tc2-rand | 0.05 | 0.045 | 24 | 0.05 | 0.047 | 24 | 1.04 | yes |
| lr-tc2-c400 | 0.38 | 0.380 | 60 | 0.38 | 0.376 | 59 | 0.99 | yes |
| lr-tc2r-c100 | 0.03 | 0.027 | 22 | 0.03 | 0.026 | 22 | 0.97 | yes |
| lr-tc2-iso | 0.97 | 0.965 | 114 | 0.96 | 0.962 | 113 | 1.00 | yes |
| lr-cosucc-c100 | 2.39 | 2.386 | 300 | 2.43 | 2.421 | 300 | 1.01 | yes |
| lr-tc3-c100 | 1.62 | 1.610 | 231 | 1.66 | 1.653 | 231 | 1.03 | yes |
| lr-const-c400 | 0.32 | 0.319 | 55 | 0.33 | 0.323 | 55 | 1.01 | yes |
| lr-const-rand | 0.04 | 0.040 | 24 | 0.04 | 0.040 | 24 | 1.01 | yes |
| lr-tc-grow | 0.01 | 0.010 | 20 | 0.01 | 0.010 | 20 | 0.97 | yes |
| lr-reach-grow | 0.68 | 0.675 | 39 | 0.66 | 0.656 | 37 | 0.97 | yes |
| lr-reach2-grow | 0.67 | 0.672 | 39 | 0.66 | 0.659 | 39 | 0.98 | yes |
| lr-reach1-c4000 | 0.03 | 0.025 | 23 | 0.03 | 0.025 | 23 | 1.00 | yes |
| lr-reach1l-c4000 | 0.03 | 0.029 | 23 | 0.03 | 0.029 | 23 | 1.01 | yes |
| lr-reach1-gchain | 0.21 | 0.212 | 24 | 0.21 | 0.204 | 24 | 0.96 | yes |
| lr-reach1-let | 0.20 | 0.204 | 24 | 0.20 | 0.197 | 23 | 0.97 | yes |
| cstr-once50 | 1.23 | 1.226 | 23 | 1.22 | 1.215 | 23 | 0.99 | yes |
| cstr-once50-in | 1.22 | 1.221 | 23 | 1.21 | 1.204 | 23 | 0.99 | yes |
| cstr-gonce50 | 0.60 | 0.596 | 24 | 0.59 | 0.592 | 24 | 0.99 | yes |
| cstr-since20 | 0.31 | 0.312 | 22 | 0.32 | 0.315 | 22 | 1.01 | yes |
| cstr-until20 | 0.31 | 0.307 | 22 | 0.31 | 0.307 | 22 | 1.00 | yes |
| cstr-burst-u5 | 0.39 | 0.392 | 25 | 0.39 | 0.387 | 25 | 0.99 | yes |
| ceq-once50 | 0.20 | 0.204 | 22 | 0.20 | 0.204 | 22 | 1.00 | yes |
| ceq-once50-in | 0.20 | 0.195 | 22 | 0.19 | 0.194 | 22 | 0.99 | yes |
| ceq-twice50 | 0.13 | 0.128 | 21 | 0.13 | 0.126 | 21 | 0.98 | yes |
| ceq-since20 | 0.20 | 0.199 | 22 | 0.20 | 0.196 | 22 | 0.98 | yes |
| ceq-ev5 | 0.19 | 0.193 | 21 | 0.19 | 0.188 | 22 | 0.97 | yes |
| ceq-join | 0.26 | 0.259 | 22 | 0.26 | 0.257 | 22 | 0.99 | yes |
| ceq-varvar50 | 0.21 | 0.210 | 22 | 0.21 | 0.207 | 22 | 0.99 | yes |
| state-flat | 0.10 | 0.097 | 32 | 0.10 | 0.100 | 31 | 1.02 | yes |
| state-flat-f | 0.53 | 0.524 | 27 | 0.53 | 0.529 | 26 | 1.01 | yes |
| state-flat-m | 0.43 | 0.428 | 29 | 0.44 | 0.437 | 29 | 1.02 | yes |
| state-fraud | 0.15 | 0.146 | 36 | 0.14 | 0.136 | 33 | 0.93 | yes |
| state-fraud-f | 0.64 | 0.636 | 27 | 0.64 | 0.643 | 26 | 1.01 | yes |
| state-fraud-m | 0.58 | 0.574 | 29 | 0.57 | 0.569 | 28 | 0.99 | yes |
| state-ev | 0.18 | 0.181 | 41 | 0.14 | 0.139 | 36 | 0.77 | yes |
| state-since | 0.15 | 0.148 | 36 | 0.14 | 0.139 | 34 | 0.94 | yes |
| state-or | 0.13 | 0.133 | 32 | 0.12 | 0.125 | 31 | 0.93 | yes |
| state-or-f | 0.59 | 0.588 | 25 | 0.60 | 0.594 | 27 | 1.01 | yes |
| state-prev | 0.11 | 0.110 | 30 | 0.10 | 0.096 | 31 | 0.87 | yes |
| state-sel | 0.13 | 0.125 | 34 | 0.11 | 0.108 | 32 | 0.86 | yes |
| state-swap | 0.11 | 0.105 | 31 | 0.10 | 0.097 | 31 | 0.93 | yes |
| state-perm | 0.23 | 0.233 | 32 | 0.17 | 0.171 | 30 | 0.73 | yes |
| state-perm-f | 0.74 | 0.731 | 26 | 0.76 | 0.749 | 27 | 1.02 | yes |
| state-both | 0.28 | 0.275 | 30 | 0.20 | 0.203 | 30 | 0.74 | yes |
| state-neg | 0.15 | 0.151 | 36 | 0.13 | 0.130 | 33 | 0.86 | yes |
| state-neg-f | 0.58 | 0.584 | 27 | 0.58 | 0.584 | 27 | 1.00 | yes |
| state-negwin | 0.20 | 0.204 | 39 | 0.18 | 0.183 | 37 | 0.90 | yes |
| state-negflat | 0.10 | 0.096 | 31 | 0.09 | 0.092 | 31 | 0.96 | yes |
| state-semi | 0.68 | 0.676 | 39 | 0.68 | 0.682 | 39 | 1.01 | yes |
| state-two | 1.06 | 1.054 | 28 | 1.00 | 0.997 | 29 | 0.95 | yes |
| state-two-f | 0.92 | 0.908 | 28 | 0.91 | 0.906 | 28 | 1.00 | yes |
| state-three | 0.22 | 0.222 | 35 | 0.22 | 0.215 | 35 | 0.97 | yes |
| state-tri | 0.64 | 0.639 | 34 | 0.64 | 0.640 | 31 | 1.00 | yes |
| state-letpast | 0.09 | 0.091 | 30 | 0.09 | 0.089 | 30 | 0.99 | yes |
| state-letpast-m | 0.38 | 0.381 | 58 | 0.39 | 0.385 | 58 | 1.01 | yes |
| state-alt | 0.97 | 0.970 | 37 | 0.99 | 0.987 | 37 | 1.02 | yes |
| state-alt-idle | 0.52 | 0.520 | 37 | 0.54 | 0.537 | 38 | 1.03 | yes |
| state-jitter | 0.51 | 0.510 | 24 | 0.50 | 0.500 | 24 | 0.98 | yes |
| state-sat | 0.98 | 0.976 | 124 | 0.96 | 0.954 | 116 | 0.98 | yes |
| state-sat-semi | 0.85 | 0.847 | 115 | 0.81 | 0.811 | 120 | 0.96 | yes |
| state-ex | 0.28 | 0.283 | 33 | 0.17 | 0.166 | 33 | 0.59 | yes |
| state-notex | 0.28 | 0.280 | 33 | 0.17 | 0.171 | 31 | 0.61 | yes |
| state-notex-f | 0.80 | 0.797 | 27 | 0.81 | 0.808 | 26 | 1.01 | yes |
| state-ex-sel | 0.27 | 0.266 | 33 | 0.17 | 0.168 | 33 | 0.63 | yes |
| state-assign | 0.22 | 0.217 | 33 | 0.15 | 0.148 | 30 | 0.68 | yes |
| state-idle-key | 0.23 | 0.225 | 41 | 0.15 | 0.150 | 38 | 0.67 | yes |
