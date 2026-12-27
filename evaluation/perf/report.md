# Performance suite: verimon/old vs verimon vs verimon/prev

415 formulas, 39 families; two interleaved runs of 3 repetitions (best of all), and 12 further repetitions of 71 formulas (those more than 1.08x slower than a version, or at 0.7 to 0.9 of the time of `verimon/prev`), timeout 5 s per run, one worker.

## Floors and net times

A formula's floor is the CPU time of a formula that reads the same log and the events of the same predicates and outputs nothing; net = CPU time - floor is what its operators cost (net times below 0.05 s are mostly noise).

| floor | formula | verimon/old CPU s | verimon CPU s | verimon/prev CPU s | formulas |
|---|---|---|---|---|---|
| floor~altidle~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.061 | 0.058 | 0.060 | 1 |
| floor~altidle~none | `FALSE` | 0.024 | 0.019 | 0.019 | 0 |
| floor~alt~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.063 | 0.062 | 0.069 | 1 |
| floor~alt~none | `FALSE` | 0.027 | 0.022 | 0.020 | 0 |
| floor~base~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.162 | 0.129 | 0.129 | 60 |
| floor~base~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.220 | 0.189 | 0.192 | 79 |
| floor~base~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.233 | 0.205 | 0.202 | 35 |
| floor~base~A+B+C+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.293 | 0.235 | 0.271 | 1 |
| floor~base~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.246 | 0.206 | 0.211 | 6 |
| floor~base~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.178 | 0.140 | 0.138 | 26 |
| floor~base~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.179 | 0.150 | 0.150 | 3 |
| floor~base~B | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.162 | 0.132 | 0.126 | 1 |
| floor~base~B+C | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.173 | 0.146 | 0.141 | 10 |
| floor~base~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.116 | 0.078 | 0.082 | 12 |
| floor~base~D | `(EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.118 | 0.088 | 0.090 | 10 |
| floor~base~none | `FALSE` | 0.098 | 0.067 | 0.069 | 0 |
| floor~burst~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.221 | 0.193 | 0.189 | 11 |
| floor~burst~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.241 | 0.206 | 0.235 | 2 |
| floor~burst~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.182 | 0.146 | 0.148 | 1 |
| floor~burst~none | `FALSE` | 0.104 | 0.071 | 0.070 | 0 |
| floor~chain100~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.006 | 0.005 | 5 |
| floor~chain100~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~chain200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 1 |
| floor~chain200~none | `FALSE` | 0.003 | 0.006 | 0.006 | 0 |
| floor~chain4000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.008 | 0.010 | 0.010 | 2 |
| floor~chain4000~none | `FALSE` | 0.004 | 0.006 | 0.006 | 0 |
| floor~chain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 4 |
| floor~chain400~none | `FALSE` | 0.003 | 0.006 | 0.006 | 0 |
| floor~dom1000~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.157 | 0.123 | 0.137 | 1 |
| floor~dom1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.222 | 0.208 | 0.216 | 3 |
| floor~dom1000~none | `FALSE` | 0.097 | 0.066 | 0.081 | 0 |
| floor~dom50~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.151 | 0.121 | 0.123 | 3 |
| floor~dom50~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.209 | 0.178 | 0.217 | 5 |
| floor~dom50~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.114 | 0.073 | 0.073 | 1 |
| floor~dom50~none | `FALSE` | 0.095 | 0.061 | 0.061 | 0 |
| floor~fast~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.080 | 0.066 | 0.067 | 2 |
| floor~fast~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.122 | 0.109 | 0.109 | 6 |
| floor~fast~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.128 | 0.111 | 0.110 | 1 |
| floor~fast~none | `FALSE` | 0.045 | 0.032 | 0.033 | 0 |
| floor~fewb~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.013 | 0.015 | 0.015 | 3 |
| floor~fewb~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.016 | 0.017 | 0.017 | 1 |
| floor~fewb~none | `FALSE` | 0.009 | 0.010 | 0.010 | 0 |
| floor~gchain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.007 | 2 |
| floor~gchain400~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~grow~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.007 | 0.006 | 3 |
| floor~grow~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~iso100k~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.109 | 0.099 | 0.101 | 1 |
| floor~iso100k~none | `FALSE` | 0.023 | 0.019 | 0.018 | 0 |
| floor~jitter~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.049 | 0.045 | 0.045 | 1 |
| floor~jitter~none | `FALSE` | 0.023 | 0.018 | 0.023 | 0 |
| floor~long~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.197 | 0.156 | 0.192 | 3 |
| floor~long~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.290 | 0.238 | 0.226 | 6 |
| floor~long~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.227 | 0.196 | 0.195 | 1 |
| floor~long~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.159 | 0.115 | 0.116 | 2 |
| floor~long~none | `FALSE` | 0.134 | 0.090 | 0.092 | 0 |
| floor~mid~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.031 | 0.032 | 0.033 | 2 |
| floor~mid~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.033 | 0.032 | 0.033 | 1 |
| floor~mid~none | `FALSE` | 0.016 | 0.014 | 0.014 | 0 |
| floor~miss~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.032 | 0.029 | 0.035 | 1 |
| floor~miss~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.043 | 0.040 | 0.039 | 1 |
| floor~miss~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.044 | 0.040 | 0.042 | 1 |
| floor~miss~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.035 | 0.030 | 0.031 | 4 |
| floor~miss~none | `FALSE` | 0.022 | 0.018 | 0.018 | 0 |
| floor~rand200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.005 | 4 |
| floor~rand200~none | `FALSE` | 0.003 | 0.005 | 0.006 | 0 |
| floor~rate10~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.052 | 0.044 | 0.043 | 1 |
| floor~rate10~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.065 | 0.063 | 0.065 | 2 |
| floor~rate10~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.078 | 0.066 | 0.065 | 1 |
| floor~rate10~none | `FALSE` | 0.033 | 0.026 | 0.026 | 0 |
| floor~rate20~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.115 | 0.112 | 0.101 | 4 |
| floor~rate20~none | `FALSE` | 0.058 | 0.044 | 0.041 | 0 |
| floor~rate80~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.354 | 0.288 | 0.254 | 1 |
| floor~rate80~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.457 | 0.378 | 0.385 | 2 |
| floor~rate80~none | `FALSE` | 0.218 | 0.122 | 0.126 | 0 |
| floor~satur~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.212 | 0.226 | 0.197 | 1 |
| floor~satur~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.215 | 0.187 | 0.185 | 1 |
| floor~satur~none | `FALSE` | 0.069 | 0.047 | 0.048 | 0 |
| floor~skew2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.023 | 0.023 | 0.027 | 1 |
| floor~skew2000~none | `FALSE` | 0.010 | 0.011 | 0.011 | 0 |
| floor~slow~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.013 | 0.016 | 0.016 | 1 |
| floor~slow~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.014 | 0.016 | 0.016 | 28 |
| floor~slow~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.015 | 0.016 | 0.016 | 7 |
| floor~slow~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.013 | 0.015 | 0.015 | 1 |
| floor~slow~none | `FALSE` | 0.009 | 0.011 | 0.010 | 0 |
| floor~tp1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.052 | 0.047 | 0.044 | 1 |
| floor~tp1000~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.046 | 0.044 | 0.044 | 1 |
| floor~tp1000~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.034 | 0.032 | 0.032 | 2 |
| floor~tp1000~none | `FALSE` | 0.022 | 0.019 | 0.018 | 0 |
| floor~tp250~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.016 | 0.016 | 0.017 | 2 |
| floor~tp250~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.013 | 0.014 | 0.013 | 4 |
| floor~tp250~none | `FALSE` | 0.009 | 0.010 | 0.009 | 0 |
| floor~tp500~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.024 | 0.024 | 0.024 | 1 |
| floor~tp500~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.024 | 0.026 | 0.026 | 3 |
| floor~tp500~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.021 | 0.020 | 0.020 | 18 |
| floor~tp500~none | `FALSE` | 0.013 | 0.013 | 0.013 | 0 |
| floor~uni2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.024 | 0.026 | 0.027 | 2 |
| floor~uni2000~none | `FALSE` | 0.010 | 0.011 | 0.011 | 0 |

verimon/old: the floor is a median 49% of a formula's CPU time; more than half on 182 of 379 formulas, more than 80% on 65; the net time is at least 0.05 s on 292.

verimon: the floor is a median 46% of a formula's CPU time; more than half on 192 of 415 formulas, more than 80% on 64; the net time is at least 0.05 s on 308.

verimon/prev: the floor is a median 46% of a formula's CPU time; more than half on 193 of 410 formulas, more than 80% on 67; the net time is at least 0.05 s on 305.

verimon/verimon/old: geometric mean of the net CPU times 0.65 over the 280 formulas with a net time of at least 0.05 s for both (median 0.96); of the floors, 0.96.

verimon/prev/verimon/old: geometric mean of the net CPU times 0.67 over the 278 formulas with a net time of at least 0.05 s for both (median 0.97); of the floors, 0.97.

## verimon against verimon/old

| | verimon/old | verimon |
|---|---|---|
| ok | 379 | 415 |
| timeout | 12 | 0 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 379 formulas both finish: geometric mean of verimon/verimon/old = **0.69**, median 0.89, 322 where verimon is faster, 172 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/old = **0.69**, median 0.89.
Peak RSS: geometric mean of verimon/verimon/old = **1.49**, median 1.66, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.86 | 0.76 | 0.94 | 0.87 | 1.73 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.88 | 0.81 | 0.95 | 0.89 | 1.71 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.43 | 0.11 | 0.92 | 0.43 | 1.22 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.86 | 0.80 | 0.89 | 0.86 | 1.73 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.80 | 0.69 | 0.90 | 0.80 | 1.68 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.87 | 0.81 | 0.91 | 0.87 | 1.72 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.80 | 0.72 | 0.90 | 0.80 | 1.71 | 0 | 0 | 0 |
| once | 16 | 16 | 0.94 | 0.69 | 1.08 | 0.94 | 1.47 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.93 | 0.88 | 0.96 | 0.93 | 1.67 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 1.01 | 0.98 | 1.04 | 1.00 | 1.64 | 0 | 0 | 0 |
| since | 13 | 13 | 0.93 | 0.84 | 1.03 | 0.94 | 1.52 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.96 | 0.76 | 1.09 | 0.96 | 1.51 | 0 | 0 | 0 |
| until | 6 | 6 | 0.95 | 0.90 | 1.01 | 0.95 | 1.59 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.95 | 0.85 | 1.07 | 0.95 | 1.45 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.93 | 0.57 | 1.09 | 0.93 | 1.63 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.83 | 0.78 | 0.90 | 0.82 | 1.70 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.91 | 0.75 | 1.07 | 0.91 | 1.60 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.90 | 0.82 | 0.96 | 0.89 | 1.70 | 0 | 0 | 0 |
| let | 4 | 4 | 0.90 | 0.85 | 0.94 | 0.89 | 1.71 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.84 | 0.71 | 0.94 | 0.83 | 1.68 | 0 | 0 | 0 |
| long | 12 | 12 | 0.93 | 0.78 | 1.06 | 0.93 | 1.48 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.94 | 0.84 | 1.06 | 0.94 | 1.60 | 0 | 0 | 0 |
| match | 11 | 11 | 0.85 | 0.70 | 0.94 | 0.86 | 1.68 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.89 | 0.82 | 0.96 | 0.88 | 1.55 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.10 | 0.07 | 0.19 | 0.10 | 1.40 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.97 | 0.43 | 1.25 | 0.96 | 1.60 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.79 | 0.56 | 0.94 | 0.79 | 1.19 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.19 | 0.07 | 0.72 | 0.19 | 0.29 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.96 | 0.88 | 1.03 | 0.96 | 1.24 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.86 | 0.82 | 0.90 | 0.87 | 1.72 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.83 | 0.67 | 0.91 | 0.84 | 1.68 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.91 | 0.80 | 1.01 | 0.91 | 1.67 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.84 | 0.67 | 0.92 | 0.85 | 1.65 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.97 | 0.90 | 1.03 | 0.97 | 1.34 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.64 | 0.38 | 1.02 | 0.64 | 1.48 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.32 | 0.11 | 0.80 | 0.32 | 1.54 | 0 | 0 | 0 |
| state | 42 | 41 | 0.21 | 0.04 | 1.15 | 0.21 | 1.38 | 1 | 0 | 0 |
| aggstate | 16 | 10 | 0.49 | 0.05 | 1.10 | 0.49 | 1.58 | 6 | 0 | 0 |

### Where verimon is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 1.25 |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.49 | 0.56 | 1.15 |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.04 | 0.04 | 1.13 |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.16 | 0.18 | 1.11 |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.03 | 0.03 | 1.11 |
| agg-tests | slow | `LET q(x,r) = (r <- MAX y; x ((ONCE[0,100] A(x,y)) OR (ONCE[0,100] B(x,y)))) IN (A(x,r) AND NOT q(x,r)) OR (B(x,r) AND NOT q(x,r)) OR (A(r,x) AND NOT q(x,r)) OR (B(r,x) AND NOT q(x,r)) OR ((ONCE[0,3] A(r,x)) AND NOT q(x,r)) OR ((ONCE[0,4] A(r,x)) AND NOT q(x,r))` | 0.96 | 1.06 | 1.10 |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | 1.09 | 1.19 | 1.09 |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.70 | 1.85 | 1.09 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.01 | 0.01 | 1.09 |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.74 | 0.79 | 1.08 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.56 | 1.67 | 1.07 |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | 0.69 | 0.74 | 1.07 |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | 1.29 | 1.38 | 1.07 |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | 1.05 | 1.12 | 1.07 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.48 | 1.57 | 1.07 |

### Where verimon is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.06 | 0.09 | 0.04 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.31 | 0.10 | 0.04 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 2.39 | 0.11 | 0.05 |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | 3.47 | 0.17 | 0.05 |
| agg-cntor | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND B(x,z)` | 2.00 | 0.10 | 0.05 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 2.93 | 0.15 | 0.05 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.84 | 0.10 | 0.06 |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 2.85 | 0.16 | 0.06 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 2.62 | 0.15 | 0.06 |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 3.27 | 0.20 | 0.06 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.20 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.35 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.48 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.75 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.78 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.22 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.42 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.06 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.28 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.21 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.28 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.81 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.96 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.27 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.30 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.55 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.50 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.17 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.19 s |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.13 s |
| agg-cntlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- CNT y; x q(x,y)) AND B(x,z)` | timeout | 0.26 s |
| agg-cntand | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | timeout | 0.39 s |
| agg-antimany | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT (EXISTS x. ONCE[0,300] A(x,y)))) AND B(x,z)` | timeout | 0.69 s |
| agg-medlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- MED y; x q(x,y)) AND B(x,z)` | timeout | 0.24 s |
| agg-three | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN ((r <- SUM y; x q(x,y)) AND B(x,z)) OR ((r <- CNT y; x q(x,y)) AND B(x,z)) OR ((r <- MAX y; x q(x,y)) AND B(x,z))` | timeout | 0.53 s |
| agg-big | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND ONCE[0,300] A(x,z)` | timeout | 4.23 s |

## verimon/prev against verimon/old

| | verimon/old | verimon/prev |
|---|---|---|
| ok | 379 | 410 |
| timeout | 12 | 5 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 379 formulas both finish: geometric mean of verimon/prev/verimon/old = **0.70**, median 0.90, 312 where verimon/prev is faster, 173 within 10%, 0 where verimon/prev is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/prev/verimon/old = **0.71**, median 0.89.
Peak RSS: geometric mean of verimon/prev/verimon/old = **1.42**, median 1.58, 0 formulas where verimon/prev needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/prev/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon/prev timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.85 | 0.74 | 0.94 | 0.86 | 1.64 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.91 | 0.84 | 1.06 | 0.91 | 1.62 | 0 | 0 | 0 |
| cyclic | 8 | 8 | 0.44 | 0.11 | 0.91 | 0.43 | 1.15 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.86 | 0.77 | 0.92 | 0.86 | 1.64 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.81 | 0.65 | 0.93 | 0.81 | 1.60 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.87 | 0.81 | 0.93 | 0.88 | 1.63 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.82 | 0.72 | 0.91 | 0.81 | 1.62 | 0 | 0 | 0 |
| once | 16 | 16 | 0.94 | 0.71 | 1.18 | 0.94 | 1.40 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.91 | 0.86 | 0.96 | 0.92 | 1.58 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 1.03 | 1.00 | 1.08 | 1.02 | 1.57 | 0 | 0 | 0 |
| since | 13 | 13 | 0.93 | 0.81 | 1.03 | 0.93 | 1.45 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.94 | 0.75 | 1.05 | 0.94 | 1.45 | 0 | 0 | 0 |
| until | 6 | 6 | 0.96 | 0.90 | 1.04 | 0.95 | 1.52 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.95 | 0.88 | 1.03 | 0.94 | 1.42 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.93 | 0.56 | 1.06 | 0.93 | 1.55 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.85 | 0.75 | 0.90 | 0.85 | 1.64 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.92 | 0.74 | 1.05 | 0.92 | 1.54 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.92 | 0.84 | 1.00 | 0.92 | 1.62 | 0 | 0 | 0 |
| let | 4 | 4 | 0.88 | 0.85 | 0.92 | 0.88 | 1.62 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.85 | 0.70 | 0.95 | 0.85 | 1.58 | 0 | 0 | 0 |
| long | 12 | 12 | 0.93 | 0.75 | 1.04 | 0.93 | 1.42 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.93 | 0.87 | 1.00 | 0.93 | 1.53 | 0 | 0 | 0 |
| match | 11 | 11 | 0.83 | 0.71 | 0.90 | 0.85 | 1.59 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.89 | 0.80 | 1.00 | 0.89 | 1.48 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.10 | 0.07 | 0.19 | 0.10 | 1.32 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.97 | 0.41 | 1.17 | 0.97 | 1.53 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.80 | 0.54 | 0.99 | 0.79 | 1.13 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.19 | 0.07 | 0.76 | 0.19 | 0.28 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.95 | 0.91 | 0.99 | 0.94 | 1.20 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.87 | 0.79 | 1.07 | 0.86 | 1.62 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.81 | 0.68 | 0.89 | 0.83 | 1.60 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.93 | 0.79 | 1.11 | 0.93 | 1.59 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.85 | 0.64 | 0.93 | 0.86 | 1.56 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.95 | 0.88 | 1.03 | 0.95 | 1.29 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.67 | 0.41 | 0.95 | 0.67 | 1.42 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.33 | 0.12 | 0.80 | 0.33 | 1.46 | 0 | 0 | 0 |
| state | 42 | 41 | 0.22 | 0.04 | 1.22 | 0.22 | 1.34 | 1 | 0 | 0 |
| aggstate | 16 | 10 | 0.93 | 0.52 | 1.15 | 0.92 | 1.53 | 6 | 5 | 0 |

### Where verimon/prev is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon/prev s | ratio |
|---|---|---|---|---|---|
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | 2.97 | 3.62 | 1.22 |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.74 | 0.86 | 1.18 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.01 | 0.01 | 1.17 |
| agg-tests | slow | `LET q(x,r) = (r <- MAX y; x ((ONCE[0,100] A(x,y)) OR (ONCE[0,100] B(x,y)))) IN (A(x,r) AND NOT q(x,r)) OR (B(x,r) AND NOT q(x,r)) OR (A(r,x) AND NOT q(x,r)) OR (B(r,x) AND NOT q(x,r)) OR ((ONCE[0,3] A(r,x)) AND NOT q(x,r)) OR ((ONCE[0,4] A(r,x)) AND NOT q(x,r))` | 0.96 | 1.10 | 1.15 |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.04 | 0.04 | 1.13 |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.03 | 0.03 | 1.12 |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.16 | 0.18 | 1.12 |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | 1.83 | 2.04 | 1.11 |
| agg-avguses | slow | `LET q(x,y) = ONCE[0,100] (EXISTS u. A(x,u) AND y = i2f(u)) IN LET s(r,x) = (r <- AVG y; x q(x,y)) IN ((s(r,x) AND B(x,z)) OR (s(r,z) AND B(x,z))) OR (s(r,x) AND C(x) AND z = x)` | 2.62 | 2.86 | 1.09 |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 1.09 |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | 1.08 |
| agg-cntor | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND B(x,z)` | 2.00 | 2.16 | 1.08 |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | 1.40 | 1.52 | 1.08 |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 0.29 | 0.31 | 1.07 |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.02 | 0.02 | 1.07 |

### Where verimon/prev is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon/prev s | ratio |
|---|---|---|---|---|---|
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.06 | 0.08 | 0.04 |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.31 | 0.10 | 0.04 |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | 3.47 | 0.16 | 0.05 |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 2.39 | 0.11 | 0.05 |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.84 | 0.10 | 0.05 |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 2.93 | 0.16 | 0.05 |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 2.85 | 0.15 | 0.05 |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 2.62 | 0.15 | 0.06 |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 3.27 | 0.20 | 0.06 |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 2.56 | 0.17 | 0.07 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon/prev |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.20 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.34 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.48 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.71 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.79 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.24 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.42 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.06 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.27 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.21 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.27 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.83 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.96 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.23 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.29 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.56 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.52 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.17 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.18 s |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.13 s |
| agg-cntlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- CNT y; x q(x,y)) AND B(x,z)` | timeout | timeout |
| agg-cntand | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | timeout | timeout |
| agg-antimany | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT (EXISTS x. ONCE[0,300] A(x,y)))) AND B(x,z)` | timeout | timeout |
| agg-medlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- MED y; x q(x,y)) AND B(x,z)` | timeout | timeout |
| agg-three | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN ((r <- SUM y; x q(x,y)) AND B(x,z)) OR ((r <- CNT y; x q(x,y)) AND B(x,z)) OR ((r <- MAX y; x q(x,y)) AND B(x,z))` | timeout | timeout |
| agg-big | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND ONCE[0,300] A(x,z)` | timeout | 4.69 s |

## All formulas

Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.

| name | log | formula | verimon/old s | verimon/old CPU s | verimon/old net s | verimon/old MB | verimon s | verimon CPU s | verimon net s | verimon MB | verimon/prev s | verimon/prev CPU s | verimon/prev net s | verimon/prev MB | ratio | agree | why |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| join-both | base | `A(x,y) AND B(x,y)` | 0.23 | 0.23 | 0.01 | 13 | 0.21 | 0.21 | 0.02 | 23 | 0.21 | 0.21 | 0.02 | 22 | 0.89 | yes | equi-join on both columns: a set intersection |
| join-one | base | `A(x,y) AND B(y,z)` | 0.26 | 0.26 | 0.04 | 13 | 0.24 | 0.24 | 0.05 | 23 | 0.25 | 0.25 | 0.06 | 22 | 0.90 | yes | one shared column, the common case |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.27 | 0.27 | 0.05 | 13 | 0.26 | 0.25 | 0.07 | 23 | 0.24 | 0.24 | 0.05 | 22 | 0.94 | yes | both columns shared, permuted: the index must reorder |
| join-first | base | `A(x,y) AND B(z,x)` | 0.30 | 0.30 | 0.08 | 13 | 0.26 | 0.26 | 0.07 | 23 | 0.26 | 0.26 | 0.06 | 22 | 0.84 | yes | shared column in different positions |
| join-chain3 | base | `A(x,y) AND B(y,z) AND C(z)` | 0.28 | 0.28 | 0.04 | 13 | 0.23 | 0.22 | 0.02 | 23 | 0.22 | 0.22 | 0.02 | 22 | 0.81 | yes | a chain closed by a unary filter |
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | 0.30 | 0.30 | 0.08 | 13 | 0.28 | 0.28 | 0.09 | 23 | 0.27 | 0.27 | 0.08 | 22 | 0.93 | yes | four-way chain: the multi-way join |
| join-ternary | base | `A(x,y) AND D(y,z,w)` | 0.22 | 0.20 | 0.02 | 13 | 0.17 | 0.17 | 0.02 | 22 | 0.16 | 0.16 | 0.01 | 21 | 0.76 | yes | binary with ternary |
| join-self3 | base | `D(x,y,z) AND D(z,y,x)` | 0.13 | 0.13 | 0.01 | 13 | 0.10 | 0.10 | 0.01 | 22 | 0.10 | 0.10 | 0.01 | 20 | 0.76 | yes | ternary self-join, all columns permuted |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.24 | 0.24 | 0.01 | 13 | 0.21 | 0.21 | 0.00 | 23 | 0.21 | 0.21 | 0.01 | 22 | 0.87 | yes | intersection with unary filters on both columns |
| join-rate10 | rate10 | `A(x,y) AND B(y,z)` | 0.07 | 0.07 | 0.01 | 13 | 0.07 | 0.07 | 0.01 | 22 | 0.08 | 0.07 | 0.01 | 21 | 0.95 | yes | 10 events per predicate per time point |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 0.27 | 0.27 | 0.05 | 13 | 0.24 | 0.24 | 0.05 | 23 | 0.24 | 0.24 | 0.05 | 22 | 0.90 | yes | 40 (the base log) |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 0.59 | 0.58 | 0.13 | 14 | 0.52 | 0.52 | 0.14 | 23 | 0.56 | 0.56 | 0.17 | 22 | 0.89 | yes | 80: result size grows with the square of the rate |
| join-dom50 | dom50 | `A(x,y) AND B(y,z)` | 0.32 | 0.30 | 0.09 | 13 | 0.26 | 0.26 | 0.08 | 23 | 0.27 | 0.27 | 0.05 | 22 | 0.81 | yes | small domain: many matches per key |
| join-dom1000 | dom1000 | `A(x,y) AND B(y,z)` | 0.26 | 0.26 | 0.03 | 13 | 0.22 | 0.22 | 0.01 | 23 | 0.22 | 0.22 | 0.00 | 22 | 0.84 | yes | large domain: few matches, more distinct keys |
| tri-base | base | `A(x,y) AND B(y,z) AND A(z,x)` | 0.30 | 0.30 | 0.08 | 13 | 0.28 | 0.28 | 0.09 | 23 | 0.27 | 0.27 | 0.08 | 22 | 0.92 | yes | a triangle over 40 tuples per operand: almost no result |
| tri-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,x)` | 0.34 | 0.33 | 0.12 | 13 | 0.30 | 0.30 | 0.12 | 23 | 0.31 | 0.30 | 0.09 | 22 | 0.89 | yes | a small domain: more partial results |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 0.18 | 0.17 | 0.15 | 25 | 0.12 | 0.12 | 0.09 | 28 | 0.12 | 0.12 | 0.09 | 27 | 0.69 | yes | uniform: the pairwise join has five times the tuples of an operand |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | 1.00 | 1.00 | 0.98 | 57 | 0.21 | 0.21 | 0.18 | 31 | 0.22 | 0.22 | 0.19 | 28 | 0.21 | yes | skewed: a few nodes with most of the edges make the pairwise join large |
| cyc4-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,x)` | 0.40 | 0.39 | 0.18 | 13 | 0.34 | 0.34 | 0.17 | 23 | 0.34 | 0.34 | 0.12 | 22 | 0.87 | yes | a cycle of four over small tables |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | 0.82 | 0.81 | 0.79 | 45 | 0.43 | 0.42 | 0.40 | 33 | 0.46 | 0.45 | 0.42 | 32 | 0.52 | yes | a cycle of four: two joins grow before the last operand closes it |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.41 | 0.41 | 0.36 | 15 | 0.04 | 0.04 | -0.00 | 22 | 0.04 | 0.04 | -0.00 | 21 | 0.11 | yes | the first two operands share no column: a cross product in the order of the formula |
| order-window | tp250 | `(ONCE[0,20] A(x,y)) AND (ONCE[0,20] B(y,z)) AND C(x)` | 0.42 | 0.42 | 0.40 | 17 | 0.09 | 0.08 | 0.07 | 25 | 0.09 | 0.08 | 0.07 | 24 | 0.20 | yes | two windows are joined before the small table that restricts them |
| andnot-both | base | `A(x,y) AND NOT B(x,y)` | 0.26 | 0.26 | 0.04 | 13 | 0.23 | 0.23 | 0.04 | 23 | 0.23 | 0.23 | 0.03 | 22 | 0.88 | yes | difference on both columns |
| andnot-one | base | `A(x,y) AND NOT C(x)` | 0.23 | 0.22 | 0.05 | 13 | 0.18 | 0.18 | 0.04 | 22 | 0.17 | 0.17 | 0.04 | 22 | 0.80 | yes | anti-join on one column |
| andnot-swap | base | `A(x,y) AND NOT B(y,x)` | 0.29 | 0.29 | 0.07 | 13 | 0.25 | 0.25 | 0.06 | 23 | 0.26 | 0.25 | 0.06 | 22 | 0.86 | yes | permuted |
| andnot-exists | base | `A(x,y) AND NOT (EXISTS z. B(x,z))` | 0.33 | 0.33 | 0.11 | 13 | 0.27 | 0.27 | 0.08 | 23 | 0.28 | 0.27 | 0.08 | 22 | 0.82 | yes | projection, then anti-join |
| andnot-wide | base | `D(x,y,z) AND NOT A(x,y)` | 0.19 | 0.19 | 0.01 | 13 | 0.16 | 0.16 | 0.01 | 22 | 0.16 | 0.16 | 0.01 | 21 | 0.84 | yes | ternary minus binary |
| andnot-chain | base | `A(x,y) AND B(y,z) AND NOT A(z,x)` | 0.31 | 0.31 | 0.09 | 13 | 0.28 | 0.27 | 0.08 | 23 | 0.28 | 0.28 | 0.09 | 22 | 0.89 | yes | anti-join after a join |
| andnot-dom50 | dom50 | `A(x,y) AND NOT B(x,y)` | 0.25 | 0.25 | 0.04 | 13 | 0.22 | 0.22 | 0.04 | 23 | 0.22 | 0.22 | 0.00 | 22 | 0.89 | yes | small domain: most tuples are removed |
| andnot-dom1000 | dom1000 | `A(x,y) AND NOT B(x,y)` | 0.26 | 0.25 | 0.03 | 13 | 0.22 | 0.22 | 0.01 | 23 | 0.22 | 0.22 | 0.00 | 22 | 0.86 | yes | large domain: almost nothing is removed |
| rel-lt | base | `A(x,y) AND x < y` | 0.19 | 0.19 | 0.03 | 13 | 0.15 | 0.15 | 0.02 | 22 | 0.16 | 0.15 | 0.02 | 21 | 0.80 | yes | a filter that keeps half |
| rel-eq | base | `A(x,y) AND x = y` | 0.18 | 0.17 | 0.01 | 13 | 0.14 | 0.14 | 0.01 | 22 | 0.14 | 0.14 | 0.01 | 21 | 0.78 | yes | a filter that keeps almost nothing |
| rel-const | base | `A(x,y) AND x < 20` | 0.17 | 0.17 | 0.01 | 13 | 0.14 | 0.13 | 0.01 | 22 | 0.14 | 0.14 | 0.01 | 21 | 0.78 | yes | constant bound |
| rel-notlt | base | `A(x,y) AND NOT x < y` | 0.23 | 0.22 | 0.05 | 13 | 0.16 | 0.16 | 0.03 | 22 | 0.15 | 0.15 | 0.02 | 21 | 0.69 | yes | negated constraint |
| rel-assign | base | `A(x,y) AND z = x + y` | 0.23 | 0.23 | 0.06 | 13 | 0.18 | 0.18 | 0.05 | 22 | 0.19 | 0.19 | 0.06 | 21 | 0.79 | yes | an assignment adds a column |
| rel-assign2 | base | `A(x,y) AND B(y,z) AND w = x + z` | 0.29 | 0.29 | 0.07 | 13 | 0.25 | 0.25 | 0.06 | 23 | 0.25 | 0.25 | 0.05 | 22 | 0.87 | yes | assignment after a join |
| rel-joinlt | base | `A(x,y) AND B(y,z) AND x < z` | 0.28 | 0.27 | 0.05 | 13 | 0.25 | 0.24 | 0.05 | 23 | 0.26 | 0.25 | 0.06 | 22 | 0.90 | yes | constraint across a join |
| rel-two | base | `A(x,y) AND x < y AND y < 100` | 0.18 | 0.18 | 0.02 | 13 | 0.15 | 0.15 | 0.02 | 22 | 0.15 | 0.15 | 0.02 | 21 | 0.80 | yes | two constraints |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.28 | 0.28 | 0.06 | 13 | 0.25 | 0.25 | 0.06 | 23 | 0.26 | 0.26 | 0.07 | 22 | 0.91 | yes | union |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.26 | 0.26 | 0.04 | 13 | 0.23 | 0.23 | 0.04 | 23 | 0.23 | 0.23 | 0.04 | 22 | 0.87 | yes | union of filtered operands |
| exists-one | base | `EXISTS y. A(x,y)` | 0.23 | 0.23 | 0.07 | 13 | 0.19 | 0.19 | 0.06 | 22 | 0.19 | 0.19 | 0.06 | 21 | 0.81 | yes | projection |
| exists-join | base | `(EXISTS x. A(x,y)) AND B(y,z)` | 0.26 | 0.26 | 0.04 | 13 | 0.23 | 0.22 | 0.04 | 23 | 0.23 | 0.23 | 0.04 | 22 | 0.88 | yes | projection feeding a join |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.27 | 0.27 | 0.04 | 13 | 0.24 | 0.24 | 0.04 | 23 | 0.24 | 0.24 | 0.04 | 22 | 0.90 | yes | quantifier over a join, guarded |
| exists-wide | base | `(EXISTS z. D(x,y,z)) AND NOT A(x,y)` | 0.20 | 0.20 | 0.02 | 13 | 0.17 | 0.17 | 0.02 | 22 | 0.17 | 0.17 | 0.02 | 21 | 0.84 | yes | projection of a ternary, then anti-join |
| prev-unary | base | `PREV[0,1] C(x)` | 0.12 | 0.12 | 0.00 | 13 | 0.09 | 0.09 | 0.01 | 21 | 0.09 | 0.09 | 0.00 | 20 | 0.74 | yes | one time point back |
| next-unary | base | `NEXT[0,1] C(x)` | 0.13 | 0.12 | 0.01 | 13 | 0.09 | 0.09 | 0.01 | 21 | 0.10 | 0.10 | 0.02 | 20 | 0.72 | yes | one time point ahead: a one-step buffer |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.29 | 0.28 | 0.06 | 13 | 0.22 | 0.21 | 0.02 | 23 | 0.21 | 0.20 | 0.01 | 22 | 0.76 | yes | joined with the previous table |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.29 | 0.28 | 0.06 | 13 | 0.22 | 0.22 | 0.03 | 23 | 0.21 | 0.21 | 0.02 | 22 | 0.77 | yes | joined with the next table |
| prev-first | base | `A(x,y) AND NOT PREV[0,1] A(x,y)` | 0.22 | 0.21 | 0.05 | 13 | 0.17 | 0.17 | 0.04 | 23 | 0.20 | 0.18 | 0.05 | 22 | 0.77 | yes | tuples new since the previous time point |
| prev-join3 | base | `A(x,y) AND PREV[0,1] (B(x,z) AND C(z))` | 0.26 | 0.26 | 0.02 | 13 | 0.22 | 0.22 | 0.02 | 23 | 0.22 | 0.22 | 0.02 | 22 | 0.86 | yes | Prev of a join |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.24 | 0.24 | 0.02 | 13 | 0.21 | 0.20 | 0.01 | 23 | 0.22 | 0.21 | 0.02 | 22 | 0.84 | yes | previous time point with the same timestamp |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.23 | 0.23 | 0.01 | 13 | 0.21 | 0.21 | 0.02 | 23 | 0.21 | 0.21 | 0.02 | 22 | 0.90 | yes | next time point with the same timestamp |
| once-raw0 | base | `ONCE[0,0] C(x)` | 0.14 | 0.14 | 0.02 | 13 | 0.10 | 0.10 | 0.02 | 21 | 0.10 | 0.10 | 0.02 | 20 | 0.70 | yes | the current time point only |
| once-raw5 | base | `ONCE[0,5] C(x)` | 0.19 | 0.19 | 0.07 | 13 | 0.13 | 0.13 | 0.05 | 22 | 0.14 | 0.14 | 0.06 | 21 | 0.69 | yes | unguarded, small predicate: the verdict is the window |
| once-raw20 | base | `ONCE[0,20] C(x)` | 0.20 | 0.20 | 0.08 | 13 | 0.17 | 0.17 | 0.09 | 23 | 0.16 | 0.16 | 0.08 | 21 | 0.83 | yes | window of 200 tuples, at most 200 distinct |
| once-g1 | base | `A(x,y) AND ONCE[0,1] B(x,y)` | 0.36 | 0.36 | 0.14 | 14 | 0.34 | 0.34 | 0.15 | 23 | 0.34 | 0.34 | 0.15 | 22 | 0.92 | yes | guarded: the window is probed, not printed |
| once-g5 | base | `A(x,y) AND ONCE[0,5] B(x,y)` | 0.45 | 0.45 | 0.23 | 14 | 0.43 | 0.43 | 0.24 | 23 | 0.42 | 0.42 | 0.23 | 22 | 0.96 | yes | 240 tuples in the window |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.74 | 0.73 | 0.51 | 16 | 0.79 | 0.79 | 0.60 | 26 | 0.86 | 0.82 | 0.63 | 24 | 1.08 | yes | 2000 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.56 | 1.56 | 1.34 | 35 | 1.67 | 1.65 | 1.46 | 45 | 1.55 | 1.55 | 1.36 | 43 | 1.07 | yes | 20000: half of the 40000 possible tuples |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | 1.37 | 1.37 | 1.15 | 85 | 1.35 | 1.35 | 1.16 | 95 | 1.33 | 1.33 | 1.14 | 94 | 0.99 | yes | the window saturates: every tuple has been seen |
| once-first5 | base | `A(x,y) AND NOT ONCE[1,5] A(x,y)` | 0.42 | 0.42 | 0.26 | 14 | 0.40 | 0.40 | 0.27 | 23 | 0.40 | 0.39 | 0.26 | 22 | 0.95 | yes | first occurrence within the window |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | 0.69 | 0.69 | 0.52 | 16 | 0.70 | 0.69 | 0.56 | 26 | 0.71 | 0.71 | 0.58 | 25 | 1.01 | yes |  |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | 1.44 | 1.43 | 1.27 | 36 | 1.38 | 1.38 | 1.25 | 46 | 1.41 | 1.40 | 1.27 | 44 | 0.95 | yes |  |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | 0.74 | 0.74 | 0.56 | 15 | 0.68 | 0.68 | 0.54 | 25 | 0.71 | 0.71 | 0.57 | 24 | 0.91 | yes | positive lower bound: entries wait before they count |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | 0.69 | 0.68 | 0.51 | 26 | 0.74 | 0.71 | 0.56 | 35 | 0.71 | 0.69 | 0.55 | 34 | 1.07 | yes | a long wait, a short window |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | 1.05 | 1.05 | 0.83 | 88 | 1.12 | 1.11 | 0.92 | 93 | 1.09 | 1.09 | 0.90 | 93 | 1.07 | yes | unbounded: the window only grows |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | 0.85 | 0.85 | 0.68 | 79 | 0.79 | 0.79 | 0.66 | 91 | 0.78 | 0.77 | 0.64 | 89 | 0.93 | yes | first occurrence ever |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | 0.79 | 0.79 | 0.57 | 16 | 0.78 | 0.78 | 0.59 | 26 | 0.80 | 0.80 | 0.61 | 25 | 0.99 | yes | half-open interval |
| onceex-5 | base | `C(x) AND (EXISTS y. ONCE[0,5] A(x,y))` | 0.35 | 0.34 | 0.17 | 13 | 0.33 | 0.33 | 0.19 | 23 | 0.33 | 0.33 | 0.19 | 22 | 0.96 | yes | the window is projected before the guard applies |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | 0.36 | 0.36 | 0.18 | 14 | 0.34 | 0.33 | 0.19 | 24 | 0.35 | 0.35 | 0.21 | 23 | 0.93 | yes |  |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | 0.34 | 0.34 | 0.16 | 15 | 0.32 | 0.32 | 0.18 | 24 | 0.30 | 0.30 | 0.16 | 23 | 0.96 | yes |  |
| onceex-not5 | base | `C(x) AND NOT (EXISTS y. ONCE[1,5] A(x,y))` | 0.35 | 0.35 | 0.17 | 14 | 0.32 | 0.32 | 0.18 | 23 | 0.32 | 0.32 | 0.18 | 22 | 0.91 | yes | negated |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | 0.34 | 0.34 | 0.16 | 15 | 0.30 | 0.29 | 0.15 | 24 | 0.29 | 0.29 | 0.15 | 23 | 0.88 | yes |  |
| once-rate10 | rate10 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.12 | 0.12 | 0.06 | 14 | 0.12 | 0.12 | 0.06 | 23 | 0.12 | 0.12 | 0.06 | 22 | 0.98 | yes | 200 tuples in the window |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | 1.40 | 1.40 | 0.94 | 16 | 1.45 | 1.43 | 1.06 | 26 | 1.52 | 1.48 | 1.10 | 25 | 1.04 | yes | 1600 |
| once-dom50 | dom50 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.54 | 0.54 | 0.33 | 15 | 0.56 | 0.55 | 0.38 | 24 | 0.55 | 0.55 | 0.34 | 23 | 1.03 | yes | 2500 possible tuples: the window nearly saturates |
| once-dom1000 | dom1000 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.55 | 0.55 | 0.32 | 15 | 0.55 | 0.54 | 0.33 | 24 | 0.55 | 0.55 | 0.33 | 23 | 1.00 | yes | a million possible: every tuple new |
| since-bb5 | base | `A(x,y) SINCE[0,5] B(x,y)` | 0.34 | 0.34 | 0.12 | 14 | 0.30 | 0.30 | 0.11 | 23 | 0.31 | 0.31 | 0.12 | 22 | 0.87 | yes | both binary: the left operand must hold at every time point |
| since-bb50 | base | `A(x,y) SINCE[0,50] B(x,y)` | 0.39 | 0.38 | 0.16 | 15 | 0.36 | 0.36 | 0.17 | 25 | 0.34 | 0.33 | 0.14 | 23 | 0.93 | yes |  |
| since-bb500 | base | `A(x,y) SINCE[0,500] B(x,y)` | 0.36 | 0.36 | 0.14 | 26 | 0.34 | 0.34 | 0.15 | 35 | 0.34 | 0.34 | 0.14 | 33 | 0.93 | yes |  |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 0.39 | 0.39 | 0.16 | 14 | 0.36 | 0.36 | 0.15 | 23 | 0.37 | 0.36 | 0.16 | 22 | 0.92 | yes | unary left operand |
| since-u50 | base | `B(x,y) AND (C(x) SINCE[0,50] A(x,y))` | 0.41 | 0.41 | 0.18 | 15 | 0.38 | 0.38 | 0.17 | 25 | 0.38 | 0.37 | 0.17 | 23 | 0.92 | yes |  |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 0.43 | 0.43 | 0.19 | 26 | 0.42 | 0.42 | 0.22 | 35 | 0.40 | 0.40 | 0.19 | 34 | 0.98 | yes |  |
| since-nu5 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,5] A(x,y))` | 0.64 | 0.62 | 0.39 | 14 | 0.60 | 0.60 | 0.40 | 24 | 0.59 | 0.59 | 0.39 | 23 | 0.94 | yes | negated unary left operand |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 0.71 | 0.70 | 0.46 | 16 | 0.68 | 0.67 | 0.47 | 25 | 0.69 | 0.68 | 0.48 | 24 | 0.96 | yes |  |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | 0.79 | 0.78 | 0.55 | 26 | 0.77 | 0.77 | 0.56 | 35 | 0.79 | 0.79 | 0.58 | 34 | 0.98 | yes |  |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | 0.56 | 0.56 | 0.32 | 14 | 0.57 | 0.57 | 0.36 | 24 | 0.54 | 0.54 | 0.34 | 22 | 1.03 | yes | negated binary left operand |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | 0.87 | 0.87 | 0.63 | 15 | 0.86 | 0.85 | 0.65 | 25 | 0.89 | 0.89 | 0.69 | 24 | 0.99 | yes |  |
| since-lb | base | `A(x,y) SINCE[2,500] B(x,y)` | 0.52 | 0.50 | 0.28 | 26 | 0.43 | 0.43 | 0.24 | 37 | 0.42 | 0.42 | 0.23 | 36 | 0.84 | yes | positive lower bound |
| since-inf | base | `C(x) SINCE[5,*) A(x,y)` | 0.34 | 0.34 | 0.16 | 46 | 0.29 | 0.29 | 0.15 | 56 | 0.30 | 0.30 | 0.16 | 55 | 0.86 | yes | unbounded |
| ev-g1 | base | `A(x,y) AND EVENTUALLY[0,1] B(x,y)` | 0.40 | 0.40 | 0.18 | 14 | 0.35 | 0.35 | 0.16 | 23 | 0.35 | 0.35 | 0.16 | 22 | 0.88 | yes | one time point of delay |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 0.63 | 0.63 | 0.41 | 16 | 0.65 | 0.65 | 0.46 | 25 | 0.63 | 0.63 | 0.44 | 24 | 1.03 | yes | verdicts delayed by 20 time points |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.70 | 1.69 | 1.47 | 47 | 1.85 | 1.79 | 1.60 | 57 | 1.71 | 1.70 | 1.51 | 56 | 1.09 | yes | 500 time points buffered |
| ev-n1 | base | `A(x,y) AND NOT EVENTUALLY[0,1] B(x,y)` | 0.39 | 0.39 | 0.17 | 14 | 0.37 | 0.37 | 0.18 | 23 | 0.38 | 0.38 | 0.19 | 22 | 0.95 | yes | negated (the P2 shape) |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 0.66 | 0.66 | 0.44 | 16 | 0.66 | 0.66 | 0.47 | 25 | 0.70 | 0.70 | 0.51 | 24 | 1.00 | yes |  |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | 1.85 | 1.83 | 1.61 | 48 | 1.85 | 1.85 | 1.66 | 57 | 1.70 | 1.69 | 1.50 | 56 | 1.00 | yes |  |
| ev-raw5 | base | `EVENTUALLY[0,5] C(x)` | 0.17 | 0.17 | 0.06 | 13 | 0.13 | 0.13 | 0.06 | 22 | 0.13 | 0.13 | 0.05 | 21 | 0.76 | yes | unguarded, small predicate |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | 0.36 | 0.36 | 0.18 | 14 | 0.36 | 0.36 | 0.22 | 23 | 0.35 | 0.35 | 0.21 | 22 | 1.00 | yes | quantifier over the future window |
| until-bb5 | base | `A(x,y) UNTIL[0,5] B(x,y)` | 0.36 | 0.36 | 0.14 | 14 | 0.36 | 0.36 | 0.17 | 23 | 0.37 | 0.35 | 0.16 | 22 | 1.00 | yes | both binary |
| until-bb50 | base | `A(x,y) UNTIL[0,50] B(x,y)` | 0.39 | 0.39 | 0.17 | 16 | 0.35 | 0.35 | 0.16 | 25 | 0.35 | 0.35 | 0.15 | 24 | 0.91 | yes |  |
| until-bb500 | base | `A(x,y) UNTIL[0,500] B(x,y)` | 0.38 | 0.38 | 0.16 | 30 | 0.37 | 0.37 | 0.18 | 39 | 0.38 | 0.38 | 0.19 | 38 | 0.98 | yes |  |
| until-u5 | base | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.35 | 0.35 | 0.12 | 14 | 0.31 | 0.31 | 0.11 | 24 | 0.32 | 0.32 | 0.12 | 23 | 0.90 | yes | unary left operand |
| until-u50 | base | `B(x,y) AND (C(x) UNTIL[0,50] A(x,y))` | 0.41 | 0.41 | 0.18 | 16 | 0.39 | 0.39 | 0.18 | 26 | 0.40 | 0.40 | 0.20 | 25 | 0.94 | yes |  |
| until-nu20 | base | `B(x,y) AND ((NOT C(x)) UNTIL[0,20] A(x,y))` | 0.76 | 0.76 | 0.53 | 16 | 0.77 | 0.77 | 0.56 | 26 | 0.71 | 0.71 | 0.51 | 25 | 1.01 | yes | negated unary left operand |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 0.62 | 0.62 | 0.40 | 17 | 0.62 | 0.62 | 0.43 | 27 | 0.59 | 0.59 | 0.40 | 25 | 1.00 | yes | the same timestamp only: 60 time points |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | 0.94 | 0.93 | 0.71 | 23 | 0.89 | 0.89 | 0.69 | 33 | 0.93 | 0.92 | 0.73 | 32 | 0.95 | yes | 180 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.48 | 1.47 | 1.25 | 43 | 1.57 | 1.55 | 1.36 | 48 | 1.53 | 1.52 | 1.33 | 51 | 1.07 | yes | 660 time points buffered under the conjunction |
| burst-p2 | burst | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,5] C(y)` | 0.27 | 0.27 | 0.08 | 17 | 0.23 | 0.23 | 0.08 | 26 | 0.24 | 0.24 | 0.09 | 26 | 0.86 | yes | the P2 policy shape |
| burst-u1 | burst | `A(x,y) UNTIL[0,1] B(x,y)` | 0.40 | 0.40 | 0.18 | 16 | 0.34 | 0.34 | 0.15 | 26 | 0.35 | 0.35 | 0.16 | 24 | 0.85 | yes | Until over 120 time points |
| burst-u5 | burst | `A(x,y) UNTIL[0,5] B(x,y)` | 0.37 | 0.37 | 0.15 | 20 | 0.36 | 0.36 | 0.17 | 30 | 0.35 | 0.35 | 0.16 | 29 | 0.96 | yes |  |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.43 | 0.43 | 0.19 | 24 | 0.41 | 0.41 | 0.20 | 35 | 0.41 | 0.41 | 0.18 | 34 | 0.95 | yes | unary left operand |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | 1.12 | 1.12 | 0.89 | 22 | 1.13 | 1.13 | 0.94 | 34 | 1.07 | 1.07 | 0.88 | 33 | 1.01 | yes | the past on the same log, for comparison |
| burst-p3 | burst | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.36 | 0.36 | 0.14 | 24 | 0.34 | 0.34 | 0.15 | 33 | 0.34 | 0.34 | 0.15 | 32 | 0.94 | yes | the P3 policy shape |
| nest-oo5 | base | `A(x,y) AND ONCE[0,5] (B(y,z) AND ONCE[0,5] C(z))` | 0.39 | 0.39 | 0.16 | 14 | 0.38 | 0.38 | 0.18 | 23 | 0.39 | 0.38 | 0.18 | 22 | 0.98 | yes | a window over a window |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | 0.93 | 0.92 | 0.69 | 15 | 0.89 | 0.88 | 0.68 | 24 | 0.93 | 0.91 | 0.71 | 23 | 0.96 | yes |  |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | 1.68 | 1.66 | 1.43 | 16 | 1.57 | 1.57 | 1.36 | 25 | 1.59 | 1.59 | 1.39 | 24 | 0.93 | yes |  |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | 0.57 | 0.57 | 0.49 | 16 | 0.32 | 0.32 | 0.25 | 25 | 0.32 | 0.32 | 0.25 | 24 | 0.57 | yes | a long outer window, on the thin log |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | 0.98 | 0.98 | 0.75 | 15 | 0.94 | 0.93 | 0.73 | 25 | 1.02 | 1.01 | 0.81 | 24 | 0.95 | yes | future over past |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | 0.97 | 0.97 | 0.73 | 16 | 0.96 | 0.95 | 0.75 | 26 | 1.03 | 1.02 | 0.82 | 25 | 0.99 | yes | past over future |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | 0.94 | 0.93 | 0.70 | 16 | 0.96 | 0.96 | 0.75 | 26 | 0.94 | 0.93 | 0.73 | 24 | 1.01 | yes | a window as the left operand of Since |
| nest-notso | base | `A(x,y) AND NOT ((B(x,y) SINCE[0,20] A(x,y)) AND ONCE[0,20] C(y))` | 0.48 | 0.48 | 0.24 | 14 | 0.45 | 0.45 | 0.24 | 24 | 0.46 | 0.45 | 0.25 | 23 | 0.94 | yes | negated Since |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 0.47 | 0.46 | 0.22 | 14 | 0.44 | 0.44 | 0.23 | 24 | 0.43 | 0.43 | 0.23 | 23 | 0.93 | yes | anti-join with a Since |
| nest-notuntil | base | `A(x,y) AND NOT (C(x) UNTIL[0,20] B(x,y))` | 0.47 | 0.47 | 0.24 | 16 | 0.46 | 0.45 | 0.24 | 25 | 0.43 | 0.43 | 0.23 | 24 | 0.98 | yes | anti-join with an Until |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | 1.09 | 1.08 | 0.86 | 19 | 1.19 | 1.19 | 1.00 | 29 | 1.12 | 1.12 | 0.92 | 28 | 1.09 | yes | last occurrence: past and future together |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 0.27 | 0.27 | 0.10 | 13 | 0.22 | 0.22 | 0.09 | 23 | 0.24 | 0.24 | 0.11 | 22 | 0.83 | yes | grouped count, about 200 groups |
| agg-sum | base | `r <- SUM y; x A(x,y)` | 0.28 | 0.28 | 0.12 | 13 | 0.22 | 0.22 | 0.09 | 22 | 0.24 | 0.24 | 0.11 | 22 | 0.78 | yes |  |
| agg-min | base | `r <- MIN y; x A(x,y)` | 0.29 | 0.29 | 0.13 | 13 | 0.23 | 0.23 | 0.10 | 22 | 0.22 | 0.22 | 0.09 | 21 | 0.81 | yes |  |
| agg-max | base | `r <- MAX y; x A(x,y)` | 0.26 | 0.26 | 0.10 | 13 | 0.21 | 0.21 | 0.09 | 22 | 0.23 | 0.23 | 0.10 | 22 | 0.83 | yes |  |
| agg-avg | base | `r <- AVG y; x A(x,y)` | 0.34 | 0.34 | 0.18 | 13 | 0.28 | 0.28 | 0.15 | 23 | 0.30 | 0.30 | 0.17 | 22 | 0.83 | yes |  |
| agg-med | base | `r <- MED y; x A(x,y)` | 0.37 | 0.37 | 0.21 | 13 | 0.31 | 0.31 | 0.18 | 23 | 0.31 | 0.31 | 0.18 | 22 | 0.84 | yes | the median needs the whole group |
| agg-nogroup | base | `r <- CNT y A(x,y)` | 0.17 | 0.17 | 0.01 | 13 | 0.14 | 0.14 | 0.01 | 22 | 0.14 | 0.14 | 0.01 | 21 | 0.82 | yes | one group |
| agg-join | base | `r <- CNT z; x (A(x,y) AND B(y,z))` | 0.31 | 0.31 | 0.09 | 13 | 0.28 | 0.28 | 0.09 | 23 | 0.27 | 0.27 | 0.08 | 22 | 0.90 | yes | aggregation of a join |
| aggonce-cnt5 | base | `r <- CNT y; x ONCE[0,5] A(x,y)` | 0.53 | 0.53 | 0.37 | 14 | 0.51 | 0.50 | 0.38 | 23 | 0.49 | 0.49 | 0.36 | 22 | 0.96 | yes | grouped count of the window |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | 0.91 | 0.91 | 0.75 | 16 | 0.75 | 0.75 | 0.62 | 25 | 0.77 | 0.76 | 0.63 | 24 | 0.82 | yes |  |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | 1.29 | 1.28 | 1.12 | 31 | 1.38 | 1.33 | 1.20 | 41 | 1.35 | 1.34 | 1.21 | 40 | 1.07 | yes |  |
| aggonce-sum5 | base | `r <- SUM y; x ONCE[0,5] A(x,y)` | 0.54 | 0.54 | 0.37 | 14 | 0.51 | 0.50 | 0.37 | 23 | 0.50 | 0.50 | 0.37 | 22 | 0.96 | yes |  |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | 0.81 | 0.80 | 0.64 | 16 | 0.74 | 0.74 | 0.61 | 25 | 0.76 | 0.76 | 0.63 | 24 | 0.91 | yes |  |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | 1.46 | 1.44 | 1.28 | 31 | 1.32 | 1.27 | 1.14 | 41 | 1.27 | 1.27 | 1.14 | 40 | 0.90 | yes |  |
| aggonce-min5 | base | `r <- MIN y; x ONCE[0,5] A(x,y)` | 0.66 | 0.65 | 0.48 | 14 | 0.60 | 0.60 | 0.47 | 24 | 0.63 | 0.62 | 0.49 | 23 | 0.90 | yes | the extremum leaves with its tuple: an order per group |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | 1.06 | 1.05 | 0.89 | 17 | 0.97 | 0.97 | 0.84 | 26 | 1.03 | 1.02 | 0.89 | 26 | 0.92 | yes |  |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | 0.97 | 0.96 | 0.80 | 17 | 0.99 | 0.98 | 0.85 | 27 | 1.02 | 1.00 | 0.87 | 26 | 1.02 | yes |  |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | 0.84 | 0.84 | 0.68 | 14 | 0.78 | 0.78 | 0.65 | 24 | 0.82 | 0.82 | 0.69 | 23 | 0.92 | yes |  |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | 1.37 | 1.36 | 1.20 | 16 | 1.25 | 1.24 | 1.11 | 26 | 1.31 | 1.31 | 1.18 | 25 | 0.91 | yes |  |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | 1.03 | 1.00 | 0.84 | 15 | 0.98 | 0.98 | 0.85 | 24 | 1.05 | 1.05 | 0.92 | 23 | 0.95 | yes |  |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | 1.62 | 1.62 | 1.46 | 16 | 1.52 | 1.52 | 1.39 | 25 | 1.65 | 1.62 | 1.49 | 24 | 0.94 | yes |  |
| aggonce-c5 | base | `r <- CNT x ONCE[0,5] C(x)` | 0.14 | 0.14 | 0.03 | 13 | 0.11 | 0.11 | 0.03 | 22 | 0.11 | 0.11 | 0.02 | 21 | 0.75 | yes | closed left operand, no group: the fused window |
| aggonce-c50 | base | `r <- CNT x ONCE[0,50] C(x)` | 0.16 | 0.16 | 0.04 | 14 | 0.12 | 0.12 | 0.04 | 23 | 0.13 | 0.12 | 0.04 | 22 | 0.77 | yes |  |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.16 | 0.16 | 0.04 | 16 | 0.12 | 0.12 | 0.04 | 25 | 0.12 | 0.12 | 0.04 | 24 | 0.76 | yes |  |
| aggonce-c2000 | base | `r <- CNT x ONCE[0,2000] C(x)` | 0.16 | 0.16 | 0.04 | 19 | 0.12 | 0.12 | 0.05 | 28 | 0.12 | 0.12 | 0.04 | 27 | 0.79 | yes |  |
| aggonce-wide | base | `r <- CNT z; x,y ONCE[0,5] D(x,y,z)` | 0.24 | 0.24 | 0.12 | 13 | 0.20 | 0.20 | 0.11 | 23 | 0.20 | 0.20 | 0.11 | 22 | 0.84 | yes | two group columns over a ternary window |
| aggonce-rate10 | rate10 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.28 | 0.27 | 0.22 | 14 | 0.28 | 0.28 | 0.24 | 23 | 0.26 | 0.26 | 0.22 | 22 | 1.02 | yes | the same sum as the rate and the domain grow |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.24 | 1.23 | 0.87 | 16 | 1.21 | 1.21 | 0.92 | 25 | 1.23 | 1.22 | 0.97 | 24 | 0.98 | yes |  |
| aggonce-dom50 | dom50 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.45 | 0.44 | 0.29 | 15 | 0.40 | 0.40 | 0.28 | 24 | 0.41 | 0.41 | 0.28 | 23 | 0.89 | yes | 50 groups, many tuples each |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.45 | 1.44 | 1.29 | 15 | 1.54 | 1.49 | 1.37 | 25 | 1.49 | 1.49 | 1.35 | 24 | 1.06 | yes | up to 840 groups of one or two tuples |
| aggev-cnt5 | base | `r <- CNT y; x EVENTUALLY[0,5] A(x,y)` | 0.65 | 0.64 | 0.48 | 14 | 0.62 | 0.61 | 0.48 | 24 | 0.64 | 0.64 | 0.51 | 23 | 0.95 | yes | the window completes late |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | 0.81 | 0.80 | 0.64 | 15 | 0.77 | 0.77 | 0.64 | 25 | 0.80 | 0.80 | 0.67 | 23 | 0.96 | yes |  |
| aggguard-cnt | base | `A(x,y) AND (r <- CNT z; y B(y,z)) AND r < 3` | 0.39 | 0.39 | 0.17 | 13 | 0.33 | 0.32 | 0.14 | 23 | 0.33 | 0.33 | 0.14 | 22 | 0.85 | yes | aggregate joined and filtered |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | 0.69 | 0.66 | 0.49 | 15 | 0.56 | 0.56 | 0.42 | 25 | 0.57 | 0.57 | 0.44 | 23 | 0.82 | yes | aggregate of a window, guarded |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | 0.90 | 0.89 | 0.71 | 15 | 0.81 | 0.79 | 0.65 | 25 | 0.81 | 0.80 | 0.66 | 24 | 0.91 | yes | aggregate of a window, anti-joined |
| let-once | base | `LET P(x) = ONCE[0,50] C(x) IN A(x,y) AND P(x)` | 0.29 | 0.29 | 0.11 | 14 | 0.25 | 0.24 | 0.10 | 23 | 0.25 | 0.25 | 0.11 | 22 | 0.85 | yes | a window bound once, used as a predicate |
| let-twice | base | `LET Q(x,y) = A(x,y) AND B(y,x) IN Q(x,y) AND ONCE[0,50] Q(y,x)` | 0.27 | 0.27 | 0.05 | 13 | 0.25 | 0.24 | 0.05 | 23 | 0.24 | 0.24 | 0.05 | 22 | 0.92 | yes | one definition used twice, permuted |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.32 | 0.32 | 0.09 | 13 | 0.29 | 0.28 | 0.08 | 23 | 0.27 | 0.27 | 0.07 | 22 | 0.88 | yes | a negated definition |
| let-nested | base | `LET P(x,y) = A(x,y) AND NOT B(x,y) IN LET Q(x) = EXISTS y. P(x,y) IN C(x) AND Q(x)` | 0.31 | 0.31 | 0.08 | 13 | 0.29 | 0.29 | 0.09 | 23 | 0.28 | 0.28 | 0.08 | 22 | 0.94 | yes | two levels |
| wide-once5 | base | `D(x,y,z) AND ONCE[0,5] D(x,y,z)` | 0.18 | 0.18 | 0.06 | 13 | 0.15 | 0.15 | 0.06 | 23 | 0.15 | 0.14 | 0.06 | 22 | 0.83 | yes | three-column tuples in the window |
| wide-once50 | base | `D(x,y,z) AND ONCE[0,50] D(x,y,z)` | 0.22 | 0.22 | 0.10 | 14 | 0.20 | 0.20 | 0.11 | 24 | 0.19 | 0.19 | 0.10 | 23 | 0.90 | yes |  |
| wide-once500 | base | `D(x,y,z) AND ONCE[0,500] D(x,y,z)` | 0.43 | 0.43 | 0.31 | 20 | 0.34 | 0.33 | 0.24 | 30 | 0.36 | 0.35 | 0.27 | 29 | 0.80 | yes |  |
| wide-first | base | `D(x,y,z) AND NOT ONCE[1,50] D(x,y,z)` | 0.23 | 0.23 | 0.11 | 14 | 0.19 | 0.19 | 0.10 | 24 | 0.20 | 0.19 | 0.10 | 22 | 0.83 | yes | first occurrence of a ternary tuple |
| wide-ev | base | `D(x,y,z) AND EVENTUALLY[0,20] D(x,y,z)` | 0.20 | 0.20 | 0.08 | 14 | 0.18 | 0.17 | 0.09 | 23 | 0.17 | 0.17 | 0.08 | 22 | 0.89 | yes |  |
| wide-since | base | `D(x,y,z) SINCE[0,20] D(z,y,x)` | 0.15 | 0.15 | 0.04 | 13 | 0.12 | 0.12 | 0.04 | 23 | 0.14 | 0.14 | 0.05 | 22 | 0.80 | yes | Since with permuted ternary operands |
| wide-until | base | `D(x,y,z) UNTIL[0,20] D(z,y,x)` | 0.19 | 0.19 | 0.07 | 13 | 0.13 | 0.13 | 0.05 | 23 | 0.13 | 0.13 | 0.04 | 22 | 0.71 | yes |  |
| wide-oncejoin | base | `D(x,y,z) AND ONCE[0,50] (A(x,y) AND B(y,z))` | 0.38 | 0.38 | 0.13 | 14 | 0.36 | 0.36 | 0.16 | 24 | 0.37 | 0.36 | 0.15 | 23 | 0.94 | yes | a join inside the window |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 0.51 | 0.50 | 0.21 | 13 | 0.43 | 0.42 | 0.19 | 23 | 0.42 | 0.42 | 0.20 | 22 | 0.84 | yes | 88 tuples in the window |
| long-g100 | long | `A(x,y) AND ONCE[0,100] B(x,y)` | 0.74 | 0.74 | 0.45 | 15 | 0.71 | 0.69 | 0.45 | 24 | 0.68 | 0.68 | 0.45 | 23 | 0.95 | yes | 808 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | 1.44 | 1.42 | 1.13 | 23 | 1.49 | 1.49 | 1.25 | 33 | 1.48 | 1.48 | 1.25 | 31 | 1.04 | yes | 8008 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.45 | 1.45 | 1.16 | 88 | 1.54 | 1.54 | 1.30 | 97 | 1.51 | 1.48 | 1.26 | 96 | 1.06 | yes | 80008: twice the 40000 possible tuples |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | 0.66 | 0.66 | 0.46 | 15 | 0.63 | 0.62 | 0.46 | 24 | 0.64 | 0.64 | 0.44 | 23 | 0.95 | yes |  |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | 1.30 | 1.28 | 1.09 | 86 | 1.30 | 1.29 | 1.14 | 95 | 1.22 | 1.22 | 1.02 | 94 | 1.00 | yes |  |
| long-ev100 | long | `A(x,y) AND NOT EVENTUALLY[0,100] B(x,y)` | 0.81 | 0.80 | 0.51 | 15 | 0.73 | 0.73 | 0.49 | 25 | 0.80 | 0.80 | 0.57 | 24 | 0.91 | yes | 100 time points buffered |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | 1.75 | 1.69 | 1.40 | 28 | 1.71 | 1.67 | 1.43 | 38 | 1.60 | 1.60 | 1.38 | 37 | 0.98 | yes | 1000 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 0.36 | 0.36 | 0.14 | 14 | 0.33 | 0.33 | 0.14 | 24 | 0.34 | 0.34 | 0.14 | 23 | 0.92 | yes |  |
| long-cnt100 | long | `r <- CNT x ONCE[0,100] C(x)` | 0.28 | 0.28 | 0.12 | 14 | 0.22 | 0.22 | 0.10 | 23 | 0.21 | 0.21 | 0.09 | 22 | 0.78 | yes | the fused count over 400 tuples |
| long-cnt10000 | long | `r <- CNT x ONCE[0,10000] C(x)` | 0.25 | 0.25 | 0.09 | 28 | 0.20 | 0.20 | 0.09 | 35 | 0.20 | 0.20 | 0.09 | 34 | 0.80 | yes | over 40000 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | 1.82 | 1.82 | 1.62 | 15 | 1.81 | 1.81 | 1.65 | 25 | 1.89 | 1.87 | 1.68 | 23 | 0.99 | yes | grouped sum over 800 tuples |
| pol-p2 | base | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,6] C(y)` | 0.24 | 0.24 | 0.06 | 14 | 0.21 | 0.21 | 0.07 | 23 | 0.21 | 0.21 | 0.07 | 22 | 0.88 | yes | P2: no report within six seconds |
| pol-p3 | base | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.37 | 0.37 | 0.15 | 14 | 0.35 | 0.34 | 0.15 | 24 | 0.34 | 0.34 | 0.14 | 23 | 0.93 | yes | P3: no earlier authorisation |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | 0.96 | 0.94 | 0.71 | 16 | 1.00 | 0.96 | 0.76 | 26 | 0.96 | 0.95 | 0.75 | 25 | 1.05 | yes | an A without a matching B in the window |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | 0.49 | 0.49 | 0.26 | 14 | 0.48 | 0.48 | 0.27 | 23 | 0.48 | 0.47 | 0.27 | 22 | 0.98 | yes | a nested chain of conditions |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | 0.50 | 0.49 | 0.33 | 16 | 0.46 | 0.45 | 0.33 | 26 | 0.45 | 0.45 | 0.32 | 25 | 0.92 | yes | a count over a window against a threshold |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.55 | 0.55 | 0.37 | 16 | 0.54 | 0.53 | 0.39 | 26 | 0.52 | 0.51 | 0.37 | 25 | 0.97 | yes | a sum over a window, anti-joined and thresholded |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | 0.44 | 0.44 | 0.22 | 15 | 0.42 | 0.41 | 0.22 | 24 | 0.40 | 0.40 | 0.20 | 23 | 0.95 | yes | first occurrence of a joined pair |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 0.96 | 0.95 | 0.72 | 19 | 1.02 | 1.02 | 0.81 | 29 | 0.96 | 0.95 | 0.75 | 28 | 1.06 | yes | past and future conditions together |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 1.30 | 1.30 | 1.06 | 34 | 1.09 | 1.09 | 0.88 | 46 | 1.13 | 1.13 | 0.90 | 46 | 0.84 | yes | the same on the bursty log |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 0.29 | 0.29 | 0.11 | 14 | 0.24 | 0.24 | 0.10 | 23 | 0.27 | 0.26 | 0.12 | 22 | 0.84 | yes | a Let-bound condition used positively and negatively |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.23 | 0.23 | 0.01 | 13 | 0.21 | 0.21 | 0.02 | 23 | 0.21 | 0.21 | 0.02 | 22 | 0.89 | yes | a one-test past regex, guarded |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.27 | 0.27 | 0.05 | 14 | 0.24 | 0.23 | 0.05 | 23 | 0.24 | 0.23 | 0.04 | 22 | 0.87 | yes | the same over a longer window |
| match-palt | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? + B(x,y)?)` | 0.32 | 0.30 | 0.08 | 14 | 0.30 | 0.30 | 0.11 | 23 | 0.29 | 0.28 | 0.09 | 22 | 0.94 | yes | a choice: two tables per step |
| match-pseq | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? . B(x,y)?)` | 0.31 | 0.29 | 0.07 | 13 | 0.25 | 0.24 | 0.05 | 23 | 0.26 | 0.26 | 0.06 | 22 | 0.80 | yes | a concatenation: the derivative walks two states |
| match-pstar | base | `A(x,y) AND MATCHP[0,10] (B(x,y)? . (A(x,y)? . B(x,y)?)*)` | 0.39 | 0.38 | 0.16 | 13 | 0.32 | 0.31 | 0.12 | 23 | 0.29 | 0.29 | 0.10 | 22 | 0.84 | yes | a star: the derivative set grows |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.27 | 0.26 | 0.04 | 14 | 0.24 | 0.23 | 0.05 | 24 | 0.24 | 0.24 | 0.05 | 22 | 0.88 | yes | the future twin, which buffers the window |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 0.43 | 0.39 | 0.17 | 15 | 0.37 | 0.36 | 0.18 | 24 | 0.35 | 0.34 | 0.15 | 23 | 0.87 | yes | a choice in the future |
| match-fseq | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? . B(x,y)?)` | 0.29 | 0.29 | 0.07 | 14 | 0.25 | 0.25 | 0.06 | 24 | 0.24 | 0.24 | 0.05 | 23 | 0.87 | yes | a concatenation in the future |
| match-fburst | burst | `A(x,y) AND MATCHF[0,3] B(x,y)?` | 0.50 | 0.49 | 0.27 | 20 | 0.43 | 0.42 | 0.23 | 29 | 0.44 | 0.44 | 0.25 | 28 | 0.86 | yes | the future regex on the bursty log |
| match-pnarrow | base | `C(x) AND MATCHP[0,20] (EXISTS y. A(x,y))?` | 0.25 | 0.25 | 0.07 | 13 | 0.22 | 0.21 | 0.07 | 23 | 0.21 | 0.21 | 0.07 | 22 | 0.85 | yes | the operand is narrower than the node's frame |
| match-pcnt | base | `r <- CNT x MATCHP[0,20] C(x)?` | 0.14 | 0.13 | 0.02 | 13 | 0.10 | 0.10 | 0.02 | 22 | 0.10 | 0.10 | 0.01 | 21 | 0.70 | yes | an aggregate over a past regex |
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | 0.31 | 0.31 | 0.09 | 14 | 0.30 | 0.28 | 0.09 | 23 | 0.29 | 0.29 | 0.10 | 22 | 0.96 | yes | a short window, the trigger at the conjunct's frame |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | 0.37 | 0.36 | 0.14 | 15 | 0.30 | 0.30 | 0.11 | 24 | 0.30 | 0.30 | 0.10 | 23 | 0.82 | yes | a longer window |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | 0.50 | 0.49 | 0.27 | 14 | 0.46 | 0.46 | 0.27 | 24 | 0.45 | 0.45 | 0.26 | 23 | 0.91 | yes | a positive lower bound: the window starts empty |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | 0.37 | 0.37 | 0.15 | 47 | 0.31 | 0.31 | 0.12 | 56 | 0.30 | 0.30 | 0.11 | 55 | 0.84 | yes | unbounded |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | 0.33 | 0.33 | 0.09 | 14 | 0.30 | 0.30 | 0.10 | 23 | 0.33 | 0.32 | 0.12 | 22 | 0.92 | yes | the trigger narrower than the conjunct |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.20 | 0.20 | 0.01 | 23 | 0.20 | 0.20 | 0.01 | 22 | - | yes | PAST_ALWAYS as a conjunct: the left operand B(x,y) AND FALSE |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 3.69 | 3.66 | 3.44 | 17 | 0.29 | 0.29 | 0.10 | 23 | 0.28 | 0.28 | 0.09 | 22 | 0.08 | NO | the release twin of atrig-5 |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | - | - | - | 0.35 | 0.34 | 0.15 | 24 | 0.34 | 0.34 | 0.15 | 23 | - | yes | a longer window |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | - | - | - | 0.48 | 0.47 | 0.28 | 24 | 0.48 | 0.47 | 0.28 | 23 | - | yes | a positive lower bound |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 1.77 | 1.76 | 1.53 | 17 | 0.34 | 0.33 | 0.13 | 24 | 0.33 | 0.33 | 0.12 | 23 | 0.19 | NO | the release narrower than the conjunct |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 3.69 | 3.67 | 3.45 | 17 | 0.27 | 0.27 | 0.08 | 23 | 0.27 | 0.27 | 0.07 | 22 | 0.07 | NO | releases that decide the verdict |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | - | - | - | 0.75 | 0.75 | 0.56 | 101 | 0.71 | 0.71 | 0.52 | 100 | - | yes | a negated left operand through the freeze rewrite |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.78 | 0.77 | 0.58 | 25 | 0.79 | 0.79 | 0.60 | 24 | - | yes | a temporal conjunct |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.22 | 0.21 | 0.02 | 23 | 0.24 | 0.22 | 0.03 | 22 | - | yes | ALWAYS as a conjunct: the left operand B(x,y) AND FALSE (Rewriting.thy) |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.02 | 0.02 | -0.00 | 13 | 0.02 | 0.02 | 0.00 | 21 | 0.02 | 0.02 | 0.00 | 20 | 1.25 | yes | no temporal operator under the freeze: the cost of FRZ itself |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.02 | 14 | 0.04 | 0.04 | 0.02 | 23 | 0.04 | 0.04 | 0.02 | 22 | 1.00 | yes | a past window over the frozen predicate |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.07 | 0.07 | 0.05 | 14 | 0.07 | 0.07 | 0.05 | 24 | 0.07 | 0.07 | 0.05 | 23 | 1.00 | yes | a wider one |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | 0.21 | 0.21 | 0.19 | 18 | 0.13 | 0.13 | 0.11 | 29 | 0.13 | 0.13 | 0.11 | 28 | 0.64 | yes | wider still |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 0.14 | 0.14 | 0.12 | 24 | 0.12 | 0.12 | 0.10 | 32 | 0.11 | 0.11 | 0.09 | 31 | 0.87 | yes | the unbounded past |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 23 | 0.05 | 0.05 | 0.03 | 22 | 1.05 | yes | a window that misses the current time point |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 0.02 | 0.02 | -0.00 | 13 | 0.02 | 0.02 | 0.00 | 22 | 0.02 | 0.02 | 0.00 | 20 | 1.04 | yes | the previous time point |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.01 | 14 | 0.04 | 0.04 | 0.01 | 23 | 0.04 | 0.04 | 0.01 | 22 | 1.00 | yes | a Since whose interval misses the current time point |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 23 | 0.04 | 0.04 | 0.02 | 22 | 0.93 | yes | the future dual of frz-oncelb |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 22 | 0.03 | 0.03 | 0.00 | 21 | 1.00 | yes | and of frz-sincelb |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.07 | 0.07 | 0.05 | 16 | 0.07 | 0.07 | 0.05 | 26 | 0.07 | 0.07 | 0.05 | 24 | 1.02 | yes | a frozen formula that lags: the window is replayed |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.16 | 0.16 | 0.14 | 19 | 0.18 | 0.17 | 0.15 | 29 | 0.18 | 0.18 | 0.16 | 28 | 1.11 | yes | it lags, and the frozen predicate is negated: nothing to hoist |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.12 | 0.12 | 0.10 | 18 | 0.12 | 0.12 | 0.10 | 27 | 0.13 | 0.12 | 0.10 | 26 | 1.04 | yes | it lags, and the frozen predicate is the left operand of a Since |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.07 | 0.07 | 0.05 | 17 | 0.07 | 0.07 | 0.05 | 26 | 0.07 | 0.07 | 0.05 | 25 | 0.94 | yes | frz-neglag with a lag of 30 time points: many pending verdicts |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.14 | 0.14 | 0.12 | 19 | 0.14 | 0.14 | 0.12 | 28 | 0.14 | 0.14 | 0.12 | 27 | 1.02 | yes | and frz-sincelag |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.02 | 0.02 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 21 | 0.02 | 0.02 | 0.00 | 20 | 1.01 | yes | the next time point |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.02 | 14 | 0.04 | 0.04 | 0.02 | 23 | 0.05 | 0.05 | 0.03 | 22 | 0.96 | yes | a future window |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.01 | 14 | 0.04 | 0.04 | 0.01 | 23 | 0.04 | 0.04 | 0.01 | 22 | 1.02 | yes | the frozen predicate in Since's right operand |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.02 | 0.02 | 0.01 | 13 | 0.02 | 0.02 | 0.01 | 22 | 0.02 | 0.02 | 0.01 | 21 | 1.03 | yes | and in Until's |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.02 | 14 | 0.04 | 0.04 | 0.03 | 23 | 0.04 | 0.04 | 0.03 | 22 | 1.13 | yes | a temporal formula frozen |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.03 | 0.03 | 0.01 | 13 | 0.03 | 0.03 | 0.02 | 22 | 0.03 | 0.03 | 0.02 | 21 | 1.11 | yes | two freezes, nested |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 0.05 | 0.05 | 0.02 | 14 | 0.05 | 0.05 | 0.02 | 23 | 0.05 | 0.05 | 0.02 | 22 | 1.01 | yes | a binary frozen predicate |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | 0.06 | 0.06 | 0.04 | 14 | 0.06 | 0.06 | 0.04 | 23 | 0.06 | 0.06 | 0.04 | 22 | 0.95 | yes | an aggregation over the frozen window |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.02 | 13 | 0.04 | 0.03 | 0.01 | 22 | 0.04 | 0.04 | 0.02 | 21 | 0.95 | yes | a projection over it |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 22 | 0.04 | 0.04 | 0.02 | 21 | 1.06 | yes | the freeze under a conjunction |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.02 | 14 | 0.04 | 0.04 | 0.02 | 23 | 0.04 | 0.04 | 0.02 | 22 | 0.98 | yes | frz-once20 on 250 time points |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.12 | 0.12 | 0.09 | 15 | 0.12 | 0.11 | 0.08 | 24 | 0.12 | 0.11 | 0.08 | 23 | 0.94 | yes | and on 1000 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.01 | 0.01 | -0.00 | 13 | 0.01 | 0.01 | 0.00 | 21 | 0.01 | 0.01 | 0.00 | 20 | 1.09 | yes | frz-now on 250 time points |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 22 | 0.03 | 0.03 | 0.00 | 20 | 0.90 | yes | and on 1000 |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | 1.13 | 1.11 | 0.99 | 38 | 0.49 | 0.49 | 0.41 | 34 | 0.47 | 0.46 | 0.38 | 33 | 0.43 | yes | nested releases with 0 in their intervals below a freeze: the right operands are shared |
| frzrw-once | base | `C(x) AND ONCE[0,5] NOT B(x,x)` | 0.19 | 0.19 | 0.01 | 13 | 0.17 | 0.16 | 0.02 | 22 | 0.16 | 0.16 | 0.02 | 21 | 0.86 | yes | the guard frozen into a past window |
| frzrw-once20 | base | `C(x) AND ONCE[0,20] NOT B(x,x)` | 0.18 | 0.18 | 0.01 | 13 | 0.15 | 0.15 | 0.01 | 23 | 0.15 | 0.15 | 0.01 | 21 | 0.85 | yes | a wider one |
| frzrw-oncelb | base | `C(x) AND ONCE[2,10] NOT B(x,x)` | 0.32 | 0.32 | 0.15 | 22 | 0.30 | 0.30 | 0.16 | 26 | 0.31 | 0.30 | 0.16 | 25 | 0.94 | yes | a window that misses the current time point |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | 0.26 | 0.25 | 0.03 | 14 | 0.22 | 0.22 | 0.04 | 23 | 0.25 | 0.24 | 0.04 | 22 | 0.87 | yes | a binary guard |
| frzrw-sincer | base | `C(x) AND (C(x) SINCE[0,5] NOT B(x,x))` | 0.19 | 0.19 | 0.02 | 13 | 0.15 | 0.15 | 0.01 | 23 | 0.16 | 0.15 | 0.01 | 21 | 0.81 | yes | into Since's right operand |
| frzrw-sincelb | base | `C(x) AND ((EXISTS y. A(x,y)) SINCE[1,5] NOT B(x,x))` | 0.67 | 0.67 | 0.44 | 52 | 0.59 | 0.58 | 0.38 | 23 | 0.57 | 0.57 | 0.37 | 22 | 0.87 | yes | and with an interval that misses the current time point |
| frzrw-ev | base | `C(x) AND EVENTUALLY[0,5] NOT B(x,x)` | 0.19 | 0.19 | 0.02 | 13 | 0.16 | 0.16 | 0.01 | 23 | 0.17 | 0.17 | 0.02 | 22 | 0.83 | yes | into a future window |
| frzrw-untilr | base | `C(x) AND (C(x) UNTIL[0,5] NOT B(x,x))` | 0.19 | 0.19 | 0.02 | 13 | 0.16 | 0.16 | 0.01 | 23 | 0.16 | 0.16 | 0.02 | 21 | 0.83 | yes | into Until's right operand |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | 0.59 | 0.59 | 0.34 | 62 | 0.35 | 0.35 | 0.14 | 23 | 0.36 | 0.35 | 0.14 | 22 | 0.59 | yes | a rare guard outside a negated Since, whose left operand restricts the right one by NEXT |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | 0.54 | 0.53 | 0.24 | 20 | 0.30 | 0.30 | 0.07 | 23 | 0.30 | 0.29 | 0.02 | 22 | 0.56 | yes | and outside a disjunction |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | - | - | - | 0.42 | 0.42 | 0.22 | 53 | 0.42 | 0.41 | 0.20 | 52 | - | yes | a rare guard outside a Since with a large left operand: frozen |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | 1.45 | 1.43 | 1.21 | 86 | 0.32 | 0.32 | 0.13 | 23 | 0.34 | 0.33 | 0.14 | 22 | 0.22 | yes | an interval without 0: the left operand restricts the right one, without a guard |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | 0.90 | 0.90 | 0.68 | 15 | 0.30 | 0.30 | 0.11 | 23 | 0.30 | 0.30 | 0.11 | 22 | 0.33 | yes | and its future dual |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 2.56 | 2.54 | 2.42 | 142 | 0.17 | 0.17 | 0.06 | 23 | 0.17 | 0.17 | 0.06 | 22 | 0.07 | yes | below a past window, a frequent guard outside |
| rst-since1-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y))` | 1.92 | 1.91 | 1.67 | 147 | 0.41 | 0.40 | 0.19 | 23 | 0.38 | 0.38 | 0.17 | 22 | 0.21 | yes | and a rare guard outside |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 1.86 | 1.78 | 1.67 | 126 | 0.18 | 0.17 | 0.06 | 23 | 0.17 | 0.17 | 0.06 | 22 | 0.10 | yes | an interval with 0: only distance 0 needs the frequent guard |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 1.46 | 1.46 | 1.21 | 155 | 0.32 | 0.32 | 0.11 | 23 | 0.32 | 0.32 | 0.11 | 22 | 0.22 | yes | and a rare guard outside |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 1.15 | 1.10 | 0.99 | 82 | 0.25 | 0.24 | 0.13 | 26 | 0.23 | 0.23 | 0.13 | 25 | 0.22 | yes | a comparison as the right operand |
| rst-since0-d | base | `D(x,x,y) AND ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] x > 100)` | 0.45 | 0.45 | 0.21 | 25 | 0.33 | 0.33 | 0.12 | 23 | 0.34 | 0.34 | 0.12 | 22 | 0.72 | yes | and directly under a rare guard, where the split gains nothing |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 1.96 | 1.88 | 1.76 | 138 | 0.19 | 0.19 | 0.07 | 23 | 0.18 | 0.18 | 0.08 | 22 | 0.10 | yes | rst-since0-o with Until |
| inf-since | base | `A(x,y) SINCE[0,*) B(x,y)` | 0.35 | 0.35 | 0.13 | 46 | 0.34 | 0.34 | 0.15 | 56 | 0.33 | 0.32 | 0.13 | 55 | 0.98 | yes | unbounded Since |
| inf-sincelb | base | `A(x,y) SINCE[5,*) B(x,y)` | 0.34 | 0.33 | 0.11 | 47 | 0.30 | 0.30 | 0.11 | 55 | 0.32 | 0.31 | 0.12 | 54 | 0.88 | yes | with a lower bound |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | 1.04 | 1.03 | 0.85 | 81 | 1.07 | 1.05 | 0.91 | 83 | 1.03 | 1.01 | 0.87 | 81 | 1.03 | yes | with a negated left operand |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.24 | 0.24 | 0.02 | 13 | 0.22 | 0.22 | 0.03 | 23 | 0.22 | 0.21 | 0.02 | 22 | 0.89 | yes | Prev with an unbounded interval |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | 0.99 | 0.98 | 0.82 | 86 | 1.01 | 1.01 | 0.88 | 98 | 0.96 | 0.95 | 0.83 | 97 | 1.03 | yes | an aggregation over the whole past |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 0.29 | 0.29 | 0.05 | 13 | 0.26 | 0.26 | 0.05 | 23 | 0.31 | 0.27 | 0.07 | 22 | 0.90 | yes | an implication under a guard |
| der-forall | base | `C(x) AND FORALL y. (A(x,y) IMPLIES y < 150)` | 0.22 | 0.22 | 0.04 | 13 | 0.18 | 0.18 | 0.04 | 22 | 0.18 | 0.18 | 0.05 | 21 | 0.84 | yes | a universal quantifier: an anti-join with a filter |
| der-true | base | `A(x,y) AND TRUE` | 0.18 | 0.18 | 0.02 | 13 | 0.16 | 0.15 | 0.02 | 22 | 0.15 | 0.15 | 0.02 | 21 | 0.86 | yes | a trivially true conjunct |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.25 | 0.25 | 0.03 | 13 | 0.21 | 0.21 | 0.02 | 23 | 0.21 | 0.21 | 0.01 | 22 | 0.83 | yes | a trivially false disjunct |
| der-guardhist | base | `C(x) AND HISTORICALLY[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.43 | 0.43 | 0.19 | 14 | 0.39 | 0.39 | 0.18 | 23 | 0.38 | 0.38 | 0.18 | 22 | 0.90 | yes | a guarded past Always |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.48 | 0.46 | 0.22 | 14 | 0.39 | 0.39 | 0.18 | 23 | 0.38 | 0.38 | 0.18 | 22 | 0.82 | yes | a guarded future Always |
| term-mul | base | `A(x,y) AND z = x * y` | 0.23 | 0.22 | 0.06 | 13 | 0.19 | 0.19 | 0.06 | 22 | 0.19 | 0.19 | 0.06 | 21 | 0.84 | yes | multiplication |
| term-mod | base | `A(x,y) AND z = x MOD 7` | 0.21 | 0.21 | 0.05 | 13 | 0.19 | 0.19 | 0.06 | 22 | 0.18 | 0.18 | 0.05 | 21 | 0.89 | yes | remainder |
| term-div | base | `A(x,y) AND z = x / 3` | 0.22 | 0.22 | 0.05 | 13 | 0.18 | 0.18 | 0.05 | 22 | 0.18 | 0.18 | 0.05 | 21 | 0.84 | yes | division |
| term-neg | base | `A(x,y) AND z = -x` | 0.25 | 0.23 | 0.07 | 13 | 0.21 | 0.19 | 0.06 | 22 | 0.18 | 0.18 | 0.06 | 21 | 0.83 | yes | negation |
| term-i2f | base | `A(x,y) AND z = i2f(x)` | 0.27 | 0.27 | 0.10 | 13 | 0.24 | 0.24 | 0.11 | 22 | 0.24 | 0.24 | 0.11 | 21 | 0.91 | yes | to a float |
| term-f2i | base | `A(x,y) AND z = f2i(i2f(x) + 0.5)` | 0.22 | 0.22 | 0.06 | 13 | 0.18 | 0.18 | 0.05 | 22 | 0.18 | 0.18 | 0.06 | 21 | 0.82 | yes | float arithmetic and back |
| term-modfilt | base | `A(x,y) AND x MOD 10 = 0` | 0.17 | 0.17 | 0.01 | 13 | 0.13 | 0.13 | 0.00 | 22 | 0.14 | 0.14 | 0.01 | 21 | 0.79 | yes | a constraint over a term |
| term-chain | base | `A(x,y) AND z = x + y AND w = z * 2 AND w < 300` | 0.31 | 0.26 | 0.10 | 13 | 0.21 | 0.21 | 0.08 | 22 | 0.21 | 0.21 | 0.08 | 21 | 0.67 | yes | assignments feeding assignments and a filter |
| term-tp | base | `A(x,y) AND tp(i)` | 0.21 | 0.21 | 0.05 | 13 | 0.18 | 0.18 | 0.05 | 22 | 0.18 | 0.18 | 0.05 | 21 | 0.87 | yes | the time point as a column |
| term-ts | base | `A(x,y) AND ts(t) AND t MOD 10 = 0` | 0.20 | 0.20 | 0.04 | 13 | 0.17 | 0.16 | 0.04 | 22 | 0.16 | 0.16 | 0.03 | 21 | 0.83 | yes | the timestamp as a column, filtered |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | 1.30 | 1.21 | 1.05 | 15 | 1.16 | 1.14 | 1.01 | 25 | 1.17 | 1.15 | 1.02 | 24 | 0.90 | yes | AVG over a past window |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | 1.83 | 1.82 | 1.66 | 17 | 1.85 | 1.83 | 1.70 | 27 | 2.04 | 1.99 | 1.86 | 26 | 1.01 | yes | MED over a wide one |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 0.50 | 0.50 | 0.28 | 14 | 0.46 | 0.45 | 0.27 | 23 | 0.50 | 0.50 | 0.30 | 22 | 0.91 | yes | over a Since |
| agg-until | base | `r <- SUM y; x (B(x,y) UNTIL[0,5] A(x,y))` | 0.47 | 0.47 | 0.25 | 14 | 0.43 | 0.43 | 0.24 | 23 | 0.43 | 0.43 | 0.24 | 22 | 0.92 | yes | over an Until |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | 1.30 | 1.29 | 1.13 | 15 | 1.25 | 1.25 | 1.12 | 25 | 1.22 | 1.22 | 1.09 | 24 | 0.97 | yes | AVG over a future window |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | 0.97 | 0.96 | 0.80 | 15 | 0.92 | 0.90 | 0.77 | 25 | 0.95 | 0.94 | 0.81 | 24 | 0.96 | yes | MIN over a future window |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | 0.61 | 0.61 | 0.45 | 14 | 0.57 | 0.56 | 0.43 | 24 | 0.60 | 0.60 | 0.47 | 23 | 0.92 | yes | an aggregation of an aggregation |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | 0.36 | 0.36 | 0.20 | 14 | 0.29 | 0.29 | 0.16 | 23 | 0.30 | 0.29 | 0.17 | 22 | 0.81 | yes | over a projected window |
| agg-empty | base | `r <- CNT y ONCE[0,5] (A(x,y) AND x < 0)` | 0.17 | 0.17 | 0.00 | 13 | 0.13 | 0.13 | 0.00 | 22 | 0.13 | 0.13 | 0.00 | 21 | 0.80 | yes | over an always empty table: the default value |
| agg-float | base | `r <- SUM z; x (A(x,y) AND z = i2f(y))` | 0.46 | 0.45 | 0.29 | 14 | 0.41 | 0.40 | 0.27 | 23 | 0.40 | 0.40 | 0.27 | 22 | 0.90 | yes | a sum of floats |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | 0.26 | 0.26 | 0.04 | 14 | 0.23 | 0.23 | 0.04 | 23 | 0.24 | 0.24 | 0.05 | 22 | 0.87 | yes | Trigger |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | 0.30 | 0.30 | 0.08 | 14 | 0.27 | 0.27 | 0.08 | 23 | 0.25 | 0.25 | 0.05 | 22 | 0.89 | yes | with a negated left operand |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | 0.29 | 0.28 | 0.11 | 34 | 0.25 | 0.25 | 0.10 | 42 | 0.25 | 0.25 | 0.11 | 41 | 0.87 | yes | over the unbounded past |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | 0.24 | 0.24 | 0.02 | 14 | 0.22 | 0.21 | 0.03 | 23 | 0.22 | 0.22 | 0.03 | 22 | 0.89 | yes | Release |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | 0.33 | 0.32 | 0.10 | 14 | 0.29 | 0.29 | 0.10 | 23 | 0.29 | 0.28 | 0.09 | 22 | 0.87 | yes | with a negated left operand |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | 0.22 | 0.21 | 0.03 | 13 | 0.18 | 0.18 | 0.04 | 23 | 0.18 | 0.18 | 0.04 | 22 | 0.82 | yes | recursion through the past: reachability along A |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | 0.25 | 0.20 | 0.03 | 13 | 0.21 | 0.18 | 0.04 | 23 | 0.20 | 0.20 | 0.06 | 22 | 0.82 | yes | with a bounded step |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | 0.33 | 0.31 | 0.14 | 14 | 0.28 | 0.28 | 0.14 | 23 | 0.28 | 0.28 | 0.14 | 22 | 0.85 | yes | through a window |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.27 | 0.27 | 0.10 | 13 | 0.24 | 0.24 | 0.10 | 23 | 0.24 | 0.24 | 0.10 | 22 | 0.90 | yes | a state kept until B resets it |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | 2.30 | 2.28 | 2.23 | 26 | 2.11 | 2.10 | 2.05 | 36 | 2.08 | 2.03 | 1.99 | 34 | 0.92 | yes | a binary state; on a short log, its cost grows faster than the log |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | 0.25 | 0.24 | 0.08 | 13 | 0.21 | 0.20 | 0.08 | 23 | 0.20 | 0.19 | 0.07 | 21 | 0.86 | yes | unguarded past Always |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | 0.12 | 0.12 | 0.00 | 13 | 0.08 | 0.08 | 0.01 | 22 | 0.08 | 0.08 | 0.00 | 21 | 0.67 | yes | over a wider window |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | 0.24 | 0.24 | 0.09 | 13 | 0.19 | 0.19 | 0.07 | 23 | 0.20 | 0.20 | 0.07 | 22 | 0.80 | yes | unguarded future Always |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | 0.29 | 0.29 | 0.11 | 13 | 0.24 | 0.24 | 0.10 | 23 | 0.25 | 0.25 | 0.11 | 22 | 0.82 | yes | an equivalence |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | 0.20 | 0.19 | 0.02 | 13 | 0.16 | 0.15 | 0.01 | 23 | 0.17 | 0.17 | 0.03 | 21 | 0.79 | yes | the rewriter's freeze into a trigger |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | 0.20 | 0.20 | 0.02 | 13 | 0.17 | 0.17 | 0.02 | 23 | 0.18 | 0.17 | 0.03 | 22 | 0.84 | yes | and into a release |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 0.19 | 0.19 | 0.16 | 17 | 0.18 | 0.18 | 0.15 | 26 | 0.18 | 0.18 | 0.15 | 24 | 0.92 | yes | unary guard, bounded window of about 2000 A tuples |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | 0.15 | 0.15 | 0.12 | 31 | 0.16 | 0.15 | 0.12 | 40 | 0.15 | 0.15 | 0.12 | 40 | 1.02 | yes | unary guard, unbounded window |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 0.19 | 0.19 | 0.15 | 34 | 0.18 | 0.18 | 0.14 | 41 | 0.17 | 0.17 | 0.13 | 39 | 0.94 | yes | the guard shares the window's second column |
| probe-once-eq | miss | `A(x,y) AND ONCE A(x,y)` | 0.14 | 0.13 | 0.10 | 27 | 0.14 | 0.14 | 0.11 | 36 | 0.14 | 0.14 | 0.10 | 34 | 1.01 | yes | control: the guard binds all of the window's columns |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.18 | 0.18 | 0.14 | 37 | 0.19 | 0.19 | 0.14 | 45 | 0.19 | 0.18 | 0.14 | 44 | 1.03 | yes | unary guard, unbounded SINCE |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.21 | 0.21 | 0.17 | 17 | 0.19 | 0.19 | 0.16 | 26 | 0.19 | 0.19 | 0.16 | 25 | 0.90 | yes | unary guard, bounded future window |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | 0.15 | 0.15 | 0.12 | 31 | 0.15 | 0.15 | 0.12 | 40 | 0.14 | 0.14 | 0.11 | 39 | 0.98 | yes | the window bound by LET |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.01 | 23 | 0.02 | 0.02 | 0.01 | 22 | - | yes | linear transitive closure, a chain of 100 edges: 100 rounds, 5050 pairs |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.06 | 0.06 | 0.05 | 30 | 0.06 | 0.06 | 0.05 | 29 | - | yes | 200 edges |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.28 | 0.28 | 0.27 | 60 | 0.27 | 0.27 | 0.26 | 59 | - | yes | 400 edges, 80200 pairs |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.03 | 0.03 | 0.03 | 25 | 0.04 | 0.04 | 0.03 | 24 | - | yes | a random graph, 300 edges over 200 nodes |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.21 | 0.21 | 0.20 | 48 | 0.21 | 0.21 | 0.20 | 46 | - | yes | the left-recursive mirror, also linear |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 25 | 0.03 | 0.03 | 0.02 | 23 | - | yes | on the random graph |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.01 | 23 | 0.02 | 0.02 | 0.01 | 22 | - | yes | the closure by squaring, which the preparation evaluates as the linear closure |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.03 | 0.03 | 0.03 | 25 | 0.04 | 0.04 | 0.03 | 24 | - | yes | on the random graph |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.28 | 0.28 | 0.27 | 60 | 0.27 | 0.27 | 0.27 | 59 | - | yes | 400 edges |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.01 | 23 | 0.02 | 0.02 | 0.01 | 22 | - | yes | both orders swapped |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.81 | 0.81 | 0.71 | 115 | 0.83 | 0.83 | 0.73 | 113 | - | yes | a chain of 100 edges beside 100 000 disjoint ones: the linear closure's 100 rounds each scan the large base relation |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error | - | - | - | 1.96 | 1.95 | 1.94 | 301 | 1.96 | 1.95 | 1.95 | 300 | - | yes | control: not a composition, stays naive |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error | - | - | - | 1.27 | 1.26 | 1.25 | 232 | 1.23 | 1.23 | 1.22 | 231 | - | yes | control: three factors, stays naive |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.30 | 0.30 | 0.29 | 57 | 0.29 | 0.29 | 0.29 | 56 | - | yes | a constant query: the whole closure is computed, then filtered |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 25 | 0.04 | 0.03 | 0.03 | 24 | - | yes | on the random graph |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.01 | 0.01 | 0.00 | 21 | 0.01 | 0.01 | 0.00 | 20 | - | yes | control: 3 edges per time point, the closure of each time point's own edges |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error | - | - | - | 0.55 | 0.54 | 0.53 | 38 | 0.56 | 0.56 | 0.55 | 40 | - | yes | reachability over all edges so far (600 by the end, over 600 nodes), recomputed at every time point |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error | - | - | - | 0.50 | 0.50 | 0.49 | 39 | 0.52 | 0.51 | 0.51 | 37 | - | yes | the same by squaring |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error | - | - | - | 0.02 | 0.02 | 0.01 | 24 | 0.02 | 0.02 | 0.01 | 22 | - | yes | single-source reachability on a chain of 4000 edges: 4000 rounds, each a one-tuple delta against the edge relation |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error | - | - | - | 0.02 | 0.02 | 0.01 | 24 | 0.02 | 0.02 | 0.01 | 23 | - | yes | the mirror: the edge relation is the first operand of the join |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error | - | - | - | 0.17 | 0.16 | 0.16 | 25 | 0.17 | 0.17 | 0.17 | 23 | - | yes | single-source reachability over a chain that grows by one edge per time point: the window is joined in every round |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error | - | - | - | 0.19 | 0.19 | 0.18 | 25 | 0.18 | 0.18 | 0.18 | 24 | - | yes | the same with the window bound by an outer LET |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | 2.40 | 2.39 | 2.23 | 17 | 0.90 | 0.90 | 0.77 | 23 | 0.98 | 0.98 | 0.85 | 23 | 0.38 | yes | the filter runs on each new A table, not on the window at every time point |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | 0.97 | 0.96 | 0.80 | 15 | 0.99 | 0.99 | 0.86 | 24 | 0.93 | 0.92 | 0.79 | 23 | 1.02 | yes | control: the comparison written inside by hand |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | 0.76 | 0.75 | 0.53 | 17 | 0.45 | 0.45 | 0.26 | 25 | 0.49 | 0.49 | 0.30 | 23 | 0.60 | yes | in a multiway conjunction |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 0.41 | 0.41 | 0.23 | 14 | 0.27 | 0.26 | 0.12 | 23 | 0.29 | 0.28 | 0.14 | 22 | 0.65 | yes | a unary left operand, a constant bound |
| cstr-until20 | base | `(C(x) UNTIL[0,20] A(x,y)) AND y < x` | 0.34 | 0.33 | 0.16 | 14 | 0.23 | 0.23 | 0.09 | 23 | 0.24 | 0.24 | 0.10 | 22 | 0.68 | yes | the future: filtered before it enters the Until's tables |
| cstr-burst-u5 | burst | `(A(x,y) UNTIL[0,5] B(x,y)) AND x < y` | 0.43 | 0.43 | 0.20 | 20 | 0.30 | 0.30 | 0.11 | 26 | 0.31 | 0.31 | 0.12 | 25 | 0.71 | yes | Until over many time points per timestamp |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.06 | 1.05 | 0.89 | 17 | 0.15 | 0.15 | 0.02 | 23 | 0.15 | 0.15 | 0.02 | 22 | 0.14 | yes | the constant instantiates A: the window holds only A(5,y) |
| ceq-once50-in | base | `ONCE[0,50] (A(x,y) AND x = 5)` | 0.18 | 0.18 | 0.01 | 13 | 0.14 | 0.14 | 0.01 | 23 | 0.14 | 0.14 | 0.01 | 21 | 0.80 | yes | control: the equality written inside by hand |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 0.35 | 0.35 | 0.23 | 14 | 0.10 | 0.09 | 0.01 | 22 | 0.10 | 0.10 | 0.01 | 21 | 0.27 | yes | two equalities instantiate one predicate |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 0.34 | 0.34 | 0.16 | 14 | 0.15 | 0.15 | 0.01 | 23 | 0.15 | 0.15 | 0.01 | 22 | 0.44 | yes | into the right operand of a Since |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 0.40 | 0.40 | 0.24 | 14 | 0.14 | 0.14 | 0.01 | 22 | 0.14 | 0.14 | 0.01 | 21 | 0.36 | yes | the future: instantiated before it enters the window |
| ceq-join | base | `A(x,y) AND B(y,z) AND x = 5` | 0.27 | 0.27 | 0.05 | 13 | 0.19 | 0.19 | -0.00 | 23 | 0.19 | 0.19 | -0.00 | 22 | 0.69 | yes | in a multiway conjunction, into the predicate binding x |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.34 | 1.30 | 1.14 | 17 | 0.15 | 0.15 | 0.02 | 22 | 0.15 | 0.15 | 0.02 | 21 | 0.11 | yes | an equality of two variables filters like x < y |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | 1.11 | 1.09 | 1.08 | 25 | 0.09 | 0.09 | 0.07 | 32 | 0.09 | 0.09 | 0.07 | 30 | 0.08 | yes | the window itself: 10 of its 10000 tuples change per time point, 2 events probe it |
| state-flat-f | fast | `(ONCE[0,4] A(x,y)) AND B(y,z)` | 0.44 | 0.44 | 0.32 | 17 | 0.44 | 0.43 | 0.33 | 27 | 0.42 | 0.42 | 0.31 | 25 | 0.99 | yes | a fifth of 1500 tuples changes, 300 events probe |
| state-flat-m | mid | `(ONCE[0,39] A(x,y)) AND B(y,z)` | 0.39 | 0.38 | 0.35 | 20 | 0.36 | 0.36 | 0.33 | 30 | 0.37 | 0.37 | 0.33 | 29 | 0.93 | yes | in between: 100 of 4000 tuples change, 5 events probe |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 1.67 | 1.67 | 1.66 | 25 | 0.11 | 0.11 | 0.10 | 35 | 0.11 | 0.11 | 0.09 | 33 | 0.07 | yes | a LET whose two uses probe different columns |
| state-fraud-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.51 | 0.51 | 0.39 | 18 | 0.53 | 0.53 | 0.42 | 27 | 0.49 | 0.49 | 0.38 | 26 | 1.04 | yes | the same, changing fast |
| state-fraud-m | mid | `LET r(x,y) = ONCE[0,39] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.52 | 0.52 | 0.49 | 20 | 0.48 | 0.47 | 0.44 | 29 | 0.45 | 0.45 | 0.41 | 28 | 0.91 | yes | the same, in between |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | 0.95 | 0.95 | 0.94 | 37 | 0.12 | 0.12 | 0.11 | 37 | 0.12 | 0.12 | 0.11 | 36 | 0.13 | yes | a future window |
| state-since | slow | `((NOT C(x)) SINCE[0,1000] A(x,y)) AND B(y,z)` | 1.06 | 1.05 | 1.04 | 30 | 0.11 | 0.11 | 0.09 | 34 | 0.12 | 0.11 | 0.10 | 33 | 0.10 | yes | a window with removals by the left operand |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | 1.00 | 1.00 | 0.98 | 25 | 0.10 | 0.10 | 0.08 | 32 | 0.09 | 0.09 | 0.08 | 30 | 0.10 | yes | a union of the window with a few events |
| state-or-f | fast | `((ONCE[0,4] A(x,y)) OR A(y,x)) AND B(y,z)` | 0.50 | 0.50 | 0.38 | 18 | 0.46 | 0.46 | 0.35 | 27 | 0.48 | 0.48 | 0.37 | 26 | 0.91 | yes | the same, changing fast |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | 0.97 | 0.97 | 0.95 | 25 | 0.08 | 0.08 | 0.07 | 32 | 0.09 | 0.09 | 0.07 | 31 | 0.09 | yes | the window of the previous time point |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | 1.84 | 1.76 | 1.75 | 26 | 0.10 | 0.10 | 0.08 | 32 | 0.10 | 0.09 | 0.08 | 32 | 0.06 | yes | a comparison between the LET and the join |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | 0.84 | 0.84 | 0.82 | 25 | 0.09 | 0.09 | 0.07 | 32 | 0.09 | 0.09 | 0.07 | 31 | 0.10 | yes | a LET that permutes the window's columns |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 1.76 | 1.73 | 1.71 | 19 | 0.15 | 0.15 | 0.14 | 31 | 0.15 | 0.15 | 0.13 | 30 | 0.09 | yes | a use that permutes the LET's parameters: the bound variable is the first column |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 0.60 | 0.60 | 0.48 | 18 | 0.60 | 0.58 | 0.48 | 28 | 0.56 | 0.56 | 0.45 | 27 | 0.99 | yes | the same, changing fast |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | 1.15 | 1.13 | 1.12 | 17 | 0.18 | 0.17 | 0.16 | 31 | 0.16 | 0.16 | 0.14 | 30 | 0.15 | yes | uses in both orders |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 2.31 | 2.22 | 2.20 | 31 | 0.10 | 0.10 | 0.08 | 32 | 0.10 | 0.10 | 0.08 | 31 | 0.04 | yes | an anti-join that removes few tuples, in the LET's body |
| state-neg-f | fast | `LET r(x,y) = (ONCE[0,4] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | 0.52 | 0.51 | 0.38 | 19 | 0.48 | 0.48 | 0.37 | 28 | 0.52 | 0.52 | 0.41 | 27 | 0.93 | yes | the same, changing fast |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | 2.39 | 2.37 | 2.35 | 31 | 0.11 | 0.11 | 0.09 | 32 | 0.11 | 0.11 | 0.09 | 31 | 0.05 | yes | an anti-join with a small window |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | 0.92 | 0.92 | 0.91 | 25 | 0.08 | 0.08 | 0.07 | 32 | 0.08 | 0.08 | 0.06 | 31 | 0.09 | yes | the anti-join in the same conjunction as the join |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | 1.42 | 1.40 | 1.39 | 28 | 0.70 | 0.69 | 0.68 | 41 | 0.74 | 0.72 | 0.70 | 39 | 0.49 | yes | nested joins: two large windows in the LET's body |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | 1.34 | 1.32 | 1.31 | 18 | 0.88 | 0.88 | 0.86 | 29 | 0.93 | 0.93 | 0.91 | 28 | 0.65 | yes | two large windows joined: both sides are the result's size |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | 0.77 | 0.77 | 0.69 | 19 | 0.77 | 0.76 | 0.70 | 29 | 0.72 | 0.72 | 0.66 | 27 | 0.99 | yes | the same, changing fast |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | 3.27 | 3.21 | 3.20 | 21 | 0.20 | 0.20 | 0.19 | 35 | 0.20 | 0.20 | 0.19 | 34 | 0.06 | yes | two large windows and a few events |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | 0.57 | 0.57 | 0.55 | 18 | 0.59 | 0.59 | 0.57 | 33 | 0.59 | 0.59 | 0.57 | 32 | 1.04 | yes | a triangle over windows: the closing step probes two of them |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | 2.06 | 2.06 | 2.04 | 32 | 0.09 | 0.09 | 0.07 | 31 | 0.08 | 0.08 | 0.06 | 30 | 0.04 | yes | a state kept by a recursive definition |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | 2.56 | 2.56 | 2.52 | 63 | 0.25 | 0.24 | 0.21 | 52 | 0.25 | 0.25 | 0.22 | 51 | 0.10 | yes | the same with 100 insertions per time point |
| state-alt | alt | `(ONCE[0,49] A(x,y)) AND B(y,z)` | 1.02 | 1.02 | 0.95 | 30 | 0.93 | 0.93 | 0.87 | 39 | 1.01 | 1.01 | 0.94 | 38 | 0.92 | yes | 400 tuples enter at every second time point, none at the others |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.49 | 0.48 | 0.42 | 29 | 0.56 | 0.55 | 0.49 | 39 | 0.51 | 0.51 | 0.45 | 37 | 1.15 | yes | the same with two uses and no event that probes them: an index is a pure loss |
| state-jitter | jitter | `LET r(x,y) = ONCE[0,33] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 0.51 | 0.50 | 0.45 | 15 | 0.38 | 0.37 | 0.33 | 25 | 0.37 | 0.37 | 0.33 | 24 | 0.74 | yes | the change varies around the rate at which an index pays |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | 0.91 | 0.90 | 0.69 | 116 | 0.84 | 0.84 | 0.62 | 118 | 0.91 | 0.91 | 0.71 | 116 | 0.93 | yes | 300 tuples per time point that are nearly all in the window already |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | 0.76 | 0.76 | 0.55 | 103 | 0.73 | 0.73 | 0.54 | 122 | 0.76 | 0.76 | 0.57 | 121 | 0.96 | yes | the same, selected by an event |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | 2.62 | 2.61 | 2.60 | 19 | 0.15 | 0.15 | 0.14 | 33 | 0.15 | 0.15 | 0.13 | 32 | 0.06 | yes | the first column of a window: 10 of 3000 tuples change |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 2.93 | 2.92 | 2.91 | 19 | 0.15 | 0.15 | 0.14 | 32 | 0.16 | 0.15 | 0.14 | 32 | 0.05 | yes | the same, negated |
| state-notex-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 0.69 | 0.68 | 0.56 | 18 | 0.67 | 0.66 | 0.55 | 29 | 0.63 | 0.63 | 0.52 | 27 | 0.96 | yes | the same, changing fast |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | 2.24 | 2.23 | 2.22 | 18 | 0.16 | 0.16 | 0.14 | 33 | 0.15 | 0.15 | 0.13 | 33 | 0.07 | yes | the first column of the tuples that satisfy a comparison: a derived table of a derived table |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | 1.53 | 1.52 | 1.51 | 20 | 0.13 | 0.13 | 0.12 | 32 | 0.13 | 0.13 | 0.11 | 31 | 0.09 | yes | an assignment between the LET and the join |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 2.85 | 2.75 | 2.74 | 28 | 0.16 | 0.16 | 0.14 | 38 | 0.15 | 0.15 | 0.13 | 39 | 0.06 | yes | the union of two large windows, which the joins only look into |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | 3.47 | 3.45 | 3.43 | 33 | 0.17 | 0.17 | 0.15 | 37 | 0.16 | 0.15 | 0.14 | 37 | 0.05 | yes | the same for the anti-join of two large windows |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | 2.08 | 2.07 | 2.06 | 20 | 0.15 | 0.15 | 0.13 | 33 | 0.14 | 0.14 | 0.13 | 31 | 0.07 | yes | nested LETs with unions of large selections |
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | 2.97 | 2.95 | 2.93 | 18 | 0.23 | 0.23 | 0.22 | 30 | 3.62 | 3.49 | 3.47 | 33 | 0.08 | yes | the union of two windows that an aggregation reads as a whole and a join looks into |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | - | - | - | 0.13 | 0.13 | 0.12 | 39 | 0.13 | 0.13 | 0.11 | 38 | - | yes | derived tables and no event that probes them |
| agg-cntlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- CNT y; x q(x,y)) AND B(x,z)` | timeout | - | - | - | 0.26 | 0.26 | 0.24 | 50 | timeout | - | - | - | - | yes | a window with a name, so that the aggregation is not part of it: 10 of its 10000 tuples change per time point, 2 events look the groups up |
| agg-cntonce | slow | `(r <- CNT y; x ONCE[0,1000] A(x,y)) AND B(x,z)` | 3.65 | 3.63 | 3.62 | 30 | 3.65 | 3.63 | 3.61 | 47 | 3.68 | 3.67 | 3.66 | 47 | 1.00 | yes | the same window without a name: the aggregation is computed with the window |
| agg-cntand | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | timeout | - | - | - | 0.39 | 0.38 | 0.37 | 48 | timeout | - | - | - | - | yes | an anti-join that removes few tuples |
| agg-antimany | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT (EXISTS x. ONCE[0,300] A(x,y)))) AND B(x,z)` | timeout | - | - | - | 0.69 | 0.67 | 0.65 | 55 | timeout | - | - | - | - | yes | an anti-join that removes many tuples |
| agg-cntor | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND B(x,z)` | 2.00 | 1.99 | 1.98 | 18 | 0.10 | 0.10 | 0.09 | 26 | 2.16 | 2.15 | 2.14 | 30 | 0.05 | yes | a union of two windows |
| agg-medlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- MED y; x q(x,y)) AND B(x,z)` | timeout | - | - | - | 0.24 | 0.24 | 0.23 | 54 | timeout | - | - | - | - | yes | an aggregation that needs the sorted values |
| agg-three | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN ((r <- SUM y; x q(x,y)) AND B(x,z)) OR ((r <- CNT y; x q(x,y)) AND B(x,z)) OR ((r <- MAX y; x q(x,y)) AND B(x,z))` | timeout | - | - | - | 0.53 | 0.52 | 0.51 | 75 | timeout | - | - | - | - | yes | three aggregations of one window |
| agg-few | fewb | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | 1.77 | 1.77 | 1.75 | 25 | 0.29 | 0.29 | 0.27 | 36 | 1.78 | 1.73 | 1.71 | 35 | 0.16 | yes | few big groups: a look-up in the anti-join would read a quarter of the window |
| agg-few-many | fewb | `(r <- CNT y; x ((ONCE[0,500] A(x,y)) AND NOT ONCE[0,500] C(y))) AND ONCE[0,50] B(x,z)` | 1.97 | 1.97 | 1.95 | 22 | 0.23 | 0.23 | 0.21 | 35 | 1.02 | 1.02 | 1.00 | 32 | 0.12 | yes | the same with 100 tuples that look the groups up |
| agg-few-big | fewb | `(r <- CNT y; x ((ONCE[0,500] A(x,y)) AND NOT ONCE[0,500] A(y,x))) AND ONCE[0,50] B(x,z)` | 1.19 | 1.19 | 1.18 | 24 | 1.18 | 1.18 | 1.16 | 34 | 0.96 | 0.96 | 0.95 | 33 | 0.99 | yes | the same where the anti-join has a large right operand |
| agg-big | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND ONCE[0,300] A(x,z)` | timeout | - | - | - | 4.23 | 4.16 | 4.14 | 38 | 4.69 | 4.60 | 4.58 | 38 | - | yes | a large table that looks up nearly every group: the aggregation is computed as a whole |
| agg-uses | fewb | `LET q(x,r) = (r <- MAX y; x ((ONCE[0,300] A(x,y)) OR (ONCE[0,300] B(x,y)))) IN (EXISTS z. q(x,r) AND A(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,5] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,6] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,7] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,8] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,9] B(x,z))` | 1.20 | 1.17 | 1.16 | 18 | 1.08 | 1.04 | 1.02 | 31 | 0.98 | 0.96 | 0.95 | 30 | 0.90 | yes | six uses that look up all of the few groups: computed once |
| agg-tests | slow | `LET q(x,r) = (r <- MAX y; x ((ONCE[0,100] A(x,y)) OR (ONCE[0,100] B(x,y)))) IN (A(x,r) AND NOT q(x,r)) OR (B(x,r) AND NOT q(x,r)) OR (A(r,x) AND NOT q(x,r)) OR (B(r,x) AND NOT q(x,r)) OR ((ONCE[0,3] A(r,x)) AND NOT q(x,r)) OR ((ONCE[0,4] A(r,x)) AND NOT q(x,r))` | 0.96 | 0.96 | 0.94 | 16 | 1.06 | 1.03 | 1.01 | 27 | 1.10 | 1.09 | 1.08 | 27 | 1.10 | yes | six uses that test for tuples with all columns: computed once |
| agg-avguses | slow | `LET q(x,y) = ONCE[0,100] (EXISTS u. A(x,u) AND y = i2f(u)) IN LET s(r,x) = (r <- AVG y; x q(x,y)) IN ((s(r,x) AND B(x,z)) OR (s(r,z) AND B(x,z))) OR (s(r,x) AND C(x) AND z = x)` | 2.62 | 2.62 | 2.61 | 17 | 2.23 | 2.22 | 2.20 | 29 | 2.86 | 2.85 | 2.84 | 29 | 0.85 | yes | floats, whose average is not kept: computed once for all uses |
| agg-fastlet | fast | `LET r(x,y) = ONCE[0,2] A(x,y) IN c <- MAX y; x r(x,y)` | 0.47 | 0.47 | 0.39 | 16 | 0.46 | 0.46 | 0.40 | 26 | 0.49 | 0.49 | 0.43 | 25 | 0.98 | yes | a named window that exchanges its tuples in three time points: the aggregation is not kept |
| agg-fastor | fast | `c <- MAX y; x ((ONCE[0,10] A(x,y)) OR (ONCE[0,10] B(x,y)))` | 3.54 | 3.54 | 3.42 | 28 | 3.70 | 3.69 | 3.58 | 48 | 3.40 | 3.38 | 3.27 | 40 | 1.04 | yes | a union of two such windows of eleven time points, read as a whole |
