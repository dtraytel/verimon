# Performance suite: monpoly-verified vs verimon

415 formulas, 39 families; 3 repetitions (best of), timeout 5 s per run, one worker.

## Floors and net times

A formula's floor is the CPU time of a formula that reads the same log and the events of the same predicates and outputs nothing; net = CPU time - floor is what its operators cost (net times below 0.05 s are mostly noise).

| floor | formula | monpoly-verified CPU s | verimon CPU s | formulas |
|---|---|---|---|---|
| floor~altidle~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.097 | 0.064 | 1 |
| floor~altidle~none | `FALSE` | 0.100 | 0.021 | 0 |
| floor~alt~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.115 | 0.064 | 1 |
| floor~alt~none | `FALSE` | 0.107 | 0.022 | 0 |
| floor~base~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.380 | 0.126 | 60 |
| floor~base~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.347 | 0.198 | 79 |
| floor~base~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.402 | 0.213 | 35 |
| floor~base~A+B+C+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.365 | 0.200 | 1 |
| floor~base~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.406 | 0.199 | 6 |
| floor~base~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.424 | 0.138 | 26 |
| floor~base~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.428 | 0.140 | 3 |
| floor~base~B | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.389 | 0.128 | 1 |
| floor~base~B+C | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.408 | 0.123 | 10 |
| floor~base~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.378 | 0.078 | 12 |
| floor~base~D | `(EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.387 | 0.081 | 10 |
| floor~base~none | `FALSE` | 0.406 | 0.058 | 0 |
| floor~burst~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.396 | 0.195 | 11 |
| floor~burst~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.420 | 0.194 | 2 |
| floor~burst~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.405 | 0.154 | 1 |
| floor~burst~none | `FALSE` | 0.311 | 0.069 | 0 |
| floor~chain100~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 5 |
| floor~chain100~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~chain200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 1 |
| floor~chain200~none | `FALSE` | 0.002 | 0.005 | 0 |
| floor~chain4000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.007 | 0.007 | 2 |
| floor~chain4000~none | `FALSE` | 0.006 | 0.006 | 0 |
| floor~chain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.006 | 4 |
| floor~chain400~none | `FALSE` | 0.003 | 0.005 | 0 |
| floor~dom1000~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.333 | 0.119 | 1 |
| floor~dom1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.386 | 0.181 | 3 |
| floor~dom1000~none | `FALSE` | 0.336 | 0.060 | 0 |
| floor~dom50~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.404 | 0.116 | 3 |
| floor~dom50~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.399 | 0.169 | 5 |
| floor~dom50~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.378 | 0.074 | 1 |
| floor~dom50~none | `FALSE` | 0.328 | 0.055 | 0 |
| floor~fast~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.215 | 0.066 | 2 |
| floor~fast~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.204 | 0.098 | 6 |
| floor~fast~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.236 | 0.093 | 1 |
| floor~fast~none | `FALSE` | 0.198 | 0.033 | 0 |
| floor~fewb~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.016 | 0.018 | 3 |
| floor~fewb~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.017 | 0.020 | 1 |
| floor~fewb~none | `FALSE` | 0.013 | 0.009 | 0 |
| floor~gchain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.007 | 2 |
| floor~gchain400~none | `FALSE` | 0.003 | 0.005 | 0 |
| floor~grow~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.006 | 3 |
| floor~grow~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~iso100k~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.149 | 0.087 | 1 |
| floor~iso100k~none | `FALSE` | 0.128 | 0.017 | 0 |
| floor~jitter~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.069 | 0.047 | 1 |
| floor~jitter~none | `FALSE` | 0.062 | 0.020 | 0 |
| floor~long~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.373 | 0.167 | 3 |
| floor~long~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.466 | 0.239 | 6 |
| floor~long~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.411 | 0.184 | 1 |
| floor~long~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.435 | 0.109 | 2 |
| floor~long~none | `FALSE` | 0.426 | 0.098 | 0 |
| floor~mid~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.046 | 0.032 | 2 |
| floor~mid~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.050 | 0.035 | 1 |
| floor~mid~none | `FALSE` | 0.040 | 0.013 | 0 |
| floor~miss~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.071 | 0.033 | 1 |
| floor~miss~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.069 | 0.040 | 1 |
| floor~miss~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.063 | 0.038 | 1 |
| floor~miss~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.066 | 0.031 | 4 |
| floor~miss~none | `FALSE` | 0.061 | 0.019 | 0 |
| floor~rand200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 4 |
| floor~rand200~none | `FALSE` | 0.003 | 0.005 | 0 |
| floor~rate10~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.088 | 0.044 | 1 |
| floor~rate10~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.105 | 0.059 | 2 |
| floor~rate10~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.091 | 0.067 | 1 |
| floor~rate10~none | `FALSE` | 0.086 | 0.027 | 0 |
| floor~rate20~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.183 | 0.096 | 4 |
| floor~rate20~none | `FALSE` | 0.168 | 0.038 | 0 |
| floor~rate80~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.792 | 0.256 | 1 |
| floor~rate80~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.861 | 0.383 | 2 |
| floor~rate80~none | `FALSE` | 0.829 | 0.110 | 0 |
| floor~satur~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.371 | 0.173 | 1 |
| floor~satur~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.403 | 0.177 | 1 |
| floor~satur~none | `FALSE` | 0.359 | 0.044 | 0 |
| floor~skew2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.047 | 0.023 | 1 |
| floor~skew2000~none | `FALSE` | 0.044 | 0.010 | 0 |
| floor~slow~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.014 | 0.017 | 1 |
| floor~slow~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.013 | 0.018 | 28 |
| floor~slow~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.015 | 0.018 | 7 |
| floor~slow~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.016 | 0.017 | 1 |
| floor~slow~none | `FALSE` | 0.013 | 0.009 | 0 |
| floor~tp1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.068 | 0.040 | 1 |
| floor~tp1000~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.073 | 0.041 | 1 |
| floor~tp1000~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.074 | 0.035 | 2 |
| floor~tp1000~none | `FALSE` | 0.067 | 0.018 | 0 |
| floor~tp250~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.023 | 0.020 | 2 |
| floor~tp250~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.019 | 0.015 | 4 |
| floor~tp250~none | `FALSE` | 0.019 | 0.010 | 0 |
| floor~tp500~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.032 | 0.025 | 1 |
| floor~tp500~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.041 | 0.026 | 3 |
| floor~tp500~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.032 | 0.020 | 18 |
| floor~tp500~none | `FALSE` | 0.038 | 0.012 | 0 |
| floor~uni2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.045 | 0.022 | 2 |
| floor~uni2000~none | `FALSE` | 0.041 | 0.011 | 0 |

monpoly-verified: the floor is a median 25% of a formula's CPU time; more than half on 57 of 225 formulas, more than 80% on 20; the net time is at least 0.05 s on 221.

verimon: the floor is a median 48% of a formula's CPU time; more than half on 199 of 415 formulas, more than 80% on 79; the net time is at least 0.05 s on 285.

verimon/monpoly-verified: geometric mean of the net CPU times 0.11 over the 133 formulas with a net time of at least 0.05 s for both (median 0.10); of the floors, 0.51.

## verimon against monpoly-verified

| | monpoly-verified | verimon |
|---|---|---|
| ok | 225 | 415 |
| timeout | 160 | 0 |
| refused | 0 | 0 |
| unmonitorable | 30 | 0 |
| error | 0 | 0 |

Over the 225 formulas both finish: geometric mean of verimon/monpoly-verified = **0.16**, median 0.18, 225 where verimon is faster, 0 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/monpoly-verified = **0.16**, median 0.18.
Peak RSS: n/a (only VeriMon reports its peak RSS, and only on Linux).

Verdict disagreements: match-pcnt

### By family

| family | n | both ok | geomean verimon/monpoly-verified | min | max | CPU | RSS | monpoly-verified timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 8 | 0.26 | 0.16 | 0.47 | 0.26 | - | 1 | 0 | 0 |
| join_scale | 5 | 5 | 0.18 | 0.11 | 0.34 | 0.18 | - | 0 | 0 | 0 |
| cyclic | 8 | 3 | 0.16 | 0.09 | 0.44 | 0.16 | - | 5 | 0 | 0 |
| andnot | 8 | 8 | 0.14 | 0.10 | 0.16 | 0.14 | - | 0 | 0 | 0 |
| rel | 8 | 8 | 0.27 | 0.16 | 0.36 | 0.27 | - | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.32 | 0.22 | 0.38 | 0.32 | - | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.29 | 0.12 | 0.51 | 0.29 | - | 0 | 0 | 0 |
| once | 16 | 6 | 0.15 | 0.09 | 0.20 | 0.15 | - | 10 | 0 | 0 |
| once_exists | 5 | 2 | 0.09 | 0.08 | 0.09 | 0.09 | - | 3 | 0 | 0 |
| once_scale | 4 | 3 | 0.14 | 0.12 | 0.16 | 0.14 | - | 1 | 0 | 0 |
| since | 13 | 12 | 0.17 | 0.14 | 0.25 | 0.17 | - | 1 | 0 | 0 |
| eventually | 8 | 5 | 0.16 | 0.12 | 0.20 | 0.16 | - | 3 | 0 | 0 |
| until | 6 | 6 | 0.25 | 0.21 | 0.30 | 0.25 | - | 0 | 0 | 0 |
| burst | 9 | 6 | 0.26 | 0.17 | 0.34 | 0.26 | - | 3 | 0 | 0 |
| nested | 11 | 4 | 0.13 | 0.11 | 0.17 | 0.13 | - | 7 | 0 | 0 |
| agg | 8 | 8 | 0.23 | 0.16 | 0.29 | 0.23 | - | 0 | 0 | 0 |
| agg_once | 22 | 11 | 0.16 | 0.10 | 0.24 | 0.16 | - | 11 | 0 | 0 |
| agg_fut | 5 | 2 | 0.17 | 0.16 | 0.18 | 0.17 | - | 3 | 0 | 0 |
| let | 4 | 4 | 0.20 | 0.09 | 0.40 | 0.20 | - | 0 | 0 | 0 |
| wide | 8 | 8 | 0.10 | 0.07 | 0.19 | 0.10 | - | 0 | 0 | 0 |
| long | 12 | 6 | 0.19 | 0.14 | 0.22 | 0.19 | - | 6 | 0 | 0 |
| policy | 10 | 4 | 0.16 | 0.12 | 0.19 | 0.16 | - | 6 | 0 | 0 |
| match | 11 | 11 | 0.22 | 0.10 | 0.43 | 0.22 | - | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.29 | 0.24 | 0.32 | 0.29 | - | 0 | 0 | 0 |
| andrelease | 8 | 0 | - | - | - | - | - | 6 | 0 | 0 |
| frz | 30 | 12 | 0.01 | 0.01 | 0.04 | 0.01 | - | 18 | 0 | 0 |
| frz_rw | 11 | 8 | 0.10 | 0.06 | 0.21 | 0.10 | - | 1 | 0 | 0 |
| restrict | 9 | 3 | 0.27 | 0.21 | 0.31 | 0.27 | - | 4 | 0 | 0 |
| past_inf | 5 | 3 | 0.24 | 0.16 | 0.47 | 0.24 | - | 2 | 0 | 0 |
| derived | 6 | 5 | 0.22 | 0.11 | 0.42 | 0.22 | - | 1 | 0 | 0 |
| terms | 10 | 10 | 0.21 | 0.05 | 0.36 | 0.21 | - | 0 | 0 | 0 |
| agg_more | 10 | 4 | 0.23 | 0.15 | 0.36 | 0.23 | - | 6 | 0 | 0 |
| vm_only | 16 | 14 | 0.21 | 0.07 | 0.36 | 0.21 | - | 1 | 0 | 0 |
| probe | 7 | 3 | 0.14 | 0.11 | 0.20 | 0.14 | - | 4 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 3 | 0.17 | 0.12 | 0.23 | 0.17 | - | 3 | 0 | 0 |
| ceq | 7 | 5 | 0.11 | 0.04 | 0.30 | 0.11 | - | 2 | 0 | 0 |
| state | 42 | 5 | 0.13 | 0.11 | 0.15 | 0.13 | - | 37 | 0 | 0 |
| aggstate | 16 | 1 | 0.14 | 0.14 | 0.14 | 0.14 | - | 15 | 0 | 0 |

### Where verimon is slowest relative to monpoly-verified

| name | log | formula | monpoly-verified s | verimon s | ratio |
|---|---|---|---|---|---|
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.36 | 0.18 | 0.51 |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.42 | 0.20 | 0.48 |
| join-both | base | `A(x,y) AND B(x,y)` | 0.41 | 0.19 | 0.47 |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.44 | 0.21 | 0.47 |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.40 | 0.18 | 0.46 |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.11 | 0.05 | 0.44 |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.55 | 0.24 | 0.43 |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.48 | 0.21 | 0.43 |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.46 | 0.20 | 0.43 |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.42 | 0.18 | 0.42 |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.47 | 0.19 | 0.41 |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.74 | 0.29 | 0.40 |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.48 | 0.19 | 0.39 |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.54 | 0.21 | 0.38 |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.60 | 0.23 | 0.38 |

### Where verimon is fastest relative to monpoly-verified

| name | log | formula | monpoly-verified s | verimon s | ratio |
|---|---|---|---|---|---|
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 3.66 | 0.02 | 0.01 |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | 4.26 | 0.03 | 0.01 |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 2.79 | 0.02 | 0.01 |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 2.44 | 0.02 | 0.01 |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 3.59 | 0.04 | 0.01 |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 4.06 | 0.04 | 0.01 |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 4.03 | 0.05 | 0.01 |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 4.30 | 0.06 | 0.01 |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 4.25 | 0.10 | 0.02 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.63 | 0.02 | 0.03 |

### Timeouts, refusals and errors

| name | log | formula | monpoly-verified | verimon |
|---|---|---|---|---|
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | timeout | 0.26 s |
| tri-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,x)` | timeout | 0.30 s |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | timeout | 0.11 s |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | timeout | 0.21 s |
| cyc4-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,x)` | timeout | 0.36 s |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | timeout | 0.46 s |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | timeout | 0.67 s |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | timeout | 1.18 s |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | timeout | 0.98 s |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | timeout | 0.56 s |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | timeout | 1.10 s |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | timeout | 0.59 s |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | timeout | 0.60 s |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | timeout | 0.75 s |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | timeout | 0.68 s |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | timeout | 0.56 s |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | timeout | 0.28 s |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | timeout | 0.28 s |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | timeout | 0.25 s |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | timeout | 1.06 s |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | timeout | 0.85 s |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | timeout | 1.36 s |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | timeout | 1.39 s |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | timeout | 0.28 s |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | timeout | 0.91 s |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | timeout | 1.36 s |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | timeout | 0.86 s |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | timeout | 0.91 s |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | timeout | 1.61 s |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | timeout | 0.30 s |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | timeout | 0.85 s |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | timeout | 0.89 s |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | timeout | 0.75 s |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | timeout | 0.89 s |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | timeout | 0.71 s |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | timeout | 1.25 s |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | timeout | 0.74 s |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | timeout | 1.19 s |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | timeout | 0.88 s |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | timeout | 0.87 s |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | timeout | 0.77 s |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | timeout | 1.31 s |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | timeout | 1.46 s |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | timeout | 1.17 s |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | timeout | 1.44 s |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | timeout | 0.84 s |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | timeout | 0.50 s |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | timeout | 0.77 s |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | timeout | 0.95 s |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | timeout | 1.11 s |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | timeout | 0.53 s |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | timeout | 0.91 s |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | timeout | 1.33 s |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | timeout | 2.00 s |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | timeout | 0.70 s |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | timeout | 0.47 s |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | timeout | 0.40 s |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | timeout | 0.53 s |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | timeout | 0.36 s |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | timeout | 1.02 s |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.18 s |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.23 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.29 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.43 s |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | timeout | 0.34 s |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.27 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | unmonitorable | 0.61 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.69 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.16 s |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | timeout | 0.10 s |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | timeout | 0.04 s |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | timeout | 0.05 s |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | timeout | 0.03 s |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | timeout | 0.06 s |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | timeout | 0.13 s |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | timeout | 0.14 s |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | timeout | 0.07 s |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | timeout | 0.13 s |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | timeout | 0.02 s |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | timeout | 0.04 s |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | timeout | 0.03 s |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | timeout | 0.04 s |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | timeout | 0.03 s |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | timeout | 0.06 s |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | timeout | 0.10 s |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | timeout | 0.03 s |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | timeout | 0.43 s |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | timeout | 0.20 s |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | unmonitorable | 0.36 s |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | unmonitorable | 0.30 s |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | unmonitorable | 0.35 s |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | unmonitorable | 0.29 s |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | timeout | 0.17 s |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | timeout | 0.17 s |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | timeout | 0.26 s |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | timeout | 0.19 s |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | timeout | 1.02 s |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | timeout | 0.80 s |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | timeout | 0.37 s |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | timeout | 1.12 s |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | timeout | 1.58 s |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | timeout | 1.29 s |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | timeout | 1.00 s |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | timeout | 0.49 s |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | timeout | 0.31 s |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | timeout | 1.72 s |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | unmonitorable | 0.26 s |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | timeout | 0.10 s |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | timeout | 0.13 s |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | timeout | 0.14 s |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | timeout | 0.10 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.05 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.25 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.03 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.17 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.03 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.03 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.22 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | unmonitorable | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.82 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | unmonitorable | 1.47 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | unmonitorable | 1.02 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | 0.26 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | 0.03 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | unmonitorable | 0.51 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | unmonitorable | 0.46 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | unmonitorable | 0.02 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | unmonitorable | 0.02 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | unmonitorable | 0.16 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | unmonitorable | 0.15 s |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | timeout | 0.94 s |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | timeout | 0.94 s |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | timeout | 0.39 s |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | timeout | 0.12 s |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | timeout | 0.15 s |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | timeout | 0.06 s |
| state-flat-m | mid | `(ONCE[0,39] A(x,y)) AND B(y,z)` | timeout | 0.30 s |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.08 s |
| state-fraud-m | mid | `LET r(x,y) = ONCE[0,39] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.44 s |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | timeout | 0.10 s |
| state-since | slow | `((NOT C(x)) SINCE[0,1000] A(x,y)) AND B(y,z)` | timeout | 0.09 s |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | timeout | 0.07 s |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | timeout | 0.05 s |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | timeout | 0.07 s |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | timeout | 0.07 s |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | timeout | 0.12 s |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | timeout | 0.11 s |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | timeout | 0.07 s |
| state-neg-f | fast | `LET r(x,y) = (ONCE[0,4] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | timeout | 0.50 s |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | timeout | 0.08 s |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | timeout | 0.07 s |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | timeout | 0.48 s |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | timeout | 0.65 s |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | timeout | 0.67 s |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | timeout | 0.14 s |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | timeout | 0.40 s |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | timeout | 0.08 s |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | timeout | 0.21 s |
| state-alt | alt | `(ONCE[0,49] A(x,y)) AND B(y,z)` | timeout | 1.01 s |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.39 s |
| state-jitter | jitter | `LET r(x,y) = ONCE[0,33] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.36 s |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | timeout | 0.62 s |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | timeout | 0.57 s |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | timeout | 0.14 s |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | timeout | 0.13 s |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | timeout | 0.14 s |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | timeout | 0.11 s |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.12 s |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | timeout | 0.14 s |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | timeout | 0.12 s |
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | timeout | 0.17 s |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.11 s |
| agg-cntlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- CNT y; x q(x,y)) AND B(x,z)` | timeout | 0.18 s |
| agg-cntonce | slow | `(r <- CNT y; x ONCE[0,1000] A(x,y)) AND B(x,z)` | timeout | 3.61 s |
| agg-cntand | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | timeout | 0.30 s |
| agg-antimany | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT (EXISTS x. ONCE[0,300] A(x,y)))) AND B(x,z)` | timeout | 0.40 s |
| agg-cntor | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND B(x,z)` | timeout | 0.10 s |
| agg-medlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- MED y; x q(x,y)) AND B(x,z)` | timeout | 0.20 s |
| agg-three | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN ((r <- SUM y; x q(x,y)) AND B(x,z)) OR ((r <- CNT y; x q(x,y)) AND B(x,z)) OR ((r <- MAX y; x q(x,y)) AND B(x,z))` | timeout | 0.41 s |
| agg-few | fewb | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | timeout | 0.23 s |
| agg-few-many | fewb | `(r <- CNT y; x ((ONCE[0,500] A(x,y)) AND NOT ONCE[0,500] C(y))) AND ONCE[0,50] B(x,z)` | timeout | 0.24 s |
| agg-few-big | fewb | `(r <- CNT y; x ((ONCE[0,500] A(x,y)) AND NOT ONCE[0,500] A(y,x))) AND ONCE[0,50] B(x,z)` | timeout | 1.40 s |
| agg-big | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND ONCE[0,300] A(x,z)` | timeout | 4.09 s |
| agg-uses | fewb | `LET q(x,r) = (r <- MAX y; x ((ONCE[0,300] A(x,y)) OR (ONCE[0,300] B(x,y)))) IN (EXISTS z. q(x,r) AND A(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,5] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,6] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,7] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,8] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,9] B(x,z))` | timeout | 0.90 s |
| agg-tests | slow | `LET q(x,r) = (r <- MAX y; x ((ONCE[0,100] A(x,y)) OR (ONCE[0,100] B(x,y)))) IN (A(x,r) AND NOT q(x,r)) OR (B(x,r) AND NOT q(x,r)) OR (A(r,x) AND NOT q(x,r)) OR (B(r,x) AND NOT q(x,r)) OR ((ONCE[0,3] A(r,x)) AND NOT q(x,r)) OR ((ONCE[0,4] A(r,x)) AND NOT q(x,r))` | timeout | 1.03 s |
| agg-avguses | slow | `LET q(x,y) = ONCE[0,100] (EXISTS u. A(x,u) AND y = i2f(u)) IN LET s(r,x) = (r <- AVG y; x q(x,y)) IN ((s(r,x) AND B(x,z)) OR (s(r,z) AND B(x,z))) OR (s(r,x) AND C(x) AND z = x)` | timeout | 2.18 s |
| agg-fastor | fast | `c <- MAX y; x ((ONCE[0,10] A(x,y)) OR (ONCE[0,10] B(x,y)))` | timeout | 3.54 s |

## All formulas

Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.

| name | log | formula | monpoly-verified s | monpoly-verified CPU s | monpoly-verified net s | monpoly-verified MB | verimon s | verimon CPU s | verimon net s | verimon MB | ratio | agree | why |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| join-both | base | `A(x,y) AND B(x,y)` | 0.41 | 0.41 | 0.06 | - | 0.19 | 0.19 | -0.01 | 32 | 0.47 | yes | equi-join on both columns: a set intersection |
| join-one | base | `A(x,y) AND B(y,z)` | 1.34 | 1.33 | 0.99 | - | 0.22 | 0.22 | 0.02 | 32 | 0.16 | yes | one shared column, the common case |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.60 | 0.60 | 0.25 | - | 0.23 | 0.22 | 0.02 | 32 | 0.38 | yes | both columns shared, permuted: the index must reorder |
| join-first | base | `A(x,y) AND B(z,x)` | 1.63 | 1.63 | 1.28 | - | 0.28 | 0.28 | 0.09 | 33 | 0.17 | yes | shared column in different positions |
| join-chain3 | base | `A(x,y) AND B(y,z) AND C(z)` | 0.83 | 0.83 | 0.42 | - | 0.23 | 0.22 | 0.00 | 32 | 0.28 | yes | a chain closed by a unary filter |
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | timeout | - | - | - | 0.26 | 0.26 | 0.06 | 33 | - | yes | four-way chain: the multi-way join |
| join-ternary | base | `A(x,y) AND D(y,z,w)` | 0.95 | 0.95 | 0.52 | - | 0.15 | 0.15 | 0.01 | 32 | 0.16 | yes | binary with ternary |
| join-self3 | base | `D(x,y,z) AND D(z,y,x)` | 0.45 | 0.45 | 0.06 | - | 0.10 | 0.10 | 0.02 | 31 | 0.22 | yes | ternary self-join, all columns permuted |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.40 | 0.40 | -0.01 | - | 0.18 | 0.18 | -0.03 | 32 | 0.46 | yes | intersection with unary filters on both columns |
| join-rate10 | rate10 | `A(x,y) AND B(y,z)` | 0.21 | 0.21 | 0.11 | - | 0.07 | 0.07 | 0.01 | 32 | 0.34 | yes | 10 events per predicate per time point |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 1.42 | 1.42 | 1.07 | - | 0.22 | 0.22 | 0.02 | 33 | 0.16 | yes | 40 (the base log) |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 4.06 | 4.03 | 3.17 | - | 0.51 | 0.51 | 0.12 | 33 | 0.13 | yes | 80: result size grows with the square of the rate |
| join-dom50 | dom50 | `A(x,y) AND B(y,z)` | 2.41 | 2.40 | 2.00 | - | 0.27 | 0.27 | 0.10 | 33 | 0.11 | yes | small domain: many matches per key |
| join-dom1000 | dom1000 | `A(x,y) AND B(y,z)` | 0.86 | 0.86 | 0.47 | - | 0.21 | 0.20 | 0.02 | 32 | 0.24 | yes | large domain: few matches, more distinct keys |
| tri-base | base | `A(x,y) AND B(y,z) AND A(z,x)` | 2.51 | 2.49 | 2.14 | - | 0.28 | 0.28 | 0.08 | 33 | 0.11 | yes | a triangle over 40 tuples per operand: almost no result |
| tri-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,x)` | timeout | - | - | - | 0.30 | 0.30 | 0.13 | 33 | - | yes | a small domain: more partial results |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | timeout | - | - | - | 0.11 | 0.11 | 0.09 | 37 | - | yes | uniform: the pairwise join has five times the tuples of an operand |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | timeout | - | - | - | 0.21 | 0.21 | 0.18 | 40 | - | yes | skewed: a few nodes with most of the edges make the pairwise join large |
| cyc4-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,x)` | timeout | - | - | - | 0.36 | 0.36 | 0.19 | 33 | - | yes | a cycle of four over small tables |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | timeout | - | - | - | 0.46 | 0.46 | 0.44 | 48 | - | yes | a cycle of four: two joins grow before the last operand closes it |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.11 | 0.11 | 0.04 | - | 0.05 | 0.05 | 0.01 | 31 | 0.44 | yes | the first two operands share no column: a cross product in the order of the formula |
| order-window | tp250 | `(ONCE[0,20] A(x,y)) AND (ONCE[0,20] B(y,z)) AND C(x)` | 0.87 | 0.87 | 0.85 | - | 0.08 | 0.08 | 0.06 | 35 | 0.09 | yes | two windows are joined before the small table that restricts them |
| andnot-both | base | `A(x,y) AND NOT B(x,y)` | 1.49 | 1.49 | 1.14 | - | 0.24 | 0.24 | 0.04 | 32 | 0.16 | yes | difference on both columns |
| andnot-one | base | `A(x,y) AND NOT C(x)` | 1.44 | 1.43 | 1.01 | - | 0.17 | 0.17 | 0.03 | 32 | 0.12 | yes | anti-join on one column |
| andnot-swap | base | `A(x,y) AND NOT B(y,x)` | 1.80 | 1.79 | 1.44 | - | 0.27 | 0.27 | 0.07 | 33 | 0.15 | yes | permuted |
| andnot-exists | base | `A(x,y) AND NOT (EXISTS z. B(x,z))` | 1.66 | 1.66 | 1.31 | - | 0.27 | 0.27 | 0.07 | 33 | 0.16 | yes | projection, then anti-join |
| andnot-wide | base | `D(x,y,z) AND NOT A(x,y)` | 1.16 | 1.16 | 0.74 | - | 0.16 | 0.16 | 0.02 | 32 | 0.13 | yes | ternary minus binary |
| andnot-chain | base | `A(x,y) AND B(y,z) AND NOT A(z,x)` | 2.49 | 2.49 | 2.14 | - | 0.25 | 0.25 | 0.05 | 33 | 0.10 | yes | anti-join after a join |
| andnot-dom50 | dom50 | `A(x,y) AND NOT B(x,y)` | 1.44 | 1.44 | 1.04 | - | 0.21 | 0.21 | 0.04 | 32 | 0.15 | yes | small domain: most tuples are removed |
| andnot-dom1000 | dom1000 | `A(x,y) AND NOT B(x,y)` | 1.65 | 1.65 | 1.26 | - | 0.21 | 0.20 | 0.02 | 32 | 0.12 | yes | large domain: almost nothing is removed |
| rel-lt | base | `A(x,y) AND x < y` | 0.42 | 0.42 | 0.04 | - | 0.13 | 0.13 | 0.01 | 31 | 0.31 | yes | a filter that keeps half |
| rel-eq | base | `A(x,y) AND x = y` | 0.41 | 0.41 | 0.03 | - | 0.13 | 0.13 | 0.00 | 31 | 0.32 | yes | a filter that keeps almost nothing |
| rel-const | base | `A(x,y) AND x < 20` | 0.38 | 0.38 | 0.00 | - | 0.11 | 0.11 | -0.01 | 31 | 0.30 | yes | constant bound |
| rel-notlt | base | `A(x,y) AND NOT x < y` | 0.48 | 0.47 | 0.09 | - | 0.15 | 0.14 | 0.02 | 31 | 0.32 | yes | negated constraint |
| rel-assign | base | `A(x,y) AND z = x + y` | 0.64 | 0.64 | 0.26 | - | 0.20 | 0.19 | 0.07 | 31 | 0.30 | yes | an assignment adds a column |
| rel-assign2 | base | `A(x,y) AND B(y,z) AND w = x + z` | 1.47 | 1.46 | 1.12 | - | 0.25 | 0.25 | 0.05 | 33 | 0.17 | yes | assignment after a join |
| rel-joinlt | base | `A(x,y) AND B(y,z) AND x < z` | 1.47 | 1.46 | 1.12 | - | 0.23 | 0.23 | 0.03 | 32 | 0.16 | yes | constraint across a join |
| rel-two | base | `A(x,y) AND x < y AND y < 100` | 0.43 | 0.43 | 0.05 | - | 0.16 | 0.16 | 0.03 | 31 | 0.36 | yes | two constraints |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.63 | 0.63 | 0.29 | - | 0.22 | 0.22 | 0.02 | 32 | 0.34 | yes | union |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.54 | 0.54 | 0.19 | - | 0.21 | 0.20 | 0.01 | 32 | 0.38 | yes | union of filtered operands |
| exists-one | base | `EXISTS y. A(x,y)` | 0.60 | 0.60 | 0.22 | - | 0.19 | 0.19 | 0.06 | 31 | 0.31 | yes | projection |
| exists-join | base | `(EXISTS x. A(x,y)) AND B(y,z)` | 0.73 | 0.73 | 0.38 | - | 0.23 | 0.23 | 0.03 | 32 | 0.31 | yes | projection feeding a join |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.64 | 0.64 | 0.23 | - | 0.23 | 0.23 | 0.02 | 32 | 0.37 | yes | quantifier over a join, guarded |
| exists-wide | base | `(EXISTS z. D(x,y,z)) AND NOT A(x,y)` | 0.65 | 0.65 | 0.22 | - | 0.14 | 0.14 | 0.00 | 32 | 0.22 | yes | projection of a ternary, then anti-join |
| prev-unary | base | `PREV[0,1] C(x)` | 0.37 | 0.37 | -0.01 | - | 0.08 | 0.07 | -0.00 | 31 | 0.21 | yes | one time point back |
| next-unary | base | `NEXT[0,1] C(x)` | 0.44 | 0.44 | 0.06 | - | 0.08 | 0.08 | 0.00 | 31 | 0.18 | yes | one time point ahead: a one-step buffer |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.48 | 0.48 | 0.13 | - | 0.21 | 0.20 | 0.01 | 32 | 0.43 | yes | joined with the previous table |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.47 | 0.47 | 0.13 | - | 0.19 | 0.19 | -0.01 | 32 | 0.41 | yes | joined with the next table |
| prev-first | base | `A(x,y) AND NOT PREV[0,1] A(x,y)` | 1.46 | 1.46 | 1.08 | - | 0.17 | 0.17 | 0.05 | 32 | 0.12 | yes | tuples new since the previous time point |
| prev-join3 | base | `A(x,y) AND PREV[0,1] (B(x,z) AND C(z))` | 0.86 | 0.84 | 0.44 | - | 0.21 | 0.21 | -0.00 | 33 | 0.25 | yes | Prev of a join |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.42 | 0.42 | 0.02 | - | 0.20 | 0.20 | 0.01 | 32 | 0.48 | yes | previous time point with the same timestamp |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.36 | 0.36 | -0.03 | - | 0.18 | 0.18 | -0.01 | 32 | 0.51 | yes | next time point with the same timestamp |
| once-raw0 | base | `ONCE[0,0] C(x)` | 0.47 | 0.47 | 0.09 | - | 0.10 | 0.10 | 0.02 | 31 | 0.20 | yes | the current time point only |
| once-raw5 | base | `ONCE[0,5] C(x)` | 0.82 | 0.82 | 0.44 | - | 0.12 | 0.12 | 0.04 | 31 | 0.15 | yes | unguarded, small predicate: the verdict is the window |
| once-raw20 | base | `ONCE[0,20] C(x)` | 0.85 | 0.84 | 0.46 | - | 0.13 | 0.13 | 0.06 | 31 | 0.16 | yes | window of 200 tuples, at most 200 distinct |
| once-g1 | base | `A(x,y) AND ONCE[0,1] B(x,y)` | 1.74 | 1.70 | 1.35 | - | 0.35 | 0.35 | 0.15 | 33 | 0.20 | yes | guarded: the window is probed, not printed |
| once-g5 | base | `A(x,y) AND ONCE[0,5] B(x,y)` | 2.58 | 2.58 | 2.24 | - | 0.38 | 0.38 | 0.18 | 33 | 0.15 | yes | 240 tuples in the window |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | timeout | - | - | - | 0.67 | 0.64 | 0.45 | 38 | - | yes | 2000 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | timeout | - | - | - | 1.18 | 1.18 | 0.98 | 59 | - | yes | 20000: half of the 40000 possible tuples |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | timeout | - | - | - | 0.98 | 0.97 | 0.77 | 107 | - | yes | the window saturates: every tuple has been seen |
| once-first5 | base | `A(x,y) AND NOT ONCE[1,5] A(x,y)` | 3.75 | 3.75 | 3.37 | - | 0.35 | 0.35 | 0.22 | 33 | 0.09 | yes | first occurrence within the window |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | timeout | - | - | - | 0.56 | 0.56 | 0.43 | 36 | - | yes |  |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | timeout | - | - | - | 1.10 | 1.09 | 0.97 | 58 | - | yes |  |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | timeout | - | - | - | 0.59 | 0.59 | 0.46 | 34 | - | yes | positive lower bound: entries wait before they count |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | timeout | - | - | - | 0.60 | 0.60 | 0.46 | 47 | - | yes | a long wait, a short window |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | timeout | - | - | - | 0.75 | 0.74 | 0.55 | 91 | - | yes | unbounded: the window only grows |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | timeout | - | - | - | 0.68 | 0.66 | 0.53 | 86 | - | yes | first occurrence ever |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | timeout | - | - | - | 0.56 | 0.56 | 0.36 | 36 | - | yes | half-open interval |
| onceex-5 | base | `C(x) AND (EXISTS y. ONCE[0,5] A(x,y))` | 3.14 | 3.07 | 2.65 | - | 0.25 | 0.25 | 0.11 | 33 | 0.08 | yes | the window is projected before the guard applies |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | timeout | - | - | - | 0.28 | 0.28 | 0.15 | 33 | - | yes |  |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | timeout | - | - | - | 0.28 | 0.28 | 0.15 | 34 | - | yes |  |
| onceex-not5 | base | `C(x) AND NOT (EXISTS y. ONCE[1,5] A(x,y))` | 3.23 | 3.23 | 2.80 | - | 0.30 | 0.30 | 0.16 | 33 | 0.09 | yes | negated |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | timeout | - | - | - | 0.25 | 0.25 | 0.12 | 34 | - | yes |  |
| once-rate10 | rate10 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.63 | 0.62 | 0.52 | - | 0.10 | 0.10 | 0.04 | 33 | 0.16 | yes | 200 tuples in the window |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | timeout | - | - | - | 1.06 | 1.06 | 0.67 | 36 | - | yes | 1600 |
| once-dom50 | dom50 | `A(x,y) AND ONCE[0,20] B(x,y)` | 3.52 | 3.52 | 3.12 | - | 0.43 | 0.43 | 0.26 | 34 | 0.12 | yes | 2500 possible tuples: the window nearly saturates |
| once-dom1000 | dom1000 | `A(x,y) AND ONCE[0,20] B(x,y)` | 3.70 | 3.70 | 3.31 | - | 0.46 | 0.46 | 0.28 | 34 | 0.13 | yes | a million possible: every tuple new |
| since-bb5 | base | `A(x,y) SINCE[0,5] B(x,y)` | 1.91 | 1.91 | 1.56 | - | 0.30 | 0.30 | 0.10 | 33 | 0.16 | yes | both binary: the left operand must hold at every time point |
| since-bb50 | base | `A(x,y) SINCE[0,50] B(x,y)` | 2.08 | 2.08 | 1.73 | - | 0.36 | 0.36 | 0.16 | 34 | 0.17 | yes |  |
| since-bb500 | base | `A(x,y) SINCE[0,500] B(x,y)` | 2.31 | 2.31 | 1.96 | - | 0.37 | 0.37 | 0.18 | 44 | 0.16 | yes |  |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 2.00 | 2.00 | 1.60 | - | 0.31 | 0.31 | 0.09 | 33 | 0.15 | yes | unary left operand |
| since-u50 | base | `B(x,y) AND (C(x) SINCE[0,50] A(x,y))` | 1.84 | 1.83 | 1.43 | - | 0.35 | 0.35 | 0.13 | 35 | 0.19 | yes |  |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 2.43 | 2.43 | 2.03 | - | 0.39 | 0.38 | 0.17 | 45 | 0.16 | yes |  |
| since-nu5 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,5] A(x,y))` | 3.02 | 3.01 | 2.61 | - | 0.55 | 0.55 | 0.34 | 34 | 0.18 | yes | negated unary left operand |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 3.89 | 3.89 | 3.49 | - | 0.70 | 0.69 | 0.48 | 36 | 0.18 | yes |  |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | 3.96 | 3.96 | 3.56 | - | 0.64 | 0.64 | 0.42 | 45 | 0.16 | yes |  |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | 3.87 | 3.87 | 3.47 | - | 0.53 | 0.53 | 0.31 | 34 | 0.14 | yes | negated binary left operand |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | timeout | - | - | - | 0.85 | 0.85 | 0.63 | 35 | - | yes |  |
| since-lb | base | `A(x,y) SINCE[2,500] B(x,y)` | 1.64 | 1.63 | 1.29 | - | 0.40 | 0.40 | 0.20 | 47 | 0.25 | yes | positive lower bound |
| since-inf | base | `C(x) SINCE[5,*) A(x,y)` | 1.28 | 1.28 | 0.86 | - | 0.29 | 0.29 | 0.16 | 63 | 0.23 | yes | unbounded |
| ev-g1 | base | `A(x,y) AND EVENTUALLY[0,1] B(x,y)` | 1.69 | 1.69 | 1.34 | - | 0.33 | 0.33 | 0.13 | 33 | 0.20 | yes | one time point of delay |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 2.97 | 2.97 | 2.62 | - | 0.52 | 0.52 | 0.32 | 35 | 0.18 | yes | verdicts delayed by 20 time points |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | timeout | - | - | - | 1.36 | 1.31 | 1.11 | 72 | - | yes | 500 time points buffered |
| ev-n1 | base | `A(x,y) AND NOT EVENTUALLY[0,1] B(x,y)` | 2.73 | 2.73 | 2.38 | - | 0.34 | 0.34 | 0.14 | 33 | 0.12 | yes | negated (the P2 shape) |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 4.22 | 4.22 | 3.87 | - | 0.55 | 0.55 | 0.35 | 35 | 0.13 | yes |  |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | timeout | - | - | - | 1.39 | 1.39 | 1.19 | 70 | - | yes |  |
| ev-raw5 | base | `EVENTUALLY[0,5] C(x)` | 0.76 | 0.76 | 0.38 | - | 0.14 | 0.14 | 0.06 | 31 | 0.18 | yes | unguarded, small predicate |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | timeout | - | - | - | 0.28 | 0.28 | 0.14 | 33 | - | yes | quantifier over the future window |
| until-bb5 | base | `A(x,y) UNTIL[0,5] B(x,y)` | 1.30 | 1.30 | 0.95 | - | 0.28 | 0.28 | 0.08 | 33 | 0.21 | yes | both binary |
| until-bb50 | base | `A(x,y) UNTIL[0,50] B(x,y)` | 1.45 | 1.45 | 1.10 | - | 0.37 | 0.37 | 0.17 | 35 | 0.25 | yes |  |
| until-bb500 | base | `A(x,y) UNTIL[0,500] B(x,y)` | 1.61 | 1.60 | 1.26 | - | 0.39 | 0.39 | 0.19 | 51 | 0.24 | yes |  |
| until-u5 | base | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 1.11 | 1.11 | 0.71 | - | 0.29 | 0.29 | 0.08 | 33 | 0.26 | yes | unary left operand |
| until-u50 | base | `B(x,y) AND (C(x) UNTIL[0,50] A(x,y))` | 1.28 | 1.28 | 0.88 | - | 0.39 | 0.38 | 0.17 | 37 | 0.30 | yes |  |
| until-nu20 | base | `B(x,y) AND ((NOT C(x)) UNTIL[0,20] A(x,y))` | 3.02 | 3.02 | 2.62 | - | 0.64 | 0.64 | 0.43 | 36 | 0.21 | yes | negated unary left operand |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 3.07 | 3.07 | 2.67 | - | 0.51 | 0.51 | 0.32 | 37 | 0.17 | yes | the same timestamp only: 60 time points |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | timeout | - | - | - | 0.91 | 0.91 | 0.71 | 47 | - | yes | 180 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | timeout | - | - | - | 1.36 | 1.34 | 1.14 | 68 | - | yes | 660 time points buffered under the conjunction |
| burst-p2 | burst | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,5] C(y)` | 0.85 | 0.85 | 0.44 | - | 0.21 | 0.21 | 0.06 | 36 | 0.25 | yes | the P2 policy shape |
| burst-u1 | burst | `A(x,y) UNTIL[0,1] B(x,y)` | 1.29 | 1.28 | 0.89 | - | 0.37 | 0.37 | 0.18 | 36 | 0.29 | yes | Until over 120 time points |
| burst-u5 | burst | `A(x,y) UNTIL[0,5] B(x,y)` | 1.25 | 1.25 | 0.85 | - | 0.36 | 0.36 | 0.17 | 41 | 0.29 | yes |  |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 1.18 | 1.17 | 0.75 | - | 0.40 | 0.40 | 0.21 | 46 | 0.34 | yes | unary left operand |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | timeout | - | - | - | 0.86 | 0.86 | 0.66 | 46 | - | yes | the past on the same log, for comparison |
| burst-p3 | burst | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 1.25 | 1.23 | 0.84 | - | 0.35 | 0.35 | 0.15 | 44 | 0.28 | yes | the P3 policy shape |
| nest-oo5 | base | `A(x,y) AND ONCE[0,5] (B(y,z) AND ONCE[0,5] C(z))` | 3.23 | 3.23 | 2.83 | - | 0.34 | 0.34 | 0.13 | 33 | 0.11 | yes | a window over a window |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | timeout | - | - | - | 0.91 | 0.91 | 0.69 | 34 | - | yes |  |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | timeout | - | - | - | 1.61 | 1.61 | 1.39 | 36 | - | yes |  |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | timeout | - | - | - | 0.30 | 0.30 | 0.23 | 35 | - | yes | a long outer window, on the thin log |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | timeout | - | - | - | 0.85 | 0.85 | 0.64 | 35 | - | yes | future over past |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | timeout | - | - | - | 0.89 | 0.89 | 0.67 | 36 | - | yes | past over future |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | timeout | - | - | - | 0.75 | 0.75 | 0.54 | 36 | - | yes | a window as the left operand of Since |
| nest-notso | base | `A(x,y) AND NOT ((B(x,y) SINCE[0,20] A(x,y)) AND ONCE[0,20] C(y))` | 3.93 | 3.93 | 3.53 | - | 0.43 | 0.43 | 0.21 | 34 | 0.11 | yes | negated Since |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 2.94 | 2.93 | 2.53 | - | 0.41 | 0.38 | 0.17 | 34 | 0.14 | yes | anti-join with a Since |
| nest-notuntil | base | `A(x,y) AND NOT (C(x) UNTIL[0,20] B(x,y))` | 2.24 | 2.23 | 1.83 | - | 0.37 | 0.37 | 0.16 | 34 | 0.17 | yes | anti-join with an Until |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | timeout | - | - | - | 0.89 | 0.89 | 0.69 | 39 | - | yes | last occurrence: past and future together |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 1.07 | 1.07 | 0.69 | - | 0.24 | 0.23 | 0.11 | 32 | 0.22 | yes | grouped count, about 200 groups |
| agg-sum | base | `r <- SUM y; x A(x,y)` | 1.04 | 1.04 | 0.66 | - | 0.23 | 0.23 | 0.10 | 32 | 0.22 | yes |  |
| agg-min | base | `r <- MIN y; x A(x,y)` | 0.88 | 0.88 | 0.50 | - | 0.25 | 0.25 | 0.12 | 32 | 0.28 | yes |  |
| agg-max | base | `r <- MAX y; x A(x,y)` | 1.03 | 1.03 | 0.65 | - | 0.23 | 0.23 | 0.10 | 32 | 0.22 | yes |  |
| agg-avg | base | `r <- AVG y; x A(x,y)` | 1.04 | 1.04 | 0.66 | - | 0.29 | 0.29 | 0.17 | 32 | 0.28 | yes |  |
| agg-med | base | `r <- MED y; x A(x,y)` | 1.10 | 1.09 | 0.71 | - | 0.32 | 0.32 | 0.19 | 32 | 0.29 | yes | the median needs the whole group |
| agg-nogroup | base | `r <- CNT y A(x,y)` | 0.72 | 0.72 | 0.34 | - | 0.14 | 0.14 | 0.01 | 31 | 0.19 | yes | one group |
| agg-join | base | `r <- CNT z; x (A(x,y) AND B(y,z))` | 1.64 | 1.64 | 1.29 | - | 0.27 | 0.27 | 0.07 | 33 | 0.16 | yes | aggregation of a join |
| aggonce-cnt5 | base | `r <- CNT y; x ONCE[0,5] A(x,y)` | 4.25 | 4.25 | 3.87 | - | 0.48 | 0.48 | 0.36 | 33 | 0.11 | yes | grouped count of the window |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 0.71 | 0.71 | 0.58 | 35 | - | yes |  |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | timeout | - | - | - | 1.25 | 1.24 | 1.12 | 51 | - | yes |  |
| aggonce-sum5 | base | `r <- SUM y; x ONCE[0,5] A(x,y)` | 3.97 | 3.97 | 3.59 | - | 0.50 | 0.50 | 0.37 | 33 | 0.12 | yes |  |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 0.74 | 0.74 | 0.62 | 35 | - | yes |  |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | timeout | - | - | - | 1.19 | 1.19 | 1.06 | 50 | - | yes |  |
| aggonce-min5 | base | `r <- MIN y; x ONCE[0,5] A(x,y)` | 4.34 | 4.33 | 3.95 | - | 0.54 | 0.54 | 0.41 | 34 | 0.12 | yes | the extremum leaves with its tuple: an order per group |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 0.88 | 0.88 | 0.76 | 37 | - | yes |  |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 0.87 | 0.87 | 0.75 | 37 | - | yes |  |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | timeout | - | - | - | 0.77 | 0.77 | 0.65 | 34 | - | yes |  |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 1.31 | 1.31 | 1.18 | 36 | - | yes |  |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | 4.28 | 4.28 | 3.90 | - | 1.02 | 1.02 | 0.89 | 34 | 0.24 | yes |  |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | timeout | - | - | - | 1.46 | 1.45 | 1.33 | 35 | - | yes |  |
| aggonce-c5 | base | `r <- CNT x ONCE[0,5] C(x)` | 0.71 | 0.71 | 0.33 | - | 0.11 | 0.11 | 0.03 | 31 | 0.16 | yes | closed left operand, no group: the fused window |
| aggonce-c50 | base | `r <- CNT x ONCE[0,50] C(x)` | 0.64 | 0.64 | 0.26 | - | 0.13 | 0.13 | 0.05 | 32 | 0.20 | yes |  |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.57 | 0.57 | 0.19 | - | 0.12 | 0.12 | 0.04 | 35 | 0.21 | yes |  |
| aggonce-c2000 | base | `r <- CNT x ONCE[0,2000] C(x)` | 0.55 | 0.55 | 0.17 | - | 0.12 | 0.12 | 0.04 | 36 | 0.22 | yes |  |
| aggonce-wide | base | `r <- CNT z; x,y ONCE[0,5] D(x,y,z)` | 1.29 | 1.29 | 0.90 | - | 0.23 | 0.23 | 0.15 | 32 | 0.18 | yes | two group columns over a ternary window |
| aggonce-rate10 | rate10 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.63 | 1.63 | 1.54 | - | 0.27 | 0.27 | 0.23 | 33 | 0.17 | yes | the same sum as the rate and the domain grow |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | timeout | - | - | - | 1.17 | 1.17 | 0.91 | 35 | - | yes |  |
| aggonce-dom50 | dom50 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 3.95 | 3.94 | 3.54 | - | 0.40 | 0.40 | 0.28 | 34 | 0.10 | yes | 50 groups, many tuples each |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | timeout | - | - | - | 1.44 | 1.44 | 1.32 | 35 | - | yes | up to 840 groups of one or two tuples |
| aggev-cnt5 | base | `r <- CNT y; x EVENTUALLY[0,5] A(x,y)` | 3.48 | 3.48 | 3.10 | - | 0.62 | 0.62 | 0.49 | 33 | 0.18 | yes | the window completes late |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | timeout | - | - | - | 0.84 | 0.84 | 0.71 | 34 | - | yes |  |
| aggguard-cnt | base | `A(x,y) AND (r <- CNT z; y B(y,z)) AND r < 3` | 2.06 | 2.06 | 1.71 | - | 0.34 | 0.34 | 0.14 | 33 | 0.16 | yes | aggregate joined and filtered |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | timeout | - | - | - | 0.50 | 0.50 | 0.36 | 35 | - | yes | aggregate of a window, guarded |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | timeout | - | - | - | 0.77 | 0.77 | 0.63 | 34 | - | yes | aggregate of a window, anti-joined |
| let-once | base | `LET P(x) = ONCE[0,50] C(x) IN A(x,y) AND P(x)` | 2.55 | 2.55 | 2.13 | - | 0.22 | 0.22 | 0.08 | 33 | 0.09 | yes | a window bound once, used as a predicate |
| let-twice | base | `LET Q(x,y) = A(x,y) AND B(y,x) IN Q(x,y) AND ONCE[0,50] Q(y,x)` | 0.69 | 0.69 | 0.34 | - | 0.20 | 0.20 | 0.00 | 33 | 0.30 | yes | one definition used twice, permuted |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.74 | 0.74 | 0.34 | - | 0.29 | 0.29 | 0.08 | 33 | 0.40 | yes | a negated definition |
| let-nested | base | `LET P(x,y) = A(x,y) AND NOT B(x,y) IN LET Q(x) = EXISTS y. P(x,y) IN C(x) AND Q(x)` | 1.83 | 1.83 | 1.42 | - | 0.28 | 0.28 | 0.07 | 33 | 0.15 | yes | two levels |
| wide-once5 | base | `D(x,y,z) AND ONCE[0,5] D(x,y,z)` | 1.65 | 1.65 | 1.26 | - | 0.13 | 0.12 | 0.04 | 32 | 0.08 | yes | three-column tuples in the window |
| wide-once50 | base | `D(x,y,z) AND ONCE[0,50] D(x,y,z)` | 2.48 | 2.43 | 2.05 | - | 0.19 | 0.19 | 0.11 | 33 | 0.08 | yes |  |
| wide-once500 | base | `D(x,y,z) AND ONCE[0,500] D(x,y,z)` | 3.12 | 3.11 | 2.72 | - | 0.28 | 0.28 | 0.20 | 39 | 0.09 | yes |  |
| wide-first | base | `D(x,y,z) AND NOT ONCE[1,50] D(x,y,z)` | 2.35 | 2.35 | 1.96 | - | 0.17 | 0.17 | 0.09 | 33 | 0.07 | yes | first occurrence of a ternary tuple |
| wide-ev | base | `D(x,y,z) AND EVENTUALLY[0,20] D(x,y,z)` | 1.65 | 1.65 | 1.26 | - | 0.15 | 0.15 | 0.07 | 33 | 0.09 | yes |  |
| wide-since | base | `D(x,y,z) SINCE[0,20] D(z,y,x)` | 0.80 | 0.80 | 0.41 | - | 0.12 | 0.12 | 0.04 | 32 | 0.16 | yes | Since with permuted ternary operands |
| wide-until | base | `D(x,y,z) UNTIL[0,20] D(z,y,x)` | 0.66 | 0.66 | 0.27 | - | 0.12 | 0.12 | 0.04 | 32 | 0.19 | yes |  |
| wide-oncejoin | base | `D(x,y,z) AND ONCE[0,50] (A(x,y) AND B(y,z))` | 2.50 | 2.49 | 2.08 | - | 0.32 | 0.32 | 0.12 | 34 | 0.13 | yes | a join inside the window |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 2.04 | 2.04 | 1.57 | - | 0.43 | 0.43 | 0.19 | 33 | 0.21 | yes | 88 tuples in the window |
| long-g100 | long | `A(x,y) AND ONCE[0,100] B(x,y)` | 3.80 | 3.80 | 3.33 | - | 0.53 | 0.53 | 0.29 | 34 | 0.14 | yes | 808 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | timeout | - | - | - | 0.95 | 0.95 | 0.71 | 44 | - | yes | 8008 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | timeout | - | - | - | 1.11 | 1.11 | 0.87 | 109 | - | yes | 80008: twice the 40000 possible tuples |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | timeout | - | - | - | 0.53 | 0.53 | 0.36 | 34 | - | yes |  |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | timeout | - | - | - | 0.91 | 0.91 | 0.74 | 109 | - | yes |  |
| long-ev100 | long | `A(x,y) AND NOT EVENTUALLY[0,100] B(x,y)` | 4.28 | 4.28 | 3.81 | - | 0.67 | 0.67 | 0.43 | 35 | 0.16 | yes | 100 time points buffered |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | timeout | - | - | - | 1.33 | 1.33 | 1.09 | 51 | - | yes | 1000 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 1.64 | 1.62 | 1.21 | - | 0.34 | 0.34 | 0.16 | 33 | 0.21 | yes |  |
| long-cnt100 | long | `r <- CNT x ONCE[0,100] C(x)` | 0.98 | 0.98 | 0.54 | - | 0.21 | 0.21 | 0.10 | 33 | 0.22 | yes | the fused count over 400 tuples |
| long-cnt10000 | long | `r <- CNT x ONCE[0,10000] C(x)` | 0.90 | 0.89 | 0.46 | - | 0.19 | 0.19 | 0.08 | 45 | 0.21 | yes | over 40000 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | timeout | - | - | - | 2.00 | 2.00 | 1.83 | 34 | - | yes | grouped sum over 800 tuples |
| pol-p2 | base | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,6] C(y)` | 1.30 | 1.30 | 0.88 | - | 0.22 | 0.22 | 0.08 | 33 | 0.17 | yes | P2: no report within six seconds |
| pol-p3 | base | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 1.62 | 1.62 | 1.27 | - | 0.30 | 0.30 | 0.10 | 34 | 0.19 | yes | P3: no earlier authorisation |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | timeout | - | - | - | 0.70 | 0.70 | 0.49 | 36 | - | yes | an A without a matching B in the window |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | timeout | - | - | - | 0.47 | 0.47 | 0.25 | 33 | - | yes | a nested chain of conditions |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | timeout | - | - | - | 0.40 | 0.40 | 0.27 | 36 | - | yes | a count over a window against a threshold |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | timeout | - | - | - | 0.53 | 0.53 | 0.39 | 36 | - | yes | a sum over a window, anti-joined and thresholded |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | timeout | - | - | - | 0.36 | 0.36 | 0.16 | 35 | - | yes | first occurrence of a joined pair |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 4.35 | 4.35 | 3.95 | - | 0.77 | 0.77 | 0.55 | 38 | 0.18 | yes | past and future conditions together |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | timeout | - | - | - | 1.02 | 1.02 | 0.83 | 58 | - | yes | the same on the bursty log |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 1.80 | 1.80 | 1.38 | - | 0.22 | 0.22 | 0.09 | 33 | 0.12 | yes | a Let-bound condition used positively and negatively |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.46 | 0.46 | 0.12 | - | 0.20 | 0.20 | -0.00 | 33 | 0.43 | yes | a one-test past regex, guarded |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.55 | 0.55 | 0.20 | - | 0.24 | 0.24 | 0.04 | 33 | 0.43 | yes | the same over a longer window |
| match-palt | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? + B(x,y)?)` | 1.76 | 1.76 | 1.42 | - | 0.25 | 0.25 | 0.05 | 33 | 0.14 | yes | a choice: two tables per step |
| match-pseq | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? . B(x,y)?)` | 2.18 | 2.18 | 1.83 | - | 0.23 | 0.23 | 0.03 | 33 | 0.11 | yes | a concatenation: the derivative walks two states |
| match-pstar | base | `A(x,y) AND MATCHP[0,10] (B(x,y)? . (A(x,y)? . B(x,y)?)*)` | 2.64 | 2.64 | 2.29 | - | 0.27 | 0.27 | 0.07 | 33 | 0.10 | yes | a star: the derivative set grows |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.48 | 0.48 | 0.13 | - | 0.19 | 0.19 | -0.01 | 33 | 0.39 | yes | the future twin, which buffers the window |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 1.85 | 1.85 | 1.50 | - | 0.31 | 0.31 | 0.12 | 34 | 0.17 | yes | a choice in the future |
| match-fseq | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? . B(x,y)?)` | 1.39 | 1.39 | 1.04 | - | 0.23 | 0.23 | 0.03 | 33 | 0.16 | yes | a concatenation in the future |
| match-fburst | burst | `A(x,y) AND MATCHF[0,3] B(x,y)?` | 1.37 | 1.37 | 0.97 | - | 0.41 | 0.41 | 0.22 | 40 | 0.30 | yes | the future regex on the bursty log |
| match-pnarrow | base | `C(x) AND MATCHP[0,20] (EXISTS y. A(x,y))?` | 0.65 | 0.65 | 0.22 | - | 0.23 | 0.23 | 0.09 | 33 | 0.36 | yes | the operand is narrower than the node's frame |
| match-pcnt | base | `r <- CNT x MATCHP[0,20] C(x)?` | 0.52 | 0.52 | 0.14 | - | 0.09 | 0.09 | 0.01 | 31 | 0.18 | NO | an aggregate over a past regex |
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | 1.04 | 1.04 | 0.69 | - | 0.25 | 0.25 | 0.05 | 33 | 0.24 | yes | a short window, the trigger at the conjunct's frame |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | 0.91 | 0.91 | 0.56 | - | 0.29 | 0.29 | 0.09 | 34 | 0.32 | yes | a longer window |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | 1.37 | 1.37 | 1.02 | - | 0.38 | 0.38 | 0.18 | 34 | 0.27 | yes | a positive lower bound: the window starts empty |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | 0.99 | 0.99 | 0.64 | - | 0.30 | 0.30 | 0.11 | 63 | 0.31 | yes | unbounded |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | 0.95 | 0.95 | 0.55 | - | 0.29 | 0.28 | 0.07 | 33 | 0.30 | yes | the trigger narrower than the conjunct |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.18 | 0.18 | -0.01 | 33 | - | yes | PAST_ALWAYS as a conjunct: the left operand B(x,y) AND FALSE |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.23 | 0.23 | 0.04 | 33 | - | yes | the release twin of atrig-5 |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | - | - | - | 0.29 | 0.29 | 0.09 | 34 | - | yes | a longer window |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | - | - | - | 0.43 | 0.43 | 0.23 | 34 | - | yes | a positive lower bound |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | timeout | - | - | - | 0.34 | 0.34 | 0.13 | 34 | - | yes | the release narrower than the conjunct |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.27 | 0.27 | 0.07 | 33 | - | yes | releases that decide the verdict |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | unmonitorable | - | - | - | 0.61 | 0.61 | 0.41 | 98 | - | yes | a negated left operand through the freeze rewrite |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.69 | 0.69 | 0.49 | 35 | - | yes | a temporal conjunct |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.16 | 0.16 | -0.04 | 33 | - | yes | ALWAYS as a conjunct: the left operand B(x,y) AND FALSE (Rewriting.thy) |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 2.44 | 2.44 | 2.41 | - | 0.02 | 0.02 | 0.00 | 31 | 0.01 | yes | no temporal operator under the freeze: the cost of FRZ itself |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 4.06 | 4.05 | 4.02 | - | 0.04 | 0.04 | 0.02 | 32 | 0.01 | yes | a past window over the frozen predicate |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 4.30 | 4.30 | 4.26 | - | 0.06 | 0.06 | 0.04 | 33 | 0.01 | yes | a wider one |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | timeout | - | - | - | 0.10 | 0.10 | 0.08 | 38 | - | yes | wider still |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 4.25 | 4.25 | 4.22 | - | 0.10 | 0.10 | 0.08 | 40 | 0.02 | yes | the unbounded past |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 4.03 | 4.03 | 4.00 | - | 0.05 | 0.05 | 0.03 | 32 | 0.01 | yes | a window that misses the current time point |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 2.79 | 2.79 | 2.75 | - | 0.02 | 0.02 | 0.00 | 31 | 0.01 | yes | the previous time point |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | timeout | - | - | - | 0.04 | 0.04 | 0.01 | 32 | - | yes | a Since whose interval misses the current time point |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | timeout | - | - | - | 0.05 | 0.05 | 0.03 | 32 | - | yes | the future dual of frz-oncelb |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | timeout | - | - | - | 0.03 | 0.03 | 0.01 | 32 | - | yes | and of frz-sincelb |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | timeout | - | - | - | 0.06 | 0.06 | 0.04 | 35 | - | yes | a frozen formula that lags: the window is replayed |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | timeout | - | - | - | 0.13 | 0.13 | 0.11 | 36 | - | yes | it lags, and the frozen predicate is negated: nothing to hoist |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | timeout | - | - | - | 0.14 | 0.14 | 0.12 | 36 | - | yes | it lags, and the frozen predicate is the left operand of a Since |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | timeout | - | - | - | 0.07 | 0.07 | 0.05 | 35 | - | yes | frz-neglag with a lag of 30 time points: many pending verdicts |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | timeout | - | - | - | 0.13 | 0.13 | 0.11 | 36 | - | yes | and frz-sincelag |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | timeout | - | - | - | 0.02 | 0.02 | 0.00 | 31 | - | yes | the next time point |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | timeout | - | - | - | 0.04 | 0.04 | 0.02 | 32 | - | yes | a future window |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | timeout | - | - | - | 0.03 | 0.03 | 0.01 | 32 | - | yes | the frozen predicate in Since's right operand |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 3.66 | 3.66 | 3.64 | - | 0.02 | 0.02 | 0.00 | 32 | 0.01 | yes | and in Until's |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | timeout | - | - | - | 0.04 | 0.04 | 0.02 | 32 | - | yes | a temporal formula frozen |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | timeout | - | - | - | 0.03 | 0.03 | 0.01 | 32 | - | yes | two freezes, nested |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 1.16 | 1.16 | 1.13 | - | 0.04 | 0.04 | 0.02 | 32 | 0.04 | yes | a binary frozen predicate |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | timeout | - | - | - | 0.06 | 0.06 | 0.04 | 32 | - | yes | an aggregation over the frozen window |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | 4.26 | 4.26 | 4.23 | - | 0.03 | 0.03 | 0.01 | 32 | 0.01 | yes | a projection over it |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 3.59 | 3.59 | 3.56 | - | 0.04 | 0.04 | 0.02 | 32 | 0.01 | yes | the freeze under a conjunction |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 1.02 | 1.02 | 1.00 | - | 0.04 | 0.04 | 0.02 | 32 | 0.04 | yes | frz-once20 on 250 time points |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | timeout | - | - | - | 0.10 | 0.10 | 0.06 | 33 | - | yes | and on 1000 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.63 | 0.63 | 0.61 | - | 0.02 | 0.02 | 0.00 | 31 | 0.03 | yes | frz-now on 250 time points |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | timeout | - | - | - | 0.03 | 0.03 | -0.00 | 31 | - | yes | and on 1000 |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | timeout | - | - | - | 0.43 | 0.43 | 0.35 | 41 | - | yes | nested releases with 0 in their intervals below a freeze: the right operands are shared |
| frzrw-once | base | `C(x) AND ONCE[0,5] NOT B(x,x)` | 1.44 | 1.44 | 1.03 | - | 0.16 | 0.15 | 0.03 | 32 | 0.11 | yes | the guard frozen into a past window |
| frzrw-once20 | base | `C(x) AND ONCE[0,20] NOT B(x,x)` | 2.66 | 2.65 | 2.24 | - | 0.16 | 0.16 | 0.03 | 32 | 0.06 | yes | a wider one |
| frzrw-oncelb | base | `C(x) AND ONCE[2,10] NOT B(x,x)` | 2.20 | 2.19 | 1.79 | - | 0.30 | 0.30 | 0.17 | 35 | 0.13 | yes | a window that misses the current time point |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | timeout | - | - | - | 0.20 | 0.20 | 0.00 | 33 | - | yes | a binary guard |
| frzrw-sincer | base | `C(x) AND (C(x) SINCE[0,5] NOT B(x,x))` | 2.25 | 2.24 | 1.84 | - | 0.13 | 0.13 | 0.01 | 32 | 0.06 | yes | into Since's right operand |
| frzrw-sincelb | base | `C(x) AND ((EXISTS y. A(x,y)) SINCE[1,5] NOT B(x,x))` | 2.74 | 2.73 | 2.33 | - | 0.58 | 0.58 | 0.36 | 33 | 0.21 | yes | and with an interval that misses the current time point |
| frzrw-ev | base | `C(x) AND EVENTUALLY[0,5] NOT B(x,x)` | 2.28 | 2.28 | 1.88 | - | 0.15 | 0.15 | 0.03 | 32 | 0.07 | yes | into a future window |
| frzrw-untilr | base | `C(x) AND (C(x) UNTIL[0,5] NOT B(x,x))` | 1.65 | 1.64 | 1.23 | - | 0.13 | 0.13 | 0.01 | 32 | 0.08 | yes | into Until's right operand |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | unmonitorable | - | - | - | 0.36 | 0.36 | 0.16 | 33 | - | yes | a rare guard outside a negated Since, whose left operand restricts the right one by NEXT |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | unmonitorable | - | - | - | 0.30 | 0.30 | 0.10 | 33 | - | yes | and outside a disjunction |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | 2.41 | 2.41 | 2.00 | - | 0.39 | 0.39 | 0.19 | 56 | 0.16 | yes | a rare guard outside a Since with a large left operand: frozen |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | unmonitorable | - | - | - | 0.35 | 0.35 | 0.15 | 33 | - | yes | an interval without 0: the left operand restricts the right one, without a guard |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | unmonitorable | - | - | - | 0.29 | 0.29 | 0.09 | 33 | - | yes | and its future dual |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | timeout | - | - | - | 0.17 | 0.17 | 0.08 | 33 | - | yes | below a past window, a frequent guard outside |
| rst-since1-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y))` | 1.30 | 1.29 | 0.89 | - | 0.40 | 0.40 | 0.20 | 33 | 0.31 | yes | and a rare guard outside |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | timeout | - | - | - | 0.17 | 0.17 | 0.08 | 32 | - | yes | an interval with 0: only distance 0 needs the frequent guard |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 1.34 | 1.34 | 0.94 | - | 0.28 | 0.28 | 0.08 | 33 | 0.21 | yes | and a rare guard outside |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | timeout | - | - | - | 0.26 | 0.26 | 0.16 | 35 | - | yes | a comparison as the right operand |
| rst-since0-d | base | `D(x,x,y) AND ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] x > 100)` | 1.11 | 1.11 | 0.70 | - | 0.35 | 0.35 | 0.15 | 33 | 0.31 | yes | and directly under a rare guard, where the split gains nothing |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | timeout | - | - | - | 0.19 | 0.19 | 0.09 | 33 | - | yes | rst-since0-o with Until |
| inf-since | base | `A(x,y) SINCE[0,*) B(x,y)` | 1.91 | 1.91 | 1.56 | - | 0.31 | 0.31 | 0.11 | 62 | 0.16 | yes | unbounded Since |
| inf-sincelb | base | `A(x,y) SINCE[5,*) B(x,y)` | 1.32 | 1.32 | 0.97 | - | 0.25 | 0.25 | 0.05 | 62 | 0.19 | yes | with a lower bound |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | timeout | - | - | - | 1.02 | 1.02 | 0.88 | 79 | - | yes | with a negated left operand |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.44 | 0.44 | 0.09 | - | 0.21 | 0.21 | 0.01 | 32 | 0.47 | yes | Prev with an unbounded interval |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | timeout | - | - | - | 0.80 | 0.80 | 0.67 | 96 | - | yes | an aggregation over the whole past |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 1.48 | 1.48 | 1.08 | - | 0.22 | 0.22 | 0.01 | 33 | 0.15 | yes | an implication under a guard |
| der-forall | base | `C(x) AND FORALL y. (A(x,y) IMPLIES y < 150)` | 0.58 | 0.58 | 0.16 | - | 0.17 | 0.17 | 0.03 | 32 | 0.29 | yes | a universal quantifier: an anti-join with a filter |
| der-true | base | `A(x,y) AND TRUE` | 1.37 | 1.36 | 0.98 | - | 0.15 | 0.15 | 0.02 | 32 | 0.11 | yes | a trivially true conjunct |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.42 | 0.42 | 0.07 | - | 0.18 | 0.18 | -0.02 | 32 | 0.42 | yes | a trivially false disjunct |
| der-guardhist | base | `C(x) AND HISTORICALLY[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 1.39 | 1.39 | 0.99 | - | 0.36 | 0.36 | 0.15 | 33 | 0.26 | yes | a guarded past Always |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | timeout | - | - | - | 0.37 | 0.37 | 0.16 | 33 | - | yes | a guarded future Always |
| term-mul | base | `A(x,y) AND z = x * y` | 0.57 | 0.57 | 0.19 | - | 0.18 | 0.17 | 0.05 | 31 | 0.31 | yes | multiplication |
| term-mod | base | `A(x,y) AND z = x MOD 7` | 0.56 | 0.56 | 0.18 | - | 0.17 | 0.17 | 0.05 | 31 | 0.31 | yes | remainder |
| term-div | base | `A(x,y) AND z = x / 3` | 0.61 | 0.61 | 0.23 | - | 0.17 | 0.17 | 0.05 | 31 | 0.28 | yes | division |
| term-neg | base | `A(x,y) AND z = -x` | 0.59 | 0.59 | 0.21 | - | 0.16 | 0.16 | 0.04 | 31 | 0.27 | yes | negation |
| term-i2f | base | `A(x,y) AND z = i2f(x)` | 0.67 | 0.67 | 0.29 | - | 0.24 | 0.24 | 0.11 | 32 | 0.36 | yes | to a float |
| term-f2i | base | `A(x,y) AND z = f2i(i2f(x) + 0.5)` | 0.61 | 0.61 | 0.22 | - | 0.18 | 0.18 | 0.05 | 31 | 0.30 | yes | float arithmetic and back |
| term-modfilt | base | `A(x,y) AND x MOD 10 = 0` | 0.42 | 0.42 | 0.04 | - | 0.15 | 0.15 | 0.02 | 31 | 0.35 | yes | a constraint over a term |
| term-chain | base | `A(x,y) AND z = x + y AND w = z * 2 AND w < 300` | 0.68 | 0.68 | 0.30 | - | 0.21 | 0.20 | 0.08 | 32 | 0.30 | yes | assignments feeding assignments and a filter |
| term-tp | base | `A(x,y) AND tp(i)` | 3.66 | 3.66 | 3.28 | - | 0.18 | 0.18 | 0.05 | 32 | 0.05 | yes | the time point as a column |
| term-ts | base | `A(x,y) AND ts(t) AND t MOD 10 = 0` | 3.28 | 3.28 | 2.90 | - | 0.17 | 0.17 | 0.04 | 32 | 0.05 | yes | the timestamp as a column, filtered |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | timeout | - | - | - | 1.12 | 1.12 | 0.99 | 35 | - | yes | AVG over a past window |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 1.58 | 1.58 | 1.45 | 37 | - | yes | MED over a wide one |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 2.97 | 2.97 | 2.62 | - | 0.44 | 0.44 | 0.24 | 33 | 0.15 | yes | over a Since |
| agg-until | base | `r <- SUM y; x (B(x,y) UNTIL[0,5] A(x,y))` | 2.03 | 2.03 | 1.69 | - | 0.40 | 0.40 | 0.20 | 33 | 0.20 | yes | over an Until |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | timeout | - | - | - | 1.29 | 1.29 | 1.16 | 35 | - | yes | AVG over a future window |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | timeout | - | - | - | 1.00 | 1.00 | 0.87 | 35 | - | yes | MIN over a future window |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | timeout | - | - | - | 0.49 | 0.49 | 0.37 | 34 | - | yes | an aggregation of an aggregation |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | timeout | - | - | - | 0.31 | 0.30 | 0.18 | 33 | - | yes | over a projected window |
| agg-empty | base | `r <- CNT y ONCE[0,5] (A(x,y) AND x < 0)` | 0.44 | 0.44 | 0.06 | - | 0.12 | 0.12 | -0.01 | 31 | 0.27 | yes | over an always empty table: the default value |
| agg-float | base | `r <- SUM z; x (A(x,y) AND z = i2f(y))` | 1.06 | 1.06 | 0.68 | - | 0.38 | 0.38 | 0.26 | 32 | 0.36 | yes | a sum of floats |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | 0.67 | 0.67 | 0.32 | - | 0.24 | 0.24 | 0.04 | 33 | 0.36 | yes | Trigger |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | 0.80 | 0.80 | 0.45 | - | 0.25 | 0.25 | 0.05 | 33 | 0.31 | yes | with a negated left operand |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | 0.85 | 0.85 | 0.44 | - | 0.25 | 0.25 | 0.13 | 51 | 0.29 | yes | over the unbounded past |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | 1.48 | 1.48 | 1.13 | - | 0.21 | 0.21 | 0.01 | 33 | 0.14 | yes | Release |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | 3.30 | 3.29 | 2.95 | - | 0.24 | 0.24 | 0.04 | 33 | 0.07 | yes | with a negated left operand |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | 0.52 | 0.52 | 0.10 | - | 0.16 | 0.16 | 0.02 | 32 | 0.31 | yes | recursion through the past: reachability along A |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | 0.57 | 0.57 | 0.15 | - | 0.15 | 0.15 | 0.01 | 32 | 0.26 | yes | with a bounded step |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | 1.82 | 1.79 | 1.37 | - | 0.30 | 0.30 | 0.16 | 33 | 0.17 | yes | through a window |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.79 | 0.79 | 0.38 | - | 0.25 | 0.25 | 0.13 | 33 | 0.32 | yes | a state kept until B resets it |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | timeout | - | - | - | 1.72 | 1.72 | 1.68 | 45 | - | yes | a binary state; on a short log, its cost grows faster than the log |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | 0.73 | 0.73 | 0.33 | - | 0.20 | 0.20 | 0.09 | 32 | 0.28 | yes | unguarded past Always |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | 0.44 | 0.44 | 0.07 | - | 0.07 | 0.07 | -0.00 | 31 | 0.16 | yes | over a wider window |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | 2.66 | 2.65 | 2.25 | - | 0.19 | 0.19 | 0.07 | 33 | 0.07 | yes | unguarded future Always |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | unmonitorable | - | - | - | 0.26 | 0.26 | 0.12 | 32 | - | yes | an equivalence |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | 0.51 | 0.50 | 0.10 | - | 0.14 | 0.14 | 0.02 | 32 | 0.28 | yes | the rewriter's freeze into a trigger |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | 0.86 | 0.86 | 0.46 | - | 0.16 | 0.16 | 0.04 | 32 | 0.19 | yes | and into a release |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 1.35 | 1.35 | 1.29 | - | 0.15 | 0.15 | 0.12 | 35 | 0.11 | yes | unary guard, bounded window of about 2000 A tuples |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | timeout | - | - | - | 0.10 | 0.10 | 0.07 | 46 | - | yes | unary guard, unbounded window |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | timeout | - | - | - | 0.13 | 0.13 | 0.09 | 48 | - | yes | the guard shares the window's second column |
| probe-once-eq | miss | `A(x,y) AND ONCE A(x,y)` | 0.80 | 0.80 | 0.73 | - | 0.10 | 0.10 | 0.07 | 43 | 0.12 | yes | control: the guard binds all of the window's columns |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | timeout | - | - | - | 0.14 | 0.14 | 0.10 | 49 | - | yes | unary guard, unbounded SINCE |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.93 | 0.93 | 0.86 | - | 0.19 | 0.19 | 0.16 | 36 | 0.20 | yes | unary guard, bounded future window |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | timeout | - | - | - | 0.10 | 0.10 | 0.07 | 46 | - | yes | the window bound by LET |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.02 | 33 | - | yes | linear transitive closure, a chain of 100 edges: 100 rounds, 5050 pairs |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.05 | 0.05 | 0.05 | 39 | - | yes | 200 edges |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.25 | 0.25 | 0.25 | 79 | - | yes | 400 edges, 80200 pairs |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.03 | 0.03 | 0.03 | 35 | - | yes | a random graph, 300 edges over 200 nodes |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.17 | 0.17 | 0.16 | 58 | - | yes | the left-recursive mirror, also linear |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.03 | 0.03 | 0.02 | 34 | - | yes | on the random graph |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.01 | 33 | - | yes | the closure by squaring, which the preparation evaluates as the linear closure |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.03 | 0.03 | 0.03 | 35 | - | yes | on the random graph |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.22 | 0.22 | 0.22 | 78 | - | yes | 400 edges |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.02 | 33 | - | yes | both orders swapped |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.82 | 0.82 | 0.73 | 124 | - | yes | a chain of 100 edges beside 100 000 disjoint ones: the linear closure's 100 rounds each scan the large base relation |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | unmonitorable | - | - | - | 1.47 | 1.47 | 1.46 | 224 | - | yes | control: not a composition, stays naive |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | unmonitorable | - | - | - | 1.02 | 1.02 | 1.02 | 264 | - | yes | control: three factors, stays naive |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | - | - | - | 0.26 | 0.26 | 0.25 | 75 | - | yes | a constant query: the whole closure is computed, then filtered |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | - | - | - | 0.03 | 0.03 | 0.02 | 34 | - | yes | on the random graph |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.01 | 0.01 | 0.00 | 24 | - | yes | control: 3 edges per time point, the closure of each time point's own edges |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | unmonitorable | - | - | - | 0.51 | 0.51 | 0.50 | 49 | - | yes | reachability over all edges so far (600 by the end, over 600 nodes), recomputed at every time point |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | unmonitorable | - | - | - | 0.46 | 0.46 | 0.45 | 46 | - | yes | the same by squaring |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.01 | 33 | - | yes | single-source reachability on a chain of 4000 edges: 4000 rounds, each a one-tuple delta against the edge relation |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.01 | 34 | - | yes | the mirror: the edge relation is the first operand of the join |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | unmonitorable | - | - | - | 0.16 | 0.16 | 0.15 | 34 | - | yes | single-source reachability over a chain that grows by one edge per time point: the window is joined in every round |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | unmonitorable | - | - | - | 0.15 | 0.15 | 0.14 | 34 | - | yes | the same with the window bound by an outer LET |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | timeout | - | - | - | 0.94 | 0.94 | 0.81 | 34 | - | yes | the filter runs on each new A table, not on the window at every time point |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | timeout | - | - | - | 0.94 | 0.94 | 0.81 | 34 | - | yes | control: the comparison written inside by hand |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | timeout | - | - | - | 0.39 | 0.39 | 0.19 | 34 | - | yes | in a multiway conjunction |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 1.85 | 1.85 | 1.42 | - | 0.23 | 0.22 | 0.09 | 33 | 0.12 | yes | a unary left operand, a constant bound |
| cstr-until20 | base | `(C(x) UNTIL[0,20] A(x,y)) AND y < x` | 1.07 | 1.07 | 0.64 | - | 0.19 | 0.19 | 0.05 | 33 | 0.18 | yes | the future: filtered before it enters the Until's tables |
| cstr-burst-u5 | burst | `(A(x,y) UNTIL[0,5] B(x,y)) AND x < y` | 1.19 | 1.19 | 0.79 | - | 0.27 | 0.27 | 0.07 | 37 | 0.23 | yes | Until over many time points per timestamp |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | timeout | - | - | - | 0.12 | 0.12 | -0.00 | 32 | - | yes | the constant instantiates A: the window holds only A(5,y) |
| ceq-once50-in | base | `ONCE[0,50] (A(x,y) AND x = 5)` | 0.46 | 0.46 | 0.08 | - | 0.13 | 0.13 | 0.00 | 32 | 0.29 | yes | control: the equality written inside by hand |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 1.86 | 1.86 | 1.48 | - | 0.08 | 0.08 | -0.00 | 31 | 0.04 | yes | two equalities instantiate one predicate |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 1.96 | 1.96 | 1.54 | - | 0.15 | 0.15 | 0.01 | 32 | 0.08 | yes | into the right operand of a Since |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 2.00 | 2.00 | 1.61 | - | 0.12 | 0.12 | -0.01 | 32 | 0.06 | yes | the future: instantiated before it enters the window |
| ceq-join | base | `A(x,y) AND B(y,z) AND x = 5` | 0.50 | 0.50 | 0.15 | - | 0.15 | 0.15 | -0.05 | 32 | 0.30 | yes | in a multiway conjunction, into the predicate binding x |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | timeout | - | - | - | 0.15 | 0.15 | 0.02 | 31 | - | yes | an equality of two variables filters like x < y |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.06 | 0.06 | 0.05 | 40 | - | yes | the window itself: 10 of its 10000 tuples change per time point, 2 events probe it |
| state-flat-f | fast | `(ONCE[0,4] A(x,y)) AND B(y,z)` | 2.87 | 2.86 | 2.66 | - | 0.44 | 0.44 | 0.34 | 37 | 0.15 | yes | a fifth of 1500 tuples changes, 300 events probe |
| state-flat-m | mid | `(ONCE[0,39] A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.30 | 0.30 | 0.26 | 39 | - | yes | in between: 100 of 4000 tuples change, 5 events probe |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.08 | 0.08 | 0.06 | 44 | - | yes | a LET whose two uses probe different columns |
| state-fraud-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 4.40 | 4.40 | 4.19 | - | 0.51 | 0.51 | 0.41 | 38 | 0.12 | yes | the same, changing fast |
| state-fraud-m | mid | `LET r(x,y) = ONCE[0,39] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.44 | 0.44 | 0.40 | 39 | - | yes | the same, in between |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.10 | 0.10 | 0.09 | 48 | - | yes | a future window |
| state-since | slow | `((NOT C(x)) SINCE[0,1000] A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.09 | 0.09 | 0.07 | 45 | - | yes | a window with removals by the left operand |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | timeout | - | - | - | 0.07 | 0.07 | 0.05 | 40 | - | yes | a union of the window with a few events |
| state-or-f | fast | `((ONCE[0,4] A(x,y)) OR A(y,x)) AND B(y,z)` | 3.42 | 3.42 | 3.22 | - | 0.42 | 0.42 | 0.32 | 38 | 0.12 | yes | the same, changing fast |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.05 | 0.05 | 0.03 | 40 | - | yes | the window of the previous time point |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | timeout | - | - | - | 0.07 | 0.07 | 0.05 | 41 | - | yes | a comparison between the LET and the join |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | timeout | - | - | - | 0.07 | 0.07 | 0.06 | 41 | - | yes | a LET that permutes the window's columns |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | timeout | - | - | - | 0.12 | 0.12 | 0.11 | 41 | - | yes | a use that permutes the LET's parameters: the bound variable is the first column |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | 4.49 | 4.49 | 4.29 | - | 0.52 | 0.51 | 0.42 | 38 | 0.11 | yes | the same, changing fast |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | timeout | - | - | - | 0.11 | 0.11 | 0.10 | 41 | - | yes | uses in both orders |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.07 | 0.07 | 0.05 | 41 | - | yes | an anti-join that removes few tuples, in the LET's body |
| state-neg-f | fast | `LET r(x,y) = (ONCE[0,4] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.50 | 0.50 | 0.41 | 37 | - | yes | the same, changing fast |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.08 | 0.08 | 0.06 | 43 | - | yes | an anti-join with a small window |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | timeout | - | - | - | 0.07 | 0.07 | 0.05 | 39 | - | yes | the anti-join in the same conjunction as the join |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.48 | 0.48 | 0.46 | 46 | - | yes | nested joins: two large windows in the LET's body |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | timeout | - | - | - | 0.65 | 0.65 | 0.63 | 39 | - | yes | two large windows joined: both sides are the result's size |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | timeout | - | - | - | 0.67 | 0.67 | 0.61 | 40 | - | yes | the same, changing fast |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | timeout | - | - | - | 0.14 | 0.14 | 0.12 | 44 | - | yes | two large windows and a few events |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | timeout | - | - | - | 0.40 | 0.38 | 0.36 | 41 | - | yes | a triangle over windows: the closing step probes two of them |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.08 | 0.08 | 0.06 | 40 | - | yes | a state kept by a recursive definition |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | timeout | - | - | - | 0.21 | 0.21 | 0.17 | 54 | - | yes | the same with 100 insertions per time point |
| state-alt | alt | `(ONCE[0,49] A(x,y)) AND B(y,z)` | timeout | - | - | - | 1.01 | 1.00 | 0.94 | 49 | - | yes | 400 tuples enter at every second time point, none at the others |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.39 | 0.39 | 0.32 | 49 | - | yes | the same with two uses and no event that probes them: an index is a pure loss |
| state-jitter | jitter | `LET r(x,y) = ONCE[0,33] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.36 | 0.36 | 0.31 | 34 | - | yes | the change varies around the rate at which an index pays |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.62 | 0.62 | 0.45 | 116 | - | yes | 300 tuples per time point that are nearly all in the window already |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | timeout | - | - | - | 0.57 | 0.57 | 0.39 | 112 | - | yes | the same, selected by an event |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | timeout | - | - | - | 0.14 | 0.14 | 0.12 | 42 | - | yes | the first column of a window: 10 of 3000 tuples change |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | timeout | - | - | - | 0.13 | 0.13 | 0.11 | 42 | - | yes | the same, negated |
| state-notex-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 4.33 | 4.33 | 4.12 | - | 0.66 | 0.66 | 0.56 | 38 | 0.15 | yes | the same, changing fast |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | timeout | - | - | - | 0.14 | 0.13 | 0.11 | 42 | - | yes | the first column of the tuples that satisfy a comparison: a derived table of a derived table |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | timeout | - | - | - | 0.11 | 0.11 | 0.09 | 42 | - | yes | an assignment between the LET and the join |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.12 | 0.12 | 0.10 | 46 | - | yes | the union of two large windows, which the joins only look into |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.14 | 0.14 | 0.12 | 47 | - | yes | the same for the anti-join of two large windows |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.12 | 0.12 | 0.10 | 43 | - | yes | nested LETs with unions of large selections |
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | timeout | - | - | - | 0.17 | 0.17 | 0.15 | 40 | - | yes | the union of two windows that an aggregation reads as a whole and a join looks into |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | - | - | - | 0.11 | 0.11 | 0.09 | 46 | - | yes | derived tables and no event that probes them |
| agg-cntlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- CNT y; x q(x,y)) AND B(x,z)` | timeout | - | - | - | 0.18 | 0.18 | 0.17 | 52 | - | yes | a window with a name, so that the aggregation is not part of it: 10 of its 10000 tuples change per time point, 2 events look the groups up |
| agg-cntonce | slow | `(r <- CNT y; x ONCE[0,1000] A(x,y)) AND B(x,z)` | timeout | - | - | - | 3.61 | 3.60 | 3.58 | 59 | - | yes | the same window without a name: the aggregation is computed with the window |
| agg-cntand | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | timeout | - | - | - | 0.30 | 0.30 | 0.28 | 50 | - | yes | an anti-join that removes few tuples |
| agg-antimany | slow | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT (EXISTS x. ONCE[0,300] A(x,y)))) AND B(x,z)` | timeout | - | - | - | 0.40 | 0.39 | 0.38 | 54 | - | yes | an anti-join that removes many tuples |
| agg-cntor | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND B(x,z)` | timeout | - | - | - | 0.10 | 0.10 | 0.08 | 39 | - | yes | a union of two windows |
| agg-medlet | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN (r <- MED y; x q(x,y)) AND B(x,z)` | timeout | - | - | - | 0.20 | 0.20 | 0.18 | 56 | - | yes | an aggregation that needs the sorted values |
| agg-three | slow | `LET q(x,y) = ONCE[0,1000] A(x,y) IN ((r <- SUM y; x q(x,y)) AND B(x,z)) OR ((r <- CNT y; x q(x,y)) AND B(x,z)) OR ((r <- MAX y; x q(x,y)) AND B(x,z))` | timeout | - | - | - | 0.41 | 0.39 | 0.37 | 66 | - | yes | three aggregations of one window |
| agg-few | fewb | `(r <- CNT y; x ((ONCE[0,1000] A(x,y)) AND NOT ONCE[0,100] B(x,y))) AND B(x,z)` | timeout | - | - | - | 0.23 | 0.23 | 0.21 | 41 | - | yes | few big groups: a look-up in the anti-join would read a quarter of the window |
| agg-few-many | fewb | `(r <- CNT y; x ((ONCE[0,500] A(x,y)) AND NOT ONCE[0,500] C(y))) AND ONCE[0,50] B(x,z)` | timeout | - | - | - | 0.24 | 0.24 | 0.22 | 43 | - | yes | the same with 100 tuples that look the groups up |
| agg-few-big | fewb | `(r <- CNT y; x ((ONCE[0,500] A(x,y)) AND NOT ONCE[0,500] A(y,x))) AND ONCE[0,50] B(x,z)` | timeout | - | - | - | 1.40 | 1.38 | 1.36 | 45 | - | yes | the same where the anti-join has a large right operand |
| agg-big | slow | `(r <- CNT y; x ((ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)))) AND ONCE[0,300] A(x,z)` | timeout | - | - | - | 4.09 | 4.08 | 4.07 | 50 | - | yes | a large table that looks up nearly every group: the aggregation is computed as a whole |
| agg-uses | fewb | `LET q(x,r) = (r <- MAX y; x ((ONCE[0,300] A(x,y)) OR (ONCE[0,300] B(x,y)))) IN (EXISTS z. q(x,r) AND A(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,5] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,6] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,7] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,8] B(x,z)) OR (EXISTS z. q(x,r) AND ONCE[0,9] B(x,z))` | timeout | - | - | - | 0.90 | 0.89 | 0.87 | 40 | - | yes | six uses that look up all of the few groups: computed once |
| agg-tests | slow | `LET q(x,r) = (r <- MAX y; x ((ONCE[0,100] A(x,y)) OR (ONCE[0,100] B(x,y)))) IN (A(x,r) AND NOT q(x,r)) OR (B(x,r) AND NOT q(x,r)) OR (A(r,x) AND NOT q(x,r)) OR (B(r,x) AND NOT q(x,r)) OR ((ONCE[0,3] A(r,x)) AND NOT q(x,r)) OR ((ONCE[0,4] A(r,x)) AND NOT q(x,r))` | timeout | - | - | - | 1.03 | 1.01 | 0.99 | 38 | - | yes | six uses that test for tuples with all columns: computed once |
| agg-avguses | slow | `LET q(x,y) = ONCE[0,100] (EXISTS u. A(x,u) AND y = i2f(u)) IN LET s(r,x) = (r <- AVG y; x q(x,y)) IN ((s(r,x) AND B(x,z)) OR (s(r,z) AND B(x,z))) OR (s(r,x) AND C(x) AND z = x)` | timeout | - | - | - | 2.18 | 2.18 | 2.17 | 40 | - | yes | floats, whose average is computed anew for each group that changes |
| agg-fastlet | fast | `LET r(x,y) = ONCE[0,2] A(x,y) IN c <- MAX y; x r(x,y)` | 3.45 | 3.45 | 3.23 | - | 0.49 | 0.49 | 0.43 | 36 | 0.14 | yes | a named window that exchanges its tuples in three time points: the aggregation is not kept |
| agg-fastor | fast | `c <- MAX y; x ((ONCE[0,10] A(x,y)) OR (ONCE[0,10] B(x,y)))` | timeout | - | - | - | 3.54 | 3.54 | 3.44 | 56 | - | yes | a union of two such windows of eleven time points, read as a whole |
