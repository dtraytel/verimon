# Performance suite: monpoly-verified vs verimon

399 formulas, 38 families; 3 repetitions (best of), timeout 5 s per run, 2 workers.

## Floors and net times

A formula's floor is the CPU time of a formula that reads the same log and the events of the same predicates and outputs nothing; net = CPU time - floor is what its operators cost (net times below 0.05 s are mostly noise).

| floor | formula | monpoly-verified CPU s | verimon CPU s | formulas |
|---|---|---|---|---|
| floor~altidle~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.090 | 0.058 | 1 |
| floor~altidle~none | `FALSE` | 0.105 | 0.022 | 0 |
| floor~alt~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.097 | 0.067 | 1 |
| floor~alt~none | `FALSE` | 0.099 | 0.020 | 0 |
| floor~base~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.414 | 0.149 | 60 |
| floor~base~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.417 | 0.232 | 79 |
| floor~base~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.433 | 0.240 | 35 |
| floor~base~A+B+C+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.415 | 0.271 | 1 |
| floor~base~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.382 | 0.247 | 6 |
| floor~base~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.393 | 0.163 | 26 |
| floor~base~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.408 | 0.169 | 3 |
| floor~base~B | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.443 | 0.149 | 1 |
| floor~base~B+C | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.392 | 0.137 | 10 |
| floor~base~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.384 | 0.093 | 12 |
| floor~base~D | `(EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.328 | 0.099 | 10 |
| floor~base~none | `FALSE` | 0.413 | 0.085 | 0 |
| floor~burst~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.492 | 0.224 | 11 |
| floor~burst~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.391 | 0.246 | 2 |
| floor~burst~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.515 | 0.146 | 1 |
| floor~burst~none | `FALSE` | 0.329 | 0.088 | 0 |
| floor~chain100~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.007 | 5 |
| floor~chain100~none | `FALSE` | 0.002 | 0.005 | 0 |
| floor~chain200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.007 | 1 |
| floor~chain200~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~chain4000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.008 | 0.012 | 2 |
| floor~chain4000~none | `FALSE` | 0.007 | 0.007 | 0 |
| floor~chain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.007 | 4 |
| floor~chain400~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~dom1000~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.329 | 0.145 | 1 |
| floor~dom1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.415 | 0.203 | 3 |
| floor~dom1000~none | `FALSE` | 0.379 | 0.076 | 0 |
| floor~dom50~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.359 | 0.129 | 3 |
| floor~dom50~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.414 | 0.213 | 5 |
| floor~dom50~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.366 | 0.084 | 1 |
| floor~dom50~none | `FALSE` | 0.328 | 0.061 | 0 |
| floor~fast~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.212 | 0.067 | 1 |
| floor~fast~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.242 | 0.137 | 5 |
| floor~fast~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.213 | 0.127 | 1 |
| floor~fast~none | `FALSE` | 0.204 | 0.039 | 0 |
| floor~gchain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.007 | 2 |
| floor~gchain400~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~grow~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.008 | 3 |
| floor~grow~none | `FALSE` | 0.004 | 0.007 | 0 |
| floor~iso100k~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.145 | 0.114 | 1 |
| floor~iso100k~none | `FALSE` | 0.132 | 0.021 | 0 |
| floor~jitter~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.069 | 0.050 | 1 |
| floor~jitter~none | `FALSE` | 0.059 | 0.019 | 0 |
| floor~long~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.445 | 0.192 | 3 |
| floor~long~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.417 | 0.255 | 6 |
| floor~long~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.424 | 0.224 | 1 |
| floor~long~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.339 | 0.136 | 2 |
| floor~long~none | `FALSE` | 0.415 | 0.111 | 0 |
| floor~mid~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.055 | 0.034 | 2 |
| floor~mid~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.044 | 0.032 | 1 |
| floor~mid~none | `FALSE` | 0.043 | 0.016 | 0 |
| floor~miss~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.057 | 0.028 | 1 |
| floor~miss~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.058 | 0.038 | 1 |
| floor~miss~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.075 | 0.048 | 1 |
| floor~miss~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.073 | 0.035 | 4 |
| floor~miss~none | `FALSE` | 0.056 | 0.021 | 0 |
| floor~rand200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.007 | 4 |
| floor~rand200~none | `FALSE` | 0.003 | 0.006 | 0 |
| floor~rate10~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.099 | 0.042 | 1 |
| floor~rate10~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.096 | 0.068 | 2 |
| floor~rate10~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.102 | 0.080 | 1 |
| floor~rate10~none | `FALSE` | 0.092 | 0.030 | 0 |
| floor~rate20~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.194 | 0.114 | 4 |
| floor~rate20~none | `FALSE` | 0.190 | 0.048 | 0 |
| floor~rate80~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.723 | 0.250 | 1 |
| floor~rate80~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.844 | 0.433 | 2 |
| floor~rate80~none | `FALSE` | 0.687 | 0.142 | 0 |
| floor~satur~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.333 | 0.209 | 1 |
| floor~satur~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.364 | 0.207 | 1 |
| floor~satur~none | `FALSE` | 0.356 | 0.056 | 0 |
| floor~skew2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.044 | 0.027 | 1 |
| floor~skew2000~none | `FALSE` | 0.043 | 0.011 | 0 |
| floor~slow~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.014 | 0.017 | 1 |
| floor~slow~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.014 | 0.017 | 19 |
| floor~slow~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.018 | 0.020 | 6 |
| floor~slow~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.014 | 0.017 | 1 |
| floor~slow~none | `FALSE` | 0.014 | 0.012 | 0 |
| floor~tp1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.070 | 0.039 | 1 |
| floor~tp1000~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.071 | 0.049 | 1 |
| floor~tp1000~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.069 | 0.036 | 2 |
| floor~tp1000~none | `FALSE` | 0.074 | 0.019 | 0 |
| floor~tp250~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.021 | 0.020 | 2 |
| floor~tp250~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.017 | 0.014 | 4 |
| floor~tp250~none | `FALSE` | 0.020 | 0.011 | 0 |
| floor~tp500~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.032 | 0.024 | 1 |
| floor~tp500~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.033 | 0.029 | 3 |
| floor~tp500~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.037 | 0.020 | 18 |
| floor~tp500~none | `FALSE` | 0.035 | 0.013 | 0 |
| floor~uni2000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.041 | 0.027 | 2 |
| floor~uni2000~none | `FALSE` | 0.043 | 0.012 | 0 |

monpoly-verified: the floor is a median 28% of a formula's CPU time; more than half on 60 of 218 formulas, more than 80% on 20; the net time is at least 0.05 s on 210.

verimon: the floor is a median 50% of a formula's CPU time; more than half on 197 of 398 formulas, more than 80% on 83; the net time is at least 0.05 s on 292.

verimon/monpoly-verified: geometric mean of the net CPU times 0.12 over the 145 formulas with a net time of at least 0.05 s for both (median 0.13); of the floors, 0.56.

## verimon against monpoly-verified

| | monpoly-verified | verimon |
|---|---|---|
| ok | 218 | 398 |
| timeout | 151 | 1 |
| refused | 0 | 0 |
| unmonitorable | 30 | 0 |
| error | 0 | 0 |

Over the 218 formulas both finish: geometric mean of verimon/monpoly-verified = **0.19**, median 0.21, 218 where verimon is faster, 0 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/monpoly-verified = **0.19**, median 0.21.
Peak RSS: n/a (only VeriMon reports its peak RSS, and only on Linux).

Verdict disagreements: match-pcnt

### By family

| family | n | both ok | geomean verimon/monpoly-verified | min | max | CPU | RSS | monpoly-verified timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 8 | 0.30 | 0.17 | 0.55 | 0.30 | - | 1 | 0 | 0 |
| join_scale | 5 | 5 | 0.19 | 0.10 | 0.33 | 0.19 | - | 0 | 0 | 0 |
| cyclic | 8 | 3 | 0.20 | 0.11 | 0.61 | 0.20 | - | 5 | 0 | 0 |
| andnot | 8 | 8 | 0.15 | 0.11 | 0.20 | 0.15 | - | 0 | 0 | 0 |
| rel | 8 | 8 | 0.30 | 0.17 | 0.39 | 0.30 | - | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.38 | 0.25 | 0.56 | 0.38 | - | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.36 | 0.11 | 0.64 | 0.36 | - | 0 | 0 | 0 |
| once | 16 | 6 | 0.18 | 0.10 | 0.22 | 0.18 | - | 10 | 0 | 0 |
| once_exists | 5 | 2 | 0.11 | 0.11 | 0.12 | 0.11 | - | 3 | 0 | 0 |
| once_scale | 4 | 3 | 0.18 | 0.13 | 0.26 | 0.18 | - | 1 | 0 | 0 |
| since | 13 | 10 | 0.20 | 0.15 | 0.31 | 0.20 | - | 3 | 0 | 0 |
| eventually | 8 | 5 | 0.19 | 0.16 | 0.25 | 0.19 | - | 3 | 0 | 0 |
| until | 6 | 6 | 0.29 | 0.23 | 0.35 | 0.29 | - | 0 | 0 | 0 |
| burst | 9 | 6 | 0.31 | 0.20 | 0.38 | 0.31 | - | 3 | 0 | 0 |
| nested | 11 | 4 | 0.14 | 0.11 | 0.23 | 0.14 | - | 7 | 0 | 0 |
| agg | 8 | 8 | 0.25 | 0.18 | 0.34 | 0.25 | - | 0 | 0 | 0 |
| agg_once | 22 | 10 | 0.16 | 0.12 | 0.21 | 0.16 | - | 12 | 0 | 0 |
| agg_fut | 5 | 2 | 0.17 | 0.17 | 0.18 | 0.17 | - | 3 | 0 | 0 |
| let | 4 | 4 | 0.20 | 0.10 | 0.31 | 0.20 | - | 0 | 0 | 0 |
| wide | 8 | 8 | 0.13 | 0.08 | 0.24 | 0.13 | - | 0 | 0 | 0 |
| long | 12 | 6 | 0.22 | 0.18 | 0.26 | 0.22 | - | 6 | 0 | 0 |
| policy | 10 | 3 | 0.20 | 0.15 | 0.27 | 0.20 | - | 7 | 0 | 0 |
| match | 11 | 11 | 0.25 | 0.12 | 0.53 | 0.25 | - | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.35 | 0.31 | 0.40 | 0.35 | - | 0 | 0 | 0 |
| andrelease | 8 | 0 | - | - | - | - | - | 6 | 0 | 0 |
| frz | 30 | 11 | 0.02 | 0.01 | 0.04 | 0.02 | - | 19 | 0 | 0 |
| frz_rw | 11 | 8 | 0.11 | 0.06 | 0.25 | 0.11 | - | 1 | 0 | 0 |
| restrict | 9 | 3 | 0.30 | 0.23 | 0.35 | 0.30 | - | 4 | 0 | 0 |
| past_inf | 5 | 3 | 0.28 | 0.15 | 0.54 | 0.28 | - | 2 | 0 | 0 |
| derived | 6 | 5 | 0.26 | 0.12 | 0.54 | 0.26 | - | 1 | 0 | 0 |
| terms | 10 | 10 | 0.26 | 0.06 | 0.43 | 0.26 | - | 0 | 0 | 0 |
| agg_more | 10 | 4 | 0.28 | 0.18 | 0.40 | 0.28 | - | 6 | 0 | 0 |
| vm_only | 16 | 14 | 0.23 | 0.08 | 0.44 | 0.23 | - | 1 | 0 | 0 |
| probe | 7 | 3 | 0.17 | 0.16 | 0.19 | 0.17 | - | 4 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 3 | 0.21 | 0.16 | 0.27 | 0.21 | - | 3 | 0 | 0 |
| ceq | 7 | 5 | 0.12 | 0.05 | 0.43 | 0.12 | - | 2 | 0 | 0 |
| state | 42 | 4 | 0.14 | 0.12 | 0.17 | 0.14 | - | 38 | 1 | 0 |

### Where verimon is slowest relative to monpoly-verified

| name | log | formula | monpoly-verified s | verimon s | ratio |
|---|---|---|---|---|---|
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.39 | 0.25 | 0.64 |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.50 | 0.31 | 0.62 |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.09 | 0.05 | 0.61 |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.41 | 0.25 | 0.60 |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.57 | 0.32 | 0.56 |
| join-both | base | `A(x,y) AND B(x,y)` | 0.41 | 0.23 | 0.55 |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.39 | 0.21 | 0.55 |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.46 | 0.25 | 0.54 |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.45 | 0.24 | 0.54 |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.41 | 0.22 | 0.53 |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.47 | 0.25 | 0.53 |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.57 | 0.29 | 0.51 |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.55 | 0.26 | 0.48 |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.69 | 0.30 | 0.44 |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | 0.63 | 0.28 | 0.44 |

### Where verimon is fastest relative to monpoly-verified

| name | log | formula | monpoly-verified s | verimon s | ratio |
|---|---|---|---|---|---|
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 3.56 | 0.02 | 0.01 |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 2.76 | 0.02 | 0.01 |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 2.76 | 0.02 | 0.01 |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 3.72 | 0.04 | 0.01 |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 4.29 | 0.05 | 0.01 |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 4.23 | 0.05 | 0.01 |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 4.28 | 0.08 | 0.02 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.72 | 0.02 | 0.02 |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 4.50 | 0.13 | 0.03 |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 1.13 | 0.04 | 0.04 |

### Timeouts, refusals and errors

| name | log | formula | monpoly-verified | verimon |
|---|---|---|---|---|
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | timeout | 0.33 s |
| tri-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,x)` | timeout | 0.37 s |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | timeout | 0.14 s |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | timeout | 0.25 s |
| cyc4-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,x)` | timeout | 0.60 s |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | timeout | 0.44 s |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | timeout | 0.78 s |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | timeout | 1.74 s |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | timeout | 1.47 s |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | timeout | 0.69 s |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | timeout | 1.49 s |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | timeout | 0.69 s |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | timeout | 0.76 s |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | timeout | 1.21 s |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | timeout | 0.94 s |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | timeout | 0.77 s |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | timeout | 0.37 s |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | timeout | 0.35 s |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | timeout | 0.34 s |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | timeout | 1.52 s |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | timeout | 0.79 s |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | timeout | 0.67 s |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | timeout | 0.98 s |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | timeout | 1.72 s |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | timeout | 1.84 s |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | timeout | 0.33 s |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | timeout | 1.04 s |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | timeout | 1.50 s |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | timeout | 1.18 s |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | timeout | 1.07 s |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | timeout | 1.88 s |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | timeout | 0.31 s |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | timeout | 1.06 s |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | timeout | 1.07 s |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | timeout | 0.97 s |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | timeout | 1.30 s |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | timeout | 0.89 s |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | timeout | 1.29 s |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | timeout | 0.92 s |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | timeout | 1.27 s |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | timeout | 1.06 s |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | timeout | 1.01 s |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | timeout | 0.94 s |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | timeout | 1.41 s |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | timeout | 1.11 s |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | timeout | 1.72 s |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | timeout | 1.24 s |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | timeout | 1.41 s |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | timeout | 0.82 s |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | timeout | 0.57 s |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | timeout | 0.89 s |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | timeout | 1.48 s |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | timeout | 1.52 s |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | timeout | 0.73 s |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | timeout | 1.35 s |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | timeout | 1.76 s |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | timeout | 2.14 s |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | timeout | 1.06 s |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | timeout | 0.54 s |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | timeout | 0.56 s |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | timeout | 0.57 s |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | timeout | 0.39 s |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | timeout | 1.08 s |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | timeout | 1.30 s |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.23 s |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.33 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.37 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.54 s |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | timeout | 0.39 s |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.31 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | unmonitorable | 0.68 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.84 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.24 s |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | timeout | 0.13 s |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | timeout | 0.04 s |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | timeout | 0.05 s |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | timeout | 0.03 s |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | timeout | 0.08 s |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | timeout | 0.14 s |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | timeout | 0.14 s |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | timeout | 0.08 s |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | timeout | 0.16 s |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | timeout | 0.03 s |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | timeout | 0.05 s |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | timeout | 0.04 s |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | timeout | 0.04 s |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | timeout | 0.03 s |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | timeout | 0.07 s |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | timeout | 0.04 s |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | timeout | 0.11 s |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | timeout | 0.04 s |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | timeout | 0.48 s |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | timeout | 0.27 s |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | unmonitorable | 0.35 s |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | unmonitorable | 0.37 s |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | unmonitorable | 0.35 s |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | unmonitorable | 0.37 s |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | timeout | 0.20 s |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | timeout | 0.22 s |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | timeout | 0.23 s |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | timeout | 0.23 s |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | timeout | 1.04 s |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | timeout | 0.98 s |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | timeout | 0.53 s |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | timeout | 1.34 s |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | timeout | 1.86 s |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | timeout | 1.46 s |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | timeout | 1.09 s |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | timeout | 0.70 s |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | timeout | 0.30 s |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | timeout | 2.15 s |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | unmonitorable | 0.29 s |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | timeout | 0.15 s |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | timeout | 0.19 s |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | timeout | 0.19 s |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | timeout | 0.16 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.07 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.30 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.03 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.23 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.03 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.31 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | unmonitorable | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | 0.81 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | unmonitorable | 1.99 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | unmonitorable | 1.33 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | 0.30 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | 0.04 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | unmonitorable | 0.48 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | unmonitorable | 0.59 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | unmonitorable | 0.03 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | unmonitorable | 0.02 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | unmonitorable | 0.19 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | unmonitorable | 0.18 s |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | timeout | 1.01 s |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | timeout | 1.03 s |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | timeout | 0.45 s |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | timeout | 0.15 s |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | timeout | 0.17 s |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | timeout | 0.09 s |
| state-flat-m | mid | `(ONCE[0,39] A(x,y)) AND B(y,z)` | timeout | 0.43 s |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.13 s |
| state-fraud-m | mid | `LET r(x,y) = ONCE[0,39] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.52 s |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | timeout | 0.13 s |
| state-since | slow | `((NOT C(x)) SINCE[0,1000] A(x,y)) AND B(y,z)` | timeout | 0.14 s |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | timeout | 0.10 s |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | timeout | 0.10 s |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | timeout | 0.10 s |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | timeout | 0.10 s |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | timeout | 0.17 s |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | timeout | 0.67 s |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | timeout | 0.18 s |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | timeout | 0.11 s |
| state-neg-f | fast | `LET r(x,y) = (ONCE[0,4] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | timeout | 0.54 s |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | timeout | 0.13 s |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | timeout | 0.09 s |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | timeout | 0.77 s |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | timeout | 0.89 s |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | timeout | 0.89 s |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | timeout | 0.22 s |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | timeout | 0.61 s |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | timeout | 0.09 s |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | timeout | 0.30 s |
| state-alt | alt | `(ONCE[0,49] A(x,y)) AND B(y,z)` | timeout | 1.00 s |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.54 s |
| state-jitter | jitter | `LET r(x,y) = ONCE[0,33] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.42 s |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | timeout | 0.87 s |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | timeout | 0.80 s |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | timeout | 0.16 s |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | timeout | 0.16 s |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | timeout | 0.16 s |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | timeout | 0.16 s |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | 0.17 s |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | timeout | 0.16 s |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | timeout | 0.16 s |
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | timeout | timeout |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | 0.14 s |

## All formulas

Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.

| name | log | formula | monpoly-verified s | monpoly-verified CPU s | monpoly-verified net s | monpoly-verified MB | verimon s | verimon CPU s | verimon net s | verimon MB | ratio | agree | why |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| join-both | base | `A(x,y) AND B(x,y)` | 0.41 | 0.41 | -0.01 | - | 0.23 | 0.23 | -0.01 | 22 | 0.55 | yes | equi-join on both columns: a set intersection |
| join-one | base | `A(x,y) AND B(y,z)` | 1.39 | 1.39 | 0.97 | - | 0.24 | 0.24 | 0.01 | 22 | 0.17 | yes | one shared column, the common case |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.55 | 0.55 | 0.13 | - | 0.26 | 0.26 | 0.03 | 22 | 0.48 | yes | both columns shared, permuted: the index must reorder |
| join-first | base | `A(x,y) AND B(z,x)` | 1.62 | 1.62 | 1.20 | - | 0.32 | 0.32 | 0.09 | 22 | 0.20 | yes | shared column in different positions |
| join-chain3 | base | `A(x,y) AND B(y,z) AND C(z)` | 0.79 | 0.79 | 0.35 | - | 0.22 | 0.22 | -0.02 | 22 | 0.27 | yes | a chain closed by a unary filter |
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | timeout | - | - | - | 0.33 | 0.33 | 0.10 | 22 | - | yes | four-way chain: the multi-way join |
| join-ternary | base | `A(x,y) AND D(y,z,w)` | 0.92 | 0.92 | 0.51 | - | 0.19 | 0.19 | 0.02 | 22 | 0.21 | yes | binary with ternary |
| join-self3 | base | `D(x,y,z) AND D(z,y,x)` | 0.45 | 0.45 | 0.12 | - | 0.10 | 0.10 | -0.00 | 21 | 0.22 | yes | ternary self-join, all columns permuted |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.39 | 0.38 | -0.05 | - | 0.21 | 0.21 | -0.03 | 22 | 0.55 | yes | intersection with unary filters on both columns |
| join-rate10 | rate10 | `A(x,y) AND B(y,z)` | 0.24 | 0.24 | 0.15 | - | 0.08 | 0.08 | 0.01 | 21 | 0.33 | yes | 10 events per predicate per time point |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 1.55 | 1.54 | 1.13 | - | 0.29 | 0.29 | 0.05 | 22 | 0.18 | yes | 40 (the base log) |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 4.14 | 4.13 | 3.29 | - | 0.64 | 0.63 | 0.20 | 22 | 0.15 | yes | 80: result size grows with the square of the rate |
| join-dom50 | dom50 | `A(x,y) AND B(y,z)` | 2.61 | 2.61 | 2.20 | - | 0.27 | 0.27 | 0.05 | 22 | 0.10 | yes | small domain: many matches per key |
| join-dom1000 | dom1000 | `A(x,y) AND B(y,z)` | 1.07 | 1.06 | 0.65 | - | 0.26 | 0.26 | 0.06 | 22 | 0.24 | yes | large domain: few matches, more distinct keys |
| tri-base | base | `A(x,y) AND B(y,z) AND A(z,x)` | 2.26 | 2.25 | 1.83 | - | 0.27 | 0.27 | 0.04 | 22 | 0.12 | yes | a triangle over 40 tuples per operand: almost no result |
| tri-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,x)` | timeout | - | - | - | 0.37 | 0.37 | 0.16 | 22 | - | yes | a small domain: more partial results |
| tri-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,x)` | timeout | - | - | - | 0.14 | 0.14 | 0.11 | 27 | - | yes | uniform: the pairwise join has five times the tuples of an operand |
| tri-skew | skew2000 | `e(x,y) AND e(y,z) AND e(z,x)` | timeout | - | - | - | 0.25 | 0.25 | 0.23 | 29 | - | yes | skewed: a few nodes with most of the edges make the pairwise join large |
| cyc4-dom50 | dom50 | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,x)` | timeout | - | - | - | 0.60 | 0.60 | 0.39 | 22 | - | yes | a cycle of four over small tables |
| cyc4-uni | uni2000 | `e(x,y) AND e(y,z) AND e(z,w) AND e(w,x)` | timeout | - | - | - | 0.44 | 0.44 | 0.41 | 32 | - | yes | a cycle of four: two joins grow before the last operand closes it |
| order-cross | tp1000 | `A(x,y) AND B(z,w) AND D(y,z,x)` | 0.09 | 0.09 | 0.02 | - | 0.05 | 0.05 | 0.00 | 21 | 0.61 | yes | the first two operands share no column: a cross product in the order of the formula |
| order-window | tp250 | `(ONCE[0,20] A(x,y)) AND (ONCE[0,20] B(y,z)) AND C(x)` | 0.97 | 0.97 | 0.95 | - | 0.11 | 0.11 | 0.09 | 24 | 0.11 | yes | two windows are joined before the small table that restricts them |
| andnot-both | base | `A(x,y) AND NOT B(x,y)` | 1.64 | 1.64 | 1.22 | - | 0.25 | 0.25 | 0.02 | 22 | 0.15 | yes | difference on both columns |
| andnot-one | base | `A(x,y) AND NOT C(x)` | 1.69 | 1.68 | 1.29 | - | 0.20 | 0.20 | 0.04 | 22 | 0.12 | yes | anti-join on one column |
| andnot-swap | base | `A(x,y) AND NOT B(y,x)` | 1.80 | 1.80 | 1.38 | - | 0.29 | 0.29 | 0.06 | 22 | 0.16 | yes | permuted |
| andnot-exists | base | `A(x,y) AND NOT (EXISTS z. B(x,z))` | 1.65 | 1.65 | 1.23 | - | 0.32 | 0.32 | 0.09 | 22 | 0.20 | yes | projection, then anti-join |
| andnot-wide | base | `D(x,y,z) AND NOT A(x,y)` | 1.07 | 1.07 | 0.66 | - | 0.19 | 0.19 | 0.02 | 22 | 0.18 | yes | ternary minus binary |
| andnot-chain | base | `A(x,y) AND B(y,z) AND NOT A(z,x)` | 2.42 | 2.42 | 2.00 | - | 0.27 | 0.27 | 0.04 | 22 | 0.11 | yes | anti-join after a join |
| andnot-dom50 | dom50 | `A(x,y) AND NOT B(x,y)` | 1.53 | 1.52 | 1.11 | - | 0.25 | 0.25 | 0.03 | 22 | 0.16 | yes | small domain: most tuples are removed |
| andnot-dom1000 | dom1000 | `A(x,y) AND NOT B(x,y)` | 1.47 | 1.47 | 1.06 | - | 0.25 | 0.25 | 0.05 | 22 | 0.17 | yes | large domain: almost nothing is removed |
| rel-lt | base | `A(x,y) AND x < y` | 0.46 | 0.46 | 0.05 | - | 0.18 | 0.18 | 0.03 | 21 | 0.39 | yes | a filter that keeps half |
| rel-eq | base | `A(x,y) AND x = y` | 0.42 | 0.42 | 0.00 | - | 0.15 | 0.15 | 0.00 | 21 | 0.36 | yes | a filter that keeps almost nothing |
| rel-const | base | `A(x,y) AND x < 20` | 0.45 | 0.44 | 0.03 | - | 0.14 | 0.13 | -0.01 | 21 | 0.30 | yes | constant bound |
| rel-notlt | base | `A(x,y) AND NOT x < y` | 0.46 | 0.45 | 0.04 | - | 0.18 | 0.18 | 0.03 | 21 | 0.39 | yes | negated constraint |
| rel-assign | base | `A(x,y) AND z = x + y` | 0.63 | 0.63 | 0.21 | - | 0.23 | 0.23 | 0.08 | 21 | 0.36 | yes | an assignment adds a column |
| rel-assign2 | base | `A(x,y) AND B(y,z) AND w = x + z` | 1.49 | 1.48 | 1.07 | - | 0.25 | 0.25 | 0.02 | 22 | 0.17 | yes | assignment after a join |
| rel-joinlt | base | `A(x,y) AND B(y,z) AND x < z` | 1.48 | 1.48 | 1.06 | - | 0.30 | 0.30 | 0.07 | 22 | 0.20 | yes | constraint across a join |
| rel-two | base | `A(x,y) AND x < y AND y < 100` | 0.43 | 0.43 | 0.01 | - | 0.15 | 0.15 | -0.00 | 21 | 0.34 | yes | two constraints |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.57 | 0.56 | 0.14 | - | 0.32 | 0.30 | 0.07 | 22 | 0.56 | yes | union |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.56 | 0.55 | 0.14 | - | 0.24 | 0.24 | 0.01 | 22 | 0.44 | yes | union of filtered operands |
| exists-one | base | `EXISTS y. A(x,y)` | 0.68 | 0.68 | 0.27 | - | 0.22 | 0.22 | 0.07 | 21 | 0.32 | yes | projection |
| exists-join | base | `(EXISTS x. A(x,y)) AND B(y,z)` | 0.81 | 0.80 | 0.39 | - | 0.28 | 0.28 | 0.05 | 22 | 0.35 | yes | projection feeding a join |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.69 | 0.69 | 0.25 | - | 0.30 | 0.30 | 0.06 | 22 | 0.44 | yes | quantifier over a join, guarded |
| exists-wide | base | `(EXISTS z. D(x,y,z)) AND NOT A(x,y)` | 0.78 | 0.78 | 0.37 | - | 0.19 | 0.19 | 0.03 | 22 | 0.25 | yes | projection of a ternary, then anti-join |
| prev-unary | base | `PREV[0,1] C(x)` | 0.36 | 0.36 | -0.03 | - | 0.10 | 0.10 | 0.01 | 20 | 0.29 | yes | one time point back |
| next-unary | base | `NEXT[0,1] C(x)` | 0.35 | 0.35 | -0.03 | - | 0.09 | 0.09 | -0.00 | 20 | 0.26 | yes | one time point ahead: a one-step buffer |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.50 | 0.50 | 0.08 | - | 0.31 | 0.31 | 0.08 | 22 | 0.62 | yes | joined with the previous table |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.39 | 0.39 | -0.03 | - | 0.25 | 0.25 | 0.02 | 22 | 0.64 | yes | joined with the next table |
| prev-first | base | `A(x,y) AND NOT PREV[0,1] A(x,y)` | 1.91 | 1.83 | 1.42 | - | 0.21 | 0.21 | 0.06 | 22 | 0.11 | yes | tuples new since the previous time point |
| prev-join3 | base | `A(x,y) AND PREV[0,1] (B(x,z) AND C(z))` | 0.89 | 0.89 | 0.46 | - | 0.25 | 0.25 | 0.01 | 22 | 0.28 | yes | Prev of a join |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.41 | 0.40 | -0.09 | - | 0.22 | 0.22 | -0.01 | 22 | 0.53 | yes | previous time point with the same timestamp |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.41 | 0.41 | -0.08 | - | 0.25 | 0.24 | 0.02 | 22 | 0.60 | yes | next time point with the same timestamp |
| once-raw0 | base | `ONCE[0,0] C(x)` | 0.56 | 0.55 | 0.16 | - | 0.12 | 0.12 | 0.03 | 21 | 0.21 | yes | the current time point only |
| once-raw5 | base | `ONCE[0,5] C(x)` | 0.76 | 0.76 | 0.37 | - | 0.13 | 0.13 | 0.04 | 21 | 0.17 | yes | unguarded, small predicate: the verdict is the window |
| once-raw20 | base | `ONCE[0,20] C(x)` | 0.82 | 0.82 | 0.44 | - | 0.18 | 0.18 | 0.08 | 22 | 0.22 | yes | window of 200 tuples, at most 200 distinct |
| once-g1 | base | `A(x,y) AND ONCE[0,1] B(x,y)` | 1.75 | 1.74 | 1.33 | - | 0.35 | 0.35 | 0.12 | 22 | 0.20 | yes | guarded: the window is probed, not printed |
| once-g5 | base | `A(x,y) AND ONCE[0,5] B(x,y)` | 2.11 | 2.10 | 1.69 | - | 0.46 | 0.45 | 0.22 | 23 | 0.22 | yes | 240 tuples in the window |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | timeout | - | - | - | 0.78 | 0.78 | 0.55 | 25 | - | yes | 2000 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | timeout | - | - | - | 1.74 | 1.74 | 1.51 | 44 | - | yes | 20000: half of the 40000 possible tuples |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | timeout | - | - | - | 1.47 | 1.47 | 1.24 | 94 | - | yes | the window saturates: every tuple has been seen |
| once-first5 | base | `A(x,y) AND NOT ONCE[1,5] A(x,y)` | 4.01 | 4.00 | 3.59 | - | 0.39 | 0.39 | 0.24 | 22 | 0.10 | yes | first occurrence within the window |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | timeout | - | - | - | 0.69 | 0.69 | 0.54 | 26 | - | yes |  |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | timeout | - | - | - | 1.49 | 1.49 | 1.34 | 44 | - | yes |  |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | timeout | - | - | - | 0.69 | 0.69 | 0.52 | 24 | - | yes | positive lower bound: entries wait before they count |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | timeout | - | - | - | 0.76 | 0.76 | 0.59 | 35 | - | yes | a long wait, a short window |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | timeout | - | - | - | 1.21 | 1.19 | 0.96 | 93 | - | yes | unbounded: the window only grows |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | timeout | - | - | - | 0.94 | 0.94 | 0.79 | 89 | - | yes | first occurrence ever |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | timeout | - | - | - | 0.77 | 0.77 | 0.54 | 25 | - | yes | half-open interval |
| onceex-5 | base | `C(x) AND (EXISTS y. ONCE[0,5] A(x,y))` | 3.70 | 3.68 | 3.29 | - | 0.42 | 0.41 | 0.25 | 22 | 0.11 | yes | the window is projected before the guard applies |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | timeout | - | - | - | 0.37 | 0.37 | 0.20 | 23 | - | yes |  |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | timeout | - | - | - | 0.35 | 0.35 | 0.18 | 23 | - | yes |  |
| onceex-not5 | base | `C(x) AND NOT (EXISTS y. ONCE[1,5] A(x,y))` | 3.27 | 3.27 | 2.88 | - | 0.38 | 0.38 | 0.22 | 22 | 0.12 | yes | negated |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | timeout | - | - | - | 0.34 | 0.34 | 0.18 | 23 | - | yes |  |
| once-rate10 | rate10 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.65 | 0.65 | 0.55 | - | 0.17 | 0.17 | 0.10 | 22 | 0.26 | yes | 200 tuples in the window |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | timeout | - | - | - | 1.52 | 1.51 | 1.08 | 25 | - | yes | 1600 |
| once-dom50 | dom50 | `A(x,y) AND ONCE[0,20] B(x,y)` | 4.06 | 4.06 | 3.64 | - | 0.63 | 0.63 | 0.42 | 24 | 0.16 | yes | 2500 possible tuples: the window nearly saturates |
| once-dom1000 | dom1000 | `A(x,y) AND ONCE[0,20] B(x,y)` | 3.83 | 3.83 | 3.41 | - | 0.52 | 0.52 | 0.31 | 24 | 0.13 | yes | a million possible: every tuple new |
| since-bb5 | base | `A(x,y) SINCE[0,5] B(x,y)` | 2.13 | 2.13 | 1.71 | - | 0.36 | 0.36 | 0.13 | 22 | 0.17 | yes | both binary: the left operand must hold at every time point |
| since-bb50 | base | `A(x,y) SINCE[0,50] B(x,y)` | 2.31 | 2.31 | 1.89 | - | 0.34 | 0.34 | 0.11 | 24 | 0.15 | yes |  |
| since-bb500 | base | `A(x,y) SINCE[0,500] B(x,y)` | 2.52 | 2.52 | 2.10 | - | 0.39 | 0.39 | 0.16 | 34 | 0.16 | yes |  |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 1.94 | 1.94 | 1.51 | - | 0.41 | 0.41 | 0.17 | 22 | 0.21 | yes | unary left operand |
| since-u50 | base | `B(x,y) AND (C(x) SINCE[0,50] A(x,y))` | 1.92 | 1.92 | 1.49 | - | 0.44 | 0.44 | 0.20 | 24 | 0.23 | yes |  |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 2.25 | 2.24 | 1.81 | - | 0.47 | 0.47 | 0.23 | 34 | 0.21 | yes |  |
| since-nu5 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,5] A(x,y))` | 3.46 | 3.46 | 3.03 | - | 0.74 | 0.74 | 0.50 | 23 | 0.21 | yes | negated unary left operand |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 4.00 | 3.99 | 3.56 | - | 0.70 | 0.70 | 0.46 | 25 | 0.18 | yes |  |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | timeout | - | - | - | 0.79 | 0.79 | 0.55 | 35 | - | yes |  |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | timeout | - | - | - | 0.67 | 0.67 | 0.43 | 23 | - | yes | negated binary left operand |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | timeout | - | - | - | 0.98 | 0.98 | 0.74 | 24 | - | yes |  |
| since-lb | base | `A(x,y) SINCE[2,500] B(x,y)` | 1.54 | 1.53 | 1.11 | - | 0.43 | 0.43 | 0.20 | 36 | 0.28 | yes | positive lower bound |
| since-inf | base | `C(x) SINCE[5,*) A(x,y)` | 1.12 | 1.12 | 0.73 | - | 0.34 | 0.34 | 0.18 | 55 | 0.31 | yes | unbounded |
| ev-g1 | base | `A(x,y) AND EVENTUALLY[0,1] B(x,y)` | 1.66 | 1.66 | 1.25 | - | 0.42 | 0.42 | 0.18 | 22 | 0.25 | yes | one time point of delay |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 2.98 | 2.97 | 2.56 | - | 0.60 | 0.60 | 0.37 | 25 | 0.20 | yes | verdicts delayed by 20 time points |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | timeout | - | - | - | 1.72 | 1.72 | 1.49 | 56 | - | yes | 500 time points buffered |
| ev-n1 | base | `A(x,y) AND NOT EVENTUALLY[0,1] B(x,y)` | 2.94 | 2.94 | 2.52 | - | 0.46 | 0.46 | 0.23 | 22 | 0.16 | yes | negated (the P2 shape) |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 4.31 | 4.31 | 3.89 | - | 0.75 | 0.75 | 0.52 | 25 | 0.17 | yes |  |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | timeout | - | - | - | 1.84 | 1.84 | 1.61 | 56 | - | yes |  |
| ev-raw5 | base | `EVENTUALLY[0,5] C(x)` | 0.73 | 0.73 | 0.34 | - | 0.13 | 0.13 | 0.04 | 21 | 0.18 | yes | unguarded, small predicate |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | timeout | - | - | - | 0.33 | 0.33 | 0.16 | 23 | - | yes | quantifier over the future window |
| until-bb5 | base | `A(x,y) UNTIL[0,5] B(x,y)` | 1.27 | 1.27 | 0.85 | - | 0.36 | 0.36 | 0.13 | 23 | 0.28 | yes | both binary |
| until-bb50 | base | `A(x,y) UNTIL[0,50] B(x,y)` | 1.36 | 1.36 | 0.94 | - | 0.41 | 0.41 | 0.18 | 25 | 0.30 | yes |  |
| until-bb500 | base | `A(x,y) UNTIL[0,500] B(x,y)` | 1.43 | 1.43 | 1.01 | - | 0.41 | 0.41 | 0.17 | 38 | 0.28 | yes |  |
| until-u5 | base | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 1.01 | 1.01 | 0.57 | - | 0.32 | 0.32 | 0.08 | 23 | 0.32 | yes | unary left operand |
| until-u50 | base | `B(x,y) AND (C(x) UNTIL[0,50] A(x,y))` | 1.13 | 1.13 | 0.69 | - | 0.40 | 0.39 | 0.15 | 25 | 0.35 | yes |  |
| until-nu20 | base | `B(x,y) AND ((NOT C(x)) UNTIL[0,20] A(x,y))` | 3.06 | 3.06 | 2.63 | - | 0.70 | 0.70 | 0.46 | 25 | 0.23 | yes | negated unary left operand |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 3.10 | 3.10 | 2.61 | - | 0.63 | 0.63 | 0.41 | 26 | 0.20 | yes | the same timestamp only: 60 time points |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | timeout | - | - | - | 1.04 | 1.04 | 0.81 | 33 | - | yes | 180 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | timeout | - | - | - | 1.50 | 1.50 | 1.28 | 52 | - | yes | 660 time points buffered under the conjunction |
| burst-p2 | burst | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,5] C(y)` | 0.82 | 0.82 | 0.30 | - | 0.26 | 0.26 | 0.12 | 26 | 0.32 | yes | the P2 policy shape |
| burst-u1 | burst | `A(x,y) UNTIL[0,1] B(x,y)` | 1.04 | 1.04 | 0.55 | - | 0.40 | 0.40 | 0.17 | 25 | 0.38 | yes | Until over 120 time points |
| burst-u5 | burst | `A(x,y) UNTIL[0,5] B(x,y)` | 1.31 | 1.31 | 0.82 | - | 0.40 | 0.40 | 0.17 | 29 | 0.30 | yes |  |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 1.26 | 1.26 | 0.87 | - | 0.45 | 0.45 | 0.20 | 35 | 0.35 | yes | unary left operand |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | timeout | - | - | - | 1.18 | 1.18 | 0.96 | 34 | - | yes | the past on the same log, for comparison |
| burst-p3 | burst | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 1.15 | 1.15 | 0.66 | - | 0.40 | 0.40 | 0.18 | 32 | 0.35 | yes | the P3 policy shape |
| nest-oo5 | base | `A(x,y) AND ONCE[0,5] (B(y,z) AND ONCE[0,5] C(z))` | 3.45 | 3.45 | 3.02 | - | 0.44 | 0.44 | 0.20 | 22 | 0.13 | yes | a window over a window |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | timeout | - | - | - | 1.07 | 1.06 | 0.82 | 24 | - | yes |  |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | timeout | - | - | - | 1.88 | 1.87 | 1.63 | 25 | - | yes |  |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | timeout | - | - | - | 0.31 | 0.31 | 0.23 | 24 | - | yes | a long outer window, on the thin log |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | timeout | - | - | - | 1.06 | 1.06 | 0.82 | 24 | - | yes | future over past |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | timeout | - | - | - | 1.07 | 1.07 | 0.83 | 25 | - | yes | past over future |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | timeout | - | - | - | 0.97 | 0.96 | 0.72 | 25 | - | yes | a window as the left operand of Since |
| nest-notso | base | `A(x,y) AND NOT ((B(x,y) SINCE[0,20] A(x,y)) AND ONCE[0,20] C(y))` | 3.95 | 3.95 | 3.52 | - | 0.43 | 0.43 | 0.19 | 23 | 0.11 | yes | negated Since |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 3.21 | 3.21 | 2.77 | - | 0.41 | 0.41 | 0.17 | 23 | 0.13 | yes | anti-join with a Since |
| nest-notuntil | base | `A(x,y) AND NOT (C(x) UNTIL[0,20] B(x,y))` | 2.18 | 2.18 | 1.75 | - | 0.51 | 0.51 | 0.27 | 24 | 0.23 | yes | anti-join with an Until |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | timeout | - | - | - | 1.30 | 1.30 | 1.07 | 29 | - | yes | last occurrence: past and future together |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 1.05 | 1.05 | 0.63 | - | 0.27 | 0.27 | 0.12 | 22 | 0.26 | yes | grouped count, about 200 groups |
| agg-sum | base | `r <- SUM y; x A(x,y)` | 0.99 | 0.99 | 0.58 | - | 0.26 | 0.26 | 0.11 | 22 | 0.27 | yes |  |
| agg-min | base | `r <- MIN y; x A(x,y)` | 1.03 | 1.03 | 0.61 | - | 0.22 | 0.21 | 0.07 | 22 | 0.21 | yes |  |
| agg-max | base | `r <- MAX y; x A(x,y)` | 1.03 | 1.03 | 0.62 | - | 0.22 | 0.21 | 0.07 | 22 | 0.21 | yes |  |
| agg-avg | base | `r <- AVG y; x A(x,y)` | 1.09 | 1.09 | 0.67 | - | 0.37 | 0.37 | 0.22 | 23 | 0.34 | yes |  |
| agg-med | base | `r <- MED y; x A(x,y)` | 1.11 | 1.11 | 0.69 | - | 0.37 | 0.37 | 0.22 | 23 | 0.33 | yes | the median needs the whole group |
| agg-nogroup | base | `r <- CNT y A(x,y)` | 0.64 | 0.64 | 0.23 | - | 0.15 | 0.15 | 0.00 | 22 | 0.24 | yes | one group |
| agg-join | base | `r <- CNT z; x (A(x,y) AND B(y,z))` | 1.66 | 1.66 | 1.25 | - | 0.30 | 0.30 | 0.07 | 23 | 0.18 | yes | aggregation of a join |
| aggonce-cnt5 | base | `r <- CNT y; x ONCE[0,5] A(x,y)` | 4.12 | 4.11 | 3.70 | - | 0.56 | 0.56 | 0.41 | 23 | 0.14 | yes | grouped count of the window |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 0.89 | 0.89 | 0.74 | 24 | - | yes |  |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | timeout | - | - | - | 1.29 | 1.29 | 1.14 | 40 | - | yes |  |
| aggonce-sum5 | base | `r <- SUM y; x ONCE[0,5] A(x,y)` | 3.73 | 3.73 | 3.32 | - | 0.52 | 0.52 | 0.37 | 23 | 0.14 | yes |  |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 0.92 | 0.92 | 0.77 | 24 | - | yes |  |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | timeout | - | - | - | 1.27 | 1.27 | 1.12 | 40 | - | yes |  |
| aggonce-min5 | base | `r <- MIN y; x ONCE[0,5] A(x,y)` | 4.24 | 4.24 | 3.83 | - | 0.59 | 0.59 | 0.44 | 23 | 0.14 | yes | the extremum leaves with its tuple: an order per group |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 1.06 | 1.06 | 0.91 | 26 | - | yes |  |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 1.01 | 1.01 | 0.86 | 26 | - | yes |  |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | timeout | - | - | - | 0.94 | 0.94 | 0.79 | 23 | - | yes |  |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 1.41 | 1.41 | 1.26 | 25 | - | yes |  |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | timeout | - | - | - | 1.11 | 1.11 | 0.96 | 24 | - | yes |  |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | timeout | - | - | - | 1.72 | 1.72 | 1.57 | 25 | - | yes |  |
| aggonce-c5 | base | `r <- CNT x ONCE[0,5] C(x)` | 0.68 | 0.61 | 0.23 | - | 0.12 | 0.11 | 0.02 | 22 | 0.17 | yes | closed left operand, no group: the fused window |
| aggonce-c50 | base | `r <- CNT x ONCE[0,50] C(x)` | 0.60 | 0.60 | 0.22 | - | 0.13 | 0.13 | 0.03 | 22 | 0.21 | yes |  |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.55 | 0.55 | 0.16 | - | 0.11 | 0.11 | 0.02 | 24 | 0.21 | yes |  |
| aggonce-c2000 | base | `r <- CNT x ONCE[0,2000] C(x)` | 0.60 | 0.60 | 0.22 | - | 0.13 | 0.13 | 0.04 | 27 | 0.21 | yes |  |
| aggonce-wide | base | `r <- CNT z; x,y ONCE[0,5] D(x,y,z)` | 1.41 | 1.41 | 1.08 | - | 0.22 | 0.22 | 0.12 | 22 | 0.16 | yes | two group columns over a ternary window |
| aggonce-rate10 | rate10 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.58 | 1.58 | 1.48 | - | 0.25 | 0.25 | 0.21 | 23 | 0.16 | yes | the same sum as the rate and the domain grow |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | timeout | - | - | - | 1.24 | 1.24 | 0.99 | 25 | - | yes |  |
| aggonce-dom50 | dom50 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 4.17 | 4.17 | 3.81 | - | 0.48 | 0.48 | 0.35 | 24 | 0.12 | yes | 50 groups, many tuples each |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | timeout | - | - | - | 1.41 | 1.41 | 1.26 | 24 | - | yes | up to 840 groups of one or two tuples |
| aggev-cnt5 | base | `r <- CNT y; x EVENTUALLY[0,5] A(x,y)` | 3.77 | 3.77 | 3.35 | - | 0.69 | 0.69 | 0.54 | 23 | 0.18 | yes | the window completes late |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | timeout | - | - | - | 0.82 | 0.82 | 0.67 | 24 | - | yes |  |
| aggguard-cnt | base | `A(x,y) AND (r <- CNT z; y B(y,z)) AND r < 3` | 2.01 | 2.01 | 1.59 | - | 0.33 | 0.33 | 0.10 | 23 | 0.17 | yes | aggregate joined and filtered |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | timeout | - | - | - | 0.57 | 0.57 | 0.40 | 24 | - | yes | aggregate of a window, guarded |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | timeout | - | - | - | 0.89 | 0.89 | 0.72 | 24 | - | yes | aggregate of a window, anti-joined |
| let-once | base | `LET P(x) = ONCE[0,50] C(x) IN A(x,y) AND P(x)` | 2.36 | 2.36 | 1.96 | - | 0.23 | 0.23 | 0.07 | 22 | 0.10 | yes | a window bound once, used as a predicate |
| let-twice | base | `LET Q(x,y) = A(x,y) AND B(y,x) IN Q(x,y) AND ONCE[0,50] Q(y,x)` | 0.75 | 0.75 | 0.33 | - | 0.24 | 0.24 | 0.00 | 22 | 0.31 | yes | one definition used twice, permuted |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.87 | 0.87 | 0.44 | - | 0.26 | 0.26 | 0.02 | 22 | 0.30 | yes | a negated definition |
| let-nested | base | `LET P(x,y) = A(x,y) AND NOT B(x,y) IN LET Q(x) = EXISTS y. P(x,y) IN C(x) AND Q(x)` | 1.94 | 1.94 | 1.50 | - | 0.35 | 0.35 | 0.11 | 22 | 0.18 | yes | two levels |
| wide-once5 | base | `D(x,y,z) AND ONCE[0,5] D(x,y,z)` | 1.79 | 1.79 | 1.46 | - | 0.17 | 0.17 | 0.07 | 22 | 0.10 | yes | three-column tuples in the window |
| wide-once50 | base | `D(x,y,z) AND ONCE[0,50] D(x,y,z)` | 2.30 | 2.30 | 1.97 | - | 0.23 | 0.23 | 0.13 | 23 | 0.10 | yes |  |
| wide-once500 | base | `D(x,y,z) AND ONCE[0,500] D(x,y,z)` | 3.42 | 3.42 | 3.09 | - | 0.37 | 0.37 | 0.27 | 29 | 0.11 | yes |  |
| wide-first | base | `D(x,y,z) AND NOT ONCE[1,50] D(x,y,z)` | 2.50 | 2.50 | 2.17 | - | 0.19 | 0.19 | 0.09 | 23 | 0.08 | yes | first occurrence of a ternary tuple |
| wide-ev | base | `D(x,y,z) AND EVENTUALLY[0,20] D(x,y,z)` | 1.65 | 1.64 | 1.32 | - | 0.20 | 0.20 | 0.10 | 22 | 0.12 | yes |  |
| wide-since | base | `D(x,y,z) SINCE[0,20] D(z,y,x)` | 0.81 | 0.81 | 0.48 | - | 0.14 | 0.14 | 0.04 | 22 | 0.17 | yes | Since with permuted ternary operands |
| wide-until | base | `D(x,y,z) UNTIL[0,20] D(z,y,x)` | 0.69 | 0.69 | 0.36 | - | 0.16 | 0.16 | 0.06 | 22 | 0.24 | yes |  |
| wide-oncejoin | base | `D(x,y,z) AND ONCE[0,50] (A(x,y) AND B(y,z))` | 2.37 | 2.37 | 1.99 | - | 0.41 | 0.41 | 0.16 | 23 | 0.17 | yes | a join inside the window |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 2.00 | 2.00 | 1.58 | - | 0.48 | 0.48 | 0.22 | 22 | 0.24 | yes | 88 tuples in the window |
| long-g100 | long | `A(x,y) AND ONCE[0,100] B(x,y)` | 3.88 | 3.88 | 3.46 | - | 0.71 | 0.71 | 0.45 | 24 | 0.18 | yes | 808 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | timeout | - | - | - | 1.48 | 1.48 | 1.22 | 32 | - | yes | 8008 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | timeout | - | - | - | 1.52 | 1.52 | 1.27 | 97 | - | yes | 80008: twice the 40000 possible tuples |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | timeout | - | - | - | 0.73 | 0.73 | 0.54 | 24 | - | yes |  |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | timeout | - | - | - | 1.35 | 1.35 | 1.15 | 95 | - | yes |  |
| long-ev100 | long | `A(x,y) AND NOT EVENTUALLY[0,100] B(x,y)` | 3.97 | 3.97 | 3.55 | - | 0.72 | 0.72 | 0.47 | 24 | 0.18 | yes | 100 time points buffered |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | timeout | - | - | - | 1.76 | 1.76 | 1.50 | 38 | - | yes | 1000 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 1.58 | 1.57 | 1.15 | - | 0.34 | 0.34 | 0.12 | 23 | 0.22 | yes |  |
| long-cnt100 | long | `r <- CNT x ONCE[0,100] C(x)` | 0.89 | 0.89 | 0.55 | - | 0.23 | 0.23 | 0.10 | 23 | 0.26 | yes | the fused count over 400 tuples |
| long-cnt10000 | long | `r <- CNT x ONCE[0,10000] C(x)` | 0.91 | 0.91 | 0.57 | - | 0.23 | 0.23 | 0.10 | 34 | 0.26 | yes | over 40000 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | timeout | - | - | - | 2.14 | 2.14 | 1.95 | 24 | - | yes | grouped sum over 800 tuples |
| pol-p2 | base | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,6] C(y)` | 1.20 | 1.20 | 0.81 | - | 0.25 | 0.25 | 0.08 | 22 | 0.21 | yes | P2: no report within six seconds |
| pol-p3 | base | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 1.45 | 1.45 | 1.03 | - | 0.39 | 0.39 | 0.16 | 23 | 0.27 | yes | P3: no earlier authorisation |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | timeout | - | - | - | 1.06 | 1.06 | 0.82 | 25 | - | yes | an A without a matching B in the window |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | timeout | - | - | - | 0.54 | 0.54 | 0.30 | 23 | - | yes | a nested chain of conditions |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | timeout | - | - | - | 0.56 | 0.56 | 0.41 | 25 | - | yes | a count over a window against a threshold |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | timeout | - | - | - | 0.57 | 0.57 | 0.41 | 25 | - | yes | a sum over a window, anti-joined and thresholded |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | timeout | - | - | - | 0.39 | 0.38 | 0.15 | 23 | - | yes | first occurrence of a joined pair |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | timeout | - | - | - | 1.08 | 1.08 | 0.84 | 28 | - | yes | past and future conditions together |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | timeout | - | - | - | 1.30 | 1.30 | 1.05 | 46 | - | yes | the same on the bursty log |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 1.86 | 1.86 | 1.47 | - | 0.28 | 0.28 | 0.12 | 22 | 0.15 | yes | a Let-bound condition used positively and negatively |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.47 | 0.47 | 0.05 | - | 0.25 | 0.25 | 0.01 | 22 | 0.53 | yes | a one-test past regex, guarded |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.58 | 0.58 | 0.16 | - | 0.22 | 0.22 | -0.01 | 23 | 0.38 | yes | the same over a longer window |
| match-palt | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? + B(x,y)?)` | 1.79 | 1.79 | 1.37 | - | 0.27 | 0.27 | 0.03 | 23 | 0.15 | yes | a choice: two tables per step |
| match-pseq | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? . B(x,y)?)` | 2.37 | 2.37 | 1.95 | - | 0.28 | 0.28 | 0.05 | 23 | 0.12 | yes | a concatenation: the derivative walks two states |
| match-pstar | base | `A(x,y) AND MATCHP[0,10] (B(x,y)? . (A(x,y)? . B(x,y)?)*)` | 2.84 | 2.84 | 2.42 | - | 0.41 | 0.41 | 0.18 | 22 | 0.14 | yes | a star: the derivative set grows |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.57 | 0.57 | 0.15 | - | 0.29 | 0.29 | 0.06 | 23 | 0.51 | yes | the future twin, which buffers the window |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 1.85 | 1.85 | 1.43 | - | 0.38 | 0.38 | 0.15 | 24 | 0.21 | yes | a choice in the future |
| match-fseq | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? . B(x,y)?)` | 1.46 | 1.46 | 1.04 | - | 0.24 | 0.24 | 0.01 | 23 | 0.16 | yes | a concatenation in the future |
| match-fburst | burst | `A(x,y) AND MATCHF[0,3] B(x,y)?` | 1.52 | 1.52 | 1.03 | - | 0.54 | 0.54 | 0.32 | 29 | 0.35 | yes | the future regex on the bursty log |
| match-pnarrow | base | `C(x) AND MATCHP[0,20] (EXISTS y. A(x,y))?` | 0.74 | 0.74 | 0.34 | - | 0.23 | 0.23 | 0.07 | 23 | 0.32 | yes | the operand is narrower than the node's frame |
| match-pcnt | base | `r <- CNT x MATCHP[0,20] C(x)?` | 0.49 | 0.49 | 0.11 | - | 0.11 | 0.11 | 0.02 | 21 | 0.22 | NO | an aggregate over a past regex |
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | 1.02 | 1.02 | 0.60 | - | 0.32 | 0.32 | 0.09 | 22 | 0.31 | yes | a short window, the trigger at the conjunct's frame |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | 1.00 | 1.00 | 0.59 | - | 0.36 | 0.36 | 0.13 | 24 | 0.36 | yes | a longer window |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | 1.37 | 1.37 | 0.95 | - | 0.50 | 0.50 | 0.27 | 24 | 0.36 | yes | a positive lower bound: the window starts empty |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | 1.02 | 1.02 | 0.60 | - | 0.35 | 0.35 | 0.11 | 56 | 0.34 | yes | unbounded |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | 0.86 | 0.86 | 0.43 | - | 0.35 | 0.35 | 0.10 | 22 | 0.40 | yes | the trigger narrower than the conjunct |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.23 | 0.23 | -0.00 | 23 | - | yes | PAST_ALWAYS as a conjunct: the left operand B(x,y) AND FALSE |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.33 | 0.33 | 0.10 | 23 | - | yes | the release twin of atrig-5 |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | - | - | - | 0.37 | 0.37 | 0.14 | 24 | - | yes | a longer window |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | - | - | - | 0.54 | 0.54 | 0.31 | 24 | - | yes | a positive lower bound |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | timeout | - | - | - | 0.39 | 0.39 | 0.15 | 23 | - | yes | the release narrower than the conjunct |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.31 | 0.31 | 0.08 | 23 | - | yes | releases that decide the verdict |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | unmonitorable | - | - | - | 0.68 | 0.68 | 0.44 | 100 | - | yes | a negated left operand through the freeze rewrite |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.84 | 0.84 | 0.61 | 25 | - | yes | a temporal conjunct |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.24 | 0.24 | 0.01 | 23 | - | yes | ALWAYS as a conjunct: the left operand B(x,y) AND FALSE (Rewriting.thy) |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 2.76 | 2.76 | 2.72 | - | 0.02 | 0.02 | 0.00 | 21 | 0.01 | yes | no temporal operator under the freeze: the cost of FRZ itself |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 4.23 | 4.23 | 4.19 | - | 0.05 | 0.05 | 0.03 | 22 | 0.01 | yes | a past window over the frozen predicate |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 4.28 | 4.28 | 4.24 | - | 0.08 | 0.07 | 0.05 | 23 | 0.02 | yes | a wider one |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | timeout | - | - | - | 0.13 | 0.13 | 0.11 | 29 | - | yes | wider still |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 4.50 | 4.50 | 4.47 | - | 0.13 | 0.13 | 0.11 | 31 | 0.03 | yes | the unbounded past |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 4.29 | 4.29 | 4.25 | - | 0.05 | 0.05 | 0.03 | 22 | 0.01 | yes | a window that misses the current time point |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 2.76 | 2.76 | 2.72 | - | 0.02 | 0.02 | 0.00 | 21 | 0.01 | yes | the previous time point |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | timeout | - | - | - | 0.04 | 0.04 | 0.01 | 22 | - | yes | a Since whose interval misses the current time point |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | timeout | - | - | - | 0.05 | 0.05 | 0.03 | 22 | - | yes | the future dual of frz-oncelb |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | timeout | - | - | - | 0.03 | 0.03 | -0.00 | 21 | - | yes | and of frz-sincelb |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | timeout | - | - | - | 0.08 | 0.08 | 0.06 | 25 | - | yes | a frozen formula that lags: the window is replayed |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | timeout | - | - | - | 0.14 | 0.14 | 0.12 | 29 | - | yes | it lags, and the frozen predicate is negated: nothing to hoist |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | timeout | - | - | - | 0.14 | 0.14 | 0.12 | 27 | - | yes | it lags, and the frozen predicate is the left operand of a Since |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | timeout | - | - | - | 0.08 | 0.08 | 0.06 | 26 | - | yes | frz-neglag with a lag of 30 time points: many pending verdicts |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | timeout | - | - | - | 0.16 | 0.16 | 0.14 | 27 | - | yes | and frz-sincelag |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | timeout | - | - | - | 0.03 | 0.02 | 0.00 | 21 | - | yes | the next time point |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | timeout | - | - | - | 0.05 | 0.05 | 0.03 | 22 | - | yes | a future window |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | timeout | - | - | - | 0.04 | 0.04 | 0.01 | 23 | - | yes | the frozen predicate in Since's right operand |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 3.56 | 3.56 | 3.54 | - | 0.02 | 0.02 | 0.00 | 21 | 0.01 | yes | and in Until's |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | timeout | - | - | - | 0.04 | 0.04 | 0.03 | 22 | - | yes | a temporal formula frozen |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | timeout | - | - | - | 0.03 | 0.03 | 0.02 | 22 | - | yes | two freezes, nested |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 1.34 | 1.34 | 1.31 | - | 0.05 | 0.05 | 0.03 | 22 | 0.04 | yes | a binary frozen predicate |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | timeout | - | - | - | 0.07 | 0.07 | 0.05 | 23 | - | yes | an aggregation over the frozen window |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | timeout | - | - | - | 0.04 | 0.04 | 0.02 | 22 | - | yes | a projection over it |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 3.72 | 3.72 | 3.68 | - | 0.04 | 0.04 | 0.02 | 22 | 0.01 | yes | the freeze under a conjunction |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 1.13 | 1.13 | 1.11 | - | 0.04 | 0.04 | 0.03 | 22 | 0.04 | yes | frz-once20 on 250 time points |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | timeout | - | - | - | 0.11 | 0.11 | 0.08 | 23 | - | yes | and on 1000 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.72 | 0.72 | 0.70 | - | 0.02 | 0.02 | 0.00 | 21 | 0.02 | yes | frz-now on 250 time points |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | timeout | - | - | - | 0.04 | 0.04 | 0.00 | 21 | - | yes | and on 1000 |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | timeout | - | - | - | 0.48 | 0.48 | 0.39 | 34 | - | yes | nested releases with 0 in their intervals below a freeze: the right operands are shared |
| frzrw-once | base | `C(x) AND ONCE[0,5] NOT B(x,x)` | 1.45 | 1.45 | 1.06 | - | 0.18 | 0.18 | 0.04 | 22 | 0.12 | yes | the guard frozen into a past window |
| frzrw-once20 | base | `C(x) AND ONCE[0,20] NOT B(x,x)` | 2.86 | 2.86 | 2.47 | - | 0.18 | 0.18 | 0.04 | 22 | 0.06 | yes | a wider one |
| frzrw-oncelb | base | `C(x) AND ONCE[2,10] NOT B(x,x)` | 2.03 | 2.03 | 1.64 | - | 0.30 | 0.30 | 0.16 | 25 | 0.15 | yes | a window that misses the current time point |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | timeout | - | - | - | 0.27 | 0.27 | 0.04 | 22 | - | yes | a binary guard |
| frzrw-sincer | base | `C(x) AND (C(x) SINCE[0,5] NOT B(x,x))` | 2.20 | 2.20 | 1.80 | - | 0.15 | 0.15 | 0.01 | 22 | 0.07 | yes | into Since's right operand |
| frzrw-sincelb | base | `C(x) AND ((EXISTS y. A(x,y)) SINCE[1,5] NOT B(x,x))` | 2.76 | 2.76 | 2.32 | - | 0.70 | 0.69 | 0.45 | 23 | 0.25 | yes | and with an interval that misses the current time point |
| frzrw-ev | base | `C(x) AND EVENTUALLY[0,5] NOT B(x,x)` | 2.49 | 2.49 | 2.10 | - | 0.19 | 0.19 | 0.05 | 22 | 0.08 | yes | into a future window |
| frzrw-untilr | base | `C(x) AND (C(x) UNTIL[0,5] NOT B(x,x))` | 1.75 | 1.74 | 1.35 | - | 0.15 | 0.15 | 0.02 | 22 | 0.09 | yes | into Until's right operand |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | unmonitorable | - | - | - | 0.35 | 0.35 | 0.10 | 23 | - | yes | a rare guard outside a negated Since, whose left operand restricts the right one by NEXT |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | unmonitorable | - | - | - | 0.37 | 0.37 | 0.10 | 23 | - | yes | and outside a disjunction |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | 2.49 | 2.49 | 2.11 | - | 0.48 | 0.48 | 0.23 | 53 | 0.19 | yes | a rare guard outside a Since with a large left operand: frozen |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | unmonitorable | - | - | - | 0.35 | 0.35 | 0.12 | 23 | - | yes | an interval without 0: the left operand restricts the right one, without a guard |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | unmonitorable | - | - | - | 0.37 | 0.35 | 0.12 | 23 | - | yes | and its future dual |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | timeout | - | - | - | 0.20 | 0.20 | 0.08 | 23 | - | yes | below a past window, a frequent guard outside |
| rst-since1-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y))` | 1.31 | 1.31 | 0.92 | - | 0.42 | 0.42 | 0.17 | 23 | 0.32 | yes | and a rare guard outside |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | timeout | - | - | - | 0.22 | 0.22 | 0.10 | 23 | - | yes | an interval with 0: only distance 0 needs the frequent guard |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 1.39 | 1.39 | 1.01 | - | 0.32 | 0.32 | 0.08 | 23 | 0.23 | yes | and a rare guard outside |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | timeout | - | - | - | 0.23 | 0.23 | 0.12 | 25 | - | yes | a comparison as the right operand |
| rst-since0-d | base | `D(x,x,y) AND ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] x > 100)` | 1.08 | 1.08 | 0.70 | - | 0.38 | 0.38 | 0.13 | 23 | 0.35 | yes | and directly under a rare guard, where the split gains nothing |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | timeout | - | - | - | 0.23 | 0.23 | 0.11 | 23 | - | yes | rst-since0-o with Until |
| inf-since | base | `A(x,y) SINCE[0,*) B(x,y)` | 2.09 | 2.09 | 1.67 | - | 0.32 | 0.32 | 0.09 | 55 | 0.15 | yes | unbounded Since |
| inf-sincelb | base | `A(x,y) SINCE[5,*) B(x,y)` | 1.35 | 1.35 | 0.93 | - | 0.34 | 0.34 | 0.11 | 55 | 0.25 | yes | with a lower bound |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | timeout | - | - | - | 1.04 | 1.04 | 0.88 | 82 | - | yes | with a negated left operand |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.46 | 0.46 | 0.04 | - | 0.25 | 0.25 | 0.02 | 22 | 0.54 | yes | Prev with an unbounded interval |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | timeout | - | - | - | 0.98 | 0.98 | 0.83 | 93 | - | yes | an aggregation over the whole past |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 1.50 | 1.50 | 1.07 | - | 0.30 | 0.30 | 0.06 | 22 | 0.20 | yes | an implication under a guard |
| der-forall | base | `C(x) AND FORALL y. (A(x,y) IMPLIES y < 150)` | 0.66 | 0.66 | 0.27 | - | 0.20 | 0.20 | 0.04 | 22 | 0.31 | yes | a universal quantifier: an anti-join with a filter |
| der-true | base | `A(x,y) AND TRUE` | 1.54 | 1.54 | 1.12 | - | 0.18 | 0.18 | 0.03 | 22 | 0.12 | yes | a trivially true conjunct |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.45 | 0.45 | 0.03 | - | 0.24 | 0.23 | 0.00 | 22 | 0.54 | yes | a trivially false disjunct |
| der-guardhist | base | `C(x) AND HISTORICALLY[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 1.29 | 1.29 | 0.85 | - | 0.38 | 0.38 | 0.14 | 22 | 0.30 | yes | a guarded past Always |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | timeout | - | - | - | 0.53 | 0.53 | 0.29 | 22 | - | yes | a guarded future Always |
| term-mul | base | `A(x,y) AND z = x * y` | 0.57 | 0.57 | 0.16 | - | 0.22 | 0.22 | 0.07 | 21 | 0.39 | yes | multiplication |
| term-mod | base | `A(x,y) AND z = x MOD 7` | 0.61 | 0.61 | 0.19 | - | 0.18 | 0.18 | 0.03 | 21 | 0.30 | yes | remainder |
| term-div | base | `A(x,y) AND z = x / 3` | 0.56 | 0.56 | 0.15 | - | 0.18 | 0.18 | 0.03 | 21 | 0.32 | yes | division |
| term-neg | base | `A(x,y) AND z = -x` | 0.52 | 0.52 | 0.11 | - | 0.18 | 0.18 | 0.03 | 21 | 0.34 | yes | negation |
| term-i2f | base | `A(x,y) AND z = i2f(x)` | 0.65 | 0.65 | 0.23 | - | 0.28 | 0.28 | 0.13 | 22 | 0.43 | yes | to a float |
| term-f2i | base | `A(x,y) AND z = f2i(i2f(x) + 0.5)` | 0.61 | 0.61 | 0.19 | - | 0.21 | 0.21 | 0.06 | 22 | 0.35 | yes | float arithmetic and back |
| term-modfilt | base | `A(x,y) AND x MOD 10 = 0` | 0.36 | 0.36 | -0.05 | - | 0.16 | 0.16 | 0.01 | 21 | 0.43 | yes | a constraint over a term |
| term-chain | base | `A(x,y) AND z = x + y AND w = z * 2 AND w < 300` | 0.54 | 0.54 | 0.12 | - | 0.23 | 0.23 | 0.08 | 22 | 0.43 | yes | assignments feeding assignments and a filter |
| term-tp | base | `A(x,y) AND tp(i)` | 3.51 | 3.50 | 3.09 | - | 0.21 | 0.21 | 0.06 | 22 | 0.06 | yes | the time point as a column |
| term-ts | base | `A(x,y) AND ts(t) AND t MOD 10 = 0` | 3.43 | 3.42 | 3.01 | - | 0.20 | 0.20 | 0.05 | 22 | 0.06 | yes | the timestamp as a column, filtered |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | timeout | - | - | - | 1.34 | 1.34 | 1.19 | 24 | - | yes | AVG over a past window |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | timeout | - | - | - | 1.86 | 1.85 | 1.70 | 27 | - | yes | MED over a wide one |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 2.85 | 2.85 | 2.43 | - | 0.50 | 0.50 | 0.27 | 23 | 0.18 | yes | over a Since |
| agg-until | base | `r <- SUM y; x (B(x,y) UNTIL[0,5] A(x,y))` | 1.94 | 1.94 | 1.52 | - | 0.54 | 0.54 | 0.30 | 23 | 0.28 | yes | over an Until |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | timeout | - | - | - | 1.46 | 1.46 | 1.31 | 24 | - | yes | AVG over a future window |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | timeout | - | - | - | 1.09 | 1.09 | 0.94 | 25 | - | yes | MIN over a future window |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | timeout | - | - | - | 0.70 | 0.70 | 0.55 | 23 | - | yes | an aggregation of an aggregation |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | timeout | - | - | - | 0.30 | 0.30 | 0.15 | 22 | - | yes | over a projected window |
| agg-empty | base | `r <- CNT y ONCE[0,5] (A(x,y) AND x < 0)` | 0.47 | 0.47 | 0.05 | - | 0.16 | 0.16 | 0.01 | 22 | 0.34 | yes | over an always empty table: the default value |
| agg-float | base | `r <- SUM z; x (A(x,y) AND z = i2f(y))` | 1.20 | 1.20 | 0.78 | - | 0.48 | 0.48 | 0.33 | 22 | 0.40 | yes | a sum of floats |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | 0.63 | 0.63 | 0.21 | - | 0.28 | 0.28 | 0.04 | 22 | 0.44 | yes | Trigger |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | 0.79 | 0.79 | 0.37 | - | 0.29 | 0.29 | 0.06 | 22 | 0.37 | yes | with a negated left operand |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | 0.88 | 0.88 | 0.49 | - | 0.30 | 0.30 | 0.16 | 42 | 0.34 | yes | over the unbounded past |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | 1.53 | 1.53 | 1.11 | - | 0.23 | 0.23 | 0.00 | 23 | 0.15 | yes | Release |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | 3.52 | 3.50 | 3.08 | - | 0.33 | 0.33 | 0.09 | 23 | 0.09 | yes | with a negated left operand |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | 0.63 | 0.63 | 0.23 | - | 0.19 | 0.19 | 0.03 | 22 | 0.31 | yes | recursion through the past: reachability along A |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | 0.59 | 0.59 | 0.20 | - | 0.20 | 0.20 | 0.03 | 22 | 0.33 | yes | with a bounded step |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | 1.71 | 1.71 | 1.32 | - | 0.32 | 0.32 | 0.16 | 22 | 0.19 | yes | through a window |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.85 | 0.85 | 0.46 | - | 0.30 | 0.30 | 0.16 | 22 | 0.35 | yes | a state kept until B resets it |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | timeout | - | - | - | 2.15 | 2.15 | 2.11 | 35 | - | yes | a binary state; on a short log, its cost grows faster than the log |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | 0.80 | 0.80 | 0.44 | - | 0.19 | 0.19 | 0.06 | 22 | 0.23 | yes | unguarded past Always |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | 0.36 | 0.36 | -0.01 | - | 0.09 | 0.09 | 0.01 | 22 | 0.26 | yes | over a wider window |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | 2.78 | 2.78 | 2.42 | - | 0.22 | 0.22 | 0.10 | 22 | 0.08 | yes | unguarded future Always |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | unmonitorable | - | - | - | 0.29 | 0.29 | 0.12 | 22 | - | yes | an equivalence |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | 0.51 | 0.51 | 0.12 | - | 0.15 | 0.15 | 0.01 | 22 | 0.29 | yes | the rewriter's freeze into a trigger |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | 0.92 | 0.92 | 0.53 | - | 0.16 | 0.16 | 0.03 | 22 | 0.18 | yes | and into a release |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 1.23 | 1.22 | 1.15 | - | 0.22 | 0.22 | 0.18 | 24 | 0.18 | yes | unary guard, bounded window of about 2000 A tuples |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | timeout | - | - | - | 0.15 | 0.15 | 0.12 | 40 | - | yes | unary guard, unbounded window |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | timeout | - | - | - | 0.19 | 0.19 | 0.15 | 40 | - | yes | the guard shares the window's second column |
| probe-once-eq | miss | `A(x,y) AND ONCE A(x,y)` | 0.88 | 0.88 | 0.82 | - | 0.14 | 0.14 | 0.11 | 35 | 0.16 | yes | control: the guard binds all of the window's columns |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | timeout | - | - | - | 0.19 | 0.19 | 0.15 | 45 | - | yes | unary guard, unbounded SINCE |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 1.03 | 1.03 | 0.96 | - | 0.19 | 0.19 | 0.16 | 25 | 0.19 | yes | unary guard, bounded future window |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | timeout | - | - | - | 0.16 | 0.16 | 0.12 | 40 | - | yes | the window bound by LET |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.01 | 23 | - | yes | linear transitive closure, a chain of 100 edges: 100 rounds, 5050 pairs |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.07 | 0.07 | 0.06 | 29 | - | yes | 200 edges |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.30 | 0.30 | 0.29 | 60 | - | yes | 400 edges, 80200 pairs |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.03 | 0.03 | 0.03 | 25 | - | yes | a random graph, 300 edges over 200 nodes |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.23 | 0.23 | 0.22 | 47 | - | yes | the left-recursive mirror, also linear |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.03 | 0.03 | 0.03 | 24 | - | yes | on the random graph |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.02 | 23 | - | yes | the closure by squaring, which the preparation evaluates as the linear closure |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.04 | 0.04 | 0.03 | 25 | - | yes | on the random graph |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.31 | 0.31 | 0.30 | 60 | - | yes | 400 edges |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.01 | 23 | - | yes | both orders swapped |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.81 | 0.80 | 0.69 | 114 | - | yes | a chain of 100 edges beside 100 000 disjoint ones: the linear closure's 100 rounds each scan the large base relation |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | unmonitorable | - | - | - | 1.99 | 1.99 | 1.99 | 300 | - | yes | control: not a composition, stays naive |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | unmonitorable | - | - | - | 1.33 | 1.33 | 1.32 | 232 | - | yes | control: three factors, stays naive |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | - | - | - | 0.30 | 0.30 | 0.29 | 56 | - | yes | a constant query: the whole closure is computed, then filtered |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | unmonitorable | - | - | - | 0.04 | 0.04 | 0.03 | 24 | - | yes | on the random graph |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | unmonitorable | - | - | - | 0.01 | 0.01 | 0.00 | 21 | - | yes | control: 3 edges per time point, the closure of each time point's own edges |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | unmonitorable | - | - | - | 0.48 | 0.48 | 0.48 | 40 | - | yes | reachability over all edges so far (600 by the end, over 600 nodes), recomputed at every time point |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | unmonitorable | - | - | - | 0.59 | 0.59 | 0.58 | 37 | - | yes | the same by squaring |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | unmonitorable | - | - | - | 0.03 | 0.02 | 0.01 | 23 | - | yes | single-source reachability on a chain of 4000 edges: 4000 rounds, each a one-tuple delta against the edge relation |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | unmonitorable | - | - | - | 0.02 | 0.02 | 0.01 | 23 | - | yes | the mirror: the edge relation is the first operand of the join |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | unmonitorable | - | - | - | 0.19 | 0.19 | 0.18 | 24 | - | yes | single-source reachability over a chain that grows by one edge per time point: the window is joined in every round |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | unmonitorable | - | - | - | 0.18 | 0.18 | 0.17 | 24 | - | yes | the same with the window bound by an outer LET |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | timeout | - | - | - | 1.01 | 1.01 | 0.86 | 23 | - | yes | the filter runs on each new A table, not on the window at every time point |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | timeout | - | - | - | 1.03 | 1.03 | 0.88 | 23 | - | yes | control: the comparison written inside by hand |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | timeout | - | - | - | 0.45 | 0.45 | 0.21 | 24 | - | yes | in a multiway conjunction |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 1.73 | 1.73 | 1.33 | - | 0.27 | 0.27 | 0.10 | 23 | 0.16 | yes | a unary left operand, a constant bound |
| cstr-until20 | base | `(C(x) UNTIL[0,20] A(x,y)) AND y < x` | 1.20 | 1.19 | 0.80 | - | 0.26 | 0.26 | 0.10 | 23 | 0.22 | yes | the future: filtered before it enters the Until's tables |
| cstr-burst-u5 | burst | `(A(x,y) UNTIL[0,5] B(x,y)) AND x < y` | 1.28 | 1.27 | 0.78 | - | 0.34 | 0.34 | 0.12 | 25 | 0.27 | yes | Until over many time points per timestamp |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | timeout | - | - | - | 0.15 | 0.15 | -0.00 | 22 | - | yes | the constant instantiates A: the window holds only A(5,y) |
| ceq-once50-in | base | `ONCE[0,50] (A(x,y) AND x = 5)` | 0.56 | 0.56 | 0.15 | - | 0.14 | 0.14 | -0.01 | 22 | 0.26 | yes | control: the equality written inside by hand |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 2.10 | 2.10 | 1.77 | - | 0.11 | 0.11 | 0.01 | 21 | 0.05 | yes | two equalities instantiate one predicate |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 2.01 | 2.01 | 1.61 | - | 0.16 | 0.16 | -0.00 | 22 | 0.08 | yes | into the right operand of a Since |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 2.36 | 2.36 | 1.92 | - | 0.13 | 0.13 | -0.01 | 22 | 0.06 | yes | the future: instantiated before it enters the window |
| ceq-join | base | `A(x,y) AND B(y,z) AND x = 5` | 0.53 | 0.53 | 0.11 | - | 0.23 | 0.23 | -0.00 | 22 | 0.43 | yes | in a multiway conjunction, into the predicate binding x |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | timeout | - | - | - | 0.17 | 0.17 | 0.02 | 22 | - | yes | an equality of two variables filters like x < y |
| state-flat | slow | `(ONCE[0,1000] A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.09 | 0.09 | 0.07 | 31 | - | yes | the window itself: 10 of its 10000 tuples change per time point, 2 events probe it |
| state-flat-f | fast | `(ONCE[0,4] A(x,y)) AND B(y,z)` | 2.81 | 2.81 | 2.57 | - | 0.40 | 0.40 | 0.27 | 26 | 0.14 | yes | a fifth of 1500 tuples changes, 300 events probe |
| state-flat-m | mid | `(ONCE[0,39] A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.43 | 0.43 | 0.39 | 29 | - | yes | in between: 100 of 4000 tuples change, 5 events probe |
| state-fraud | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.13 | 0.13 | 0.11 | 33 | - | yes | a LET whose two uses probe different columns |
| state-fraud-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | 4.54 | 4.54 | 4.30 | - | 0.55 | 0.55 | 0.41 | 27 | 0.12 | yes | the same, changing fast |
| state-fraud-m | mid | `LET r(x,y) = ONCE[0,39] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.52 | 0.52 | 0.48 | 29 | - | yes | the same, in between |
| state-ev | slow | `(EVENTUALLY[0,1000] A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.13 | 0.13 | 0.11 | 36 | - | yes | a future window |
| state-since | slow | `((NOT C(x)) SINCE[0,1000] A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.14 | 0.14 | 0.12 | 33 | - | yes | a window with removals by the left operand |
| state-or | slow | `((ONCE[0,1000] A(x,y)) OR A(y,x)) AND B(y,z)` | timeout | - | - | - | 0.10 | 0.10 | 0.09 | 30 | - | yes | a union of the window with a few events |
| state-or-f | fast | `((ONCE[0,4] A(x,y)) OR A(y,x)) AND B(y,z)` | 3.64 | 3.64 | 3.40 | - | 0.54 | 0.54 | 0.40 | 27 | 0.15 | yes | the same, changing fast |
| state-prev | slow | `(PREVIOUS ONCE[0,1000] A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.10 | 0.10 | 0.08 | 32 | - | yes | the window of the previous time point |
| state-sel | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN r(x,y) AND x < y AND B(y,z)` | timeout | - | - | - | 0.10 | 0.10 | 0.09 | 32 | - | yes | a comparison between the LET and the join |
| state-swap | slow | `LET r(y,x) = ONCE[0,1000] A(x,y) IN r(y,x) AND B(y,z)` | timeout | - | - | - | 0.10 | 0.10 | 0.08 | 31 | - | yes | a LET that permutes the window's columns |
| state-perm | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | timeout | - | - | - | 0.17 | 0.17 | 0.15 | 31 | - | yes | a use that permutes the LET's parameters: the bound variable is the first column |
| state-perm-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN EXISTS z. r(x,z) AND B(z,y)` | timeout | - | - | - | 0.67 | 0.66 | 0.52 | 28 | - | yes | the same, changing fast |
| state-both | slow | `LET r(x,y) = ONCE[0,200] A(x,y) IN (EXISTS z. r(x,z) AND B(z,y)) OR (EXISTS z. r(z,x) AND B(x,y))` | timeout | - | - | - | 0.18 | 0.18 | 0.16 | 30 | - | yes | uses in both orders |
| state-neg | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.11 | 0.11 | 0.09 | 31 | - | yes | an anti-join that removes few tuples, in the LET's body |
| state-neg-f | fast | `LET r(x,y) = (ONCE[0,4] A(x,y)) AND NOT C(x) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.54 | 0.54 | 0.41 | 27 | - | yes | the same, changing fast |
| state-negwin | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND NOT ONCE[0,20] C(x) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.13 | 0.12 | 0.11 | 31 | - | yes | an anti-join with a small window |
| state-negflat | slow | `(ONCE[0,1000] A(x,y)) AND NOT C(x) AND B(y,z)` | timeout | - | - | - | 0.09 | 0.09 | 0.07 | 31 | - | yes | the anti-join in the same conjunction as the join |
| state-semi | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) AND (ONCE[0,1000] C(x)) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.77 | 0.77 | 0.75 | 39 | - | yes | nested joins: two large windows in the LET's body |
| state-two | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] A(y,z))` | timeout | - | - | - | 0.89 | 0.88 | 0.87 | 28 | - | yes | two large windows joined: both sides are the result's size |
| state-two-f | fast | `(ONCE[0,4] A(x,y)) AND (ONCE[0,4] A(y,z))` | timeout | - | - | - | 0.89 | 0.89 | 0.82 | 28 | - | yes | the same, changing fast |
| state-three | slow | `(ONCE[0,300] A(x,y)) AND (ONCE[0,300] A(y,z)) AND B(z,w)` | timeout | - | - | - | 0.22 | 0.22 | 0.21 | 35 | - | yes | two large windows and a few events |
| state-tri | slow | `(ONCE[0,150] A(x,y)) AND (ONCE[0,150] B(y,z)) AND (ONCE[0,150] A(z,x))` | timeout | - | - | - | 0.61 | 0.61 | 0.59 | 33 | - | yes | a triangle over windows: the closing step probes two of them |
| state-letpast | slow | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT C(x))) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.09 | 0.09 | 0.07 | 31 | - | yes | a state kept by a recursive definition |
| state-letpast-m | mid | `LETPAST r(x,y) = A(x,y) OR (PREVIOUS (r(x,y) AND NOT B(x,x))) IN r(x,y) AND C(y)` | timeout | - | - | - | 0.30 | 0.30 | 0.27 | 51 | - | yes | the same with 100 insertions per time point |
| state-alt | alt | `(ONCE[0,49] A(x,y)) AND B(y,z)` | timeout | - | - | - | 1.00 | 1.00 | 0.93 | 38 | - | yes | 400 tuples enter at every second time point, none at the others |
| state-alt-idle | altidle | `LET r(x,y) = ONCE[0,49] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.54 | 0.54 | 0.48 | 38 | - | yes | the same with two uses and no event that probes them: an index is a pure loss |
| state-jitter | jitter | `LET r(x,y) = ONCE[0,33] A(x,y) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.42 | 0.42 | 0.37 | 24 | - | yes | the change varies around the rate at which an index pays |
| state-sat | satur | `(ONCE A(x,y)) AND B(y,z)` | timeout | - | - | - | 0.87 | 0.87 | 0.66 | 116 | - | yes | 300 tuples per time point that are nearly all in the window already |
| state-sat-semi | satur | `(ONCE A(x,y)) AND C(x)` | timeout | - | - | - | 0.80 | 0.80 | 0.59 | 122 | - | yes | the same, selected by an event |
| state-ex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y)) AND B(x,z)` | timeout | - | - | - | 0.16 | 0.16 | 0.14 | 32 | - | yes | the first column of a window: 10 of 3000 tuples change |
| state-notex | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | timeout | - | - | - | 0.16 | 0.16 | 0.14 | 33 | - | yes | the same, negated |
| state-notex-f | fast | `LET r(x,y) = ONCE[0,4] A(x,y) IN B(x,z) AND NOT (EXISTS y. r(x,y))` | 4.36 | 4.36 | 4.12 | - | 0.74 | 0.74 | 0.60 | 27 | 0.17 | yes | the same, changing fast |
| state-ex-sel | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN (EXISTS y. r(x,y) AND x < y) AND B(x,z)` | timeout | - | - | - | 0.16 | 0.16 | 0.15 | 33 | - | yes | the first column of the tuples that satisfy a comparison: a derived table of a derived table |
| state-assign | slow | `LET r(x,y) = ONCE[0,300] A(x,y) IN r(x,y) AND w = x + 1 AND B(w,z)` | timeout | - | - | - | 0.16 | 0.16 | 0.14 | 31 | - | yes | an assignment between the LET and the join |
| state-orwins | slow | `LET r(x,y) = (ONCE[0,1000] A(x,y)) OR (ONCE[0,450] B(x,y)) IN (r(x,y) AND B(x,z)) OR (r(x,y) AND B(y,z))` | timeout | - | - | - | 0.17 | 0.17 | 0.15 | 39 | - | yes | the union of two large windows, which the joins only look into |
| state-negwins | slow | `LET r(x,y) = (ONCE[0,800] A(x,y)) AND NOT ONCE[0,700] A(y,x) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.16 | 0.16 | 0.15 | 38 | - | yes | the same for the anti-join of two large windows |
| state-ornest | slow | `LET p(x,y) = ONCE[0,300] A(x,y) IN LET q(x,y) = (p(x,y) AND x < y) OR (p(x,y) AND y < x + 9) IN LET r(x,y) = (q(x,y) AND x < y + 7) OR (q(x,y) AND y < x + 5) IN r(x,y) AND B(y,z)` | timeout | - | - | - | 0.16 | 0.16 | 0.15 | 32 | - | yes | nested LETs with unions of large selections |
| state-orwhole | slow | `LET r(x,y) = (ONCE[0,150] A(x,y)) OR (ONCE[0,150] B(x,y)) IN (r(x,y) AND B(y,z)) OR (EXISTS c. (c <- CNT y; x r(x,y)) AND c > 2 AND B(x,y) AND z = c)` | timeout | - | - | - | timeout | - | - | - | - | yes | the union of two windows that an aggregation reads as a whole and a join looks into |
| state-idle-key | slow | `LET r(x,y) = ONCE[0,1000] A(x,y) IN (r(y,x) AND D(x,y,z)) OR (r(x,y) AND x < y AND D(y,z,x))` | timeout | - | - | - | 0.14 | 0.14 | 0.12 | 39 | - | yes | derived tables and no event that probes them |
