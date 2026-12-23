# Performance suite: verimon/old vs verimon vs verimon/main

349 formulas, 36 families; 3 runs of 3 repetitions (best of all), timeout 5 s per run, 2 workers; wall time 3110 s together.

## Floors and net times

A formula's floor is the CPU time of a formula that reads the same log and the events of the same predicates and outputs nothing; net = CPU time - floor is what its operators cost (net times below 0.05 s are mostly noise).

| floor | formula | verimon/old CPU s | verimon CPU s | verimon/main CPU s | formulas |
|---|---|---|---|---|---|
| floor~base~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.218 | 0.168 | 0.166 | 60 |
| floor~base~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.296 | 0.248 | 0.251 | 78 |
| floor~base~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.312 | 0.267 | 0.264 | 35 |
| floor~base~A+B+C+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.338 | 0.292 | 0.290 | 1 |
| floor~base~A+B+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.320 | 0.276 | 0.273 | 6 |
| floor~base~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.234 | 0.181 | 0.180 | 26 |
| floor~base~A+D | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.238 | 0.191 | 0.190 | 3 |
| floor~base~B | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.213 | 0.167 | 0.168 | 1 |
| floor~base~B+C | `(EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.232 | 0.183 | 0.181 | 10 |
| floor~base~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.153 | 0.103 | 0.100 | 12 |
| floor~base~D | `(EXISTS fv0, fv1, fv2. D(fv0, fv1, fv2) AND NOT (fv0 = fv0))` | 0.158 | 0.113 | 0.112 | 10 |
| floor~base~none | `FALSE` | 0.132 | 0.087 | 0.086 | 0 |
| floor~burst~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.301 | 0.245 | 0.244 | 11 |
| floor~burst~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.317 | 0.262 | 0.260 | 2 |
| floor~burst~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.239 | 0.183 | 0.182 | 1 |
| floor~burst~none | `FALSE` | 0.139 | 0.090 | 0.089 | 0 |
| floor~chain100~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 0.005 | 5 |
| floor~chain100~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~chain200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 0.006 | 1 |
| floor~chain200~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~chain4000~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.007 | 0.009 | 0.009 | 2 |
| floor~chain4000~none | `FALSE` | 0.005 | 0.006 | 0.006 | 0 |
| floor~chain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 0.005 | 4 |
| floor~chain400~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~dom1000~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.214 | 0.163 | 0.163 | 1 |
| floor~dom1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.292 | 0.243 | 0.239 | 3 |
| floor~dom1000~none | `FALSE` | 0.130 | 0.085 | 0.083 | 0 |
| floor~dom50~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.207 | 0.160 | 0.158 | 3 |
| floor~dom50~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.285 | 0.241 | 0.239 | 3 |
| floor~dom50~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.145 | 0.095 | 0.094 | 1 |
| floor~dom50~none | `FALSE` | 0.123 | 0.079 | 0.077 | 0 |
| floor~gchain400~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 2 |
| floor~gchain400~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~grow~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.004 | 0.006 | 0.006 | 3 |
| floor~grow~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~iso100k~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.112 | 0.104 | 0.103 | 1 |
| floor~iso100k~none | `FALSE` | 0.026 | 0.020 | 0.019 | 0 |
| floor~long~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.262 | 0.200 | 0.196 | 3 |
| floor~long~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.416 | 0.286 | 0.281 | 6 |
| floor~long~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.298 | 0.236 | 0.233 | 1 |
| floor~long~C | `(EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.216 | 0.150 | 0.148 | 2 |
| floor~long~none | `FALSE` | 0.178 | 0.116 | 0.115 | 0 |
| floor~miss~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.040 | 0.034 | 0.034 | 1 |
| floor~miss~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.054 | 0.048 | 0.047 | 1 |
| floor~miss~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.057 | 0.050 | 0.050 | 1 |
| floor~miss~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.043 | 0.037 | 0.036 | 4 |
| floor~miss~none | `FALSE` | 0.025 | 0.020 | 0.019 | 0 |
| floor~rand200~e | `(EXISTS fv0, fv1. e(fv0, fv1) AND NOT (fv0 = fv0))` | 0.003 | 0.005 | 0.005 | 4 |
| floor~rand200~none | `FALSE` | 0.003 | 0.005 | 0.005 | 0 |
| floor~rate10~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.062 | 0.051 | 0.050 | 1 |
| floor~rate10~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.083 | 0.071 | 0.071 | 2 |
| floor~rate10~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.089 | 0.078 | 0.078 | 1 |
| floor~rate10~none | `FALSE` | 0.042 | 0.030 | 0.030 | 0 |
| floor~rate20~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.153 | 0.129 | 0.126 | 4 |
| floor~rate20~none | `FALSE` | 0.072 | 0.049 | 0.049 | 0 |
| floor~rate80~A | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0))` | 0.433 | 0.331 | 0.331 | 1 |
| floor~rate80~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.596 | 0.502 | 0.502 | 2 |
| floor~rate80~none | `FALSE` | 0.253 | 0.162 | 0.161 | 0 |
| floor~tp1000~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.053 | 0.048 | 0.047 | 1 |
| floor~tp1000~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.043 | 0.037 | 0.037 | 2 |
| floor~tp1000~none | `FALSE` | 0.026 | 0.020 | 0.020 | 0 |
| floor~tp250~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.019 | 0.018 | 0.019 | 1 |
| floor~tp250~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.015 | 0.015 | 0.014 | 4 |
| floor~tp250~none | `FALSE` | 0.009 | 0.009 | 0.009 | 0 |
| floor~tp500~A+B | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0))` | 0.029 | 0.028 | 0.028 | 1 |
| floor~tp500~A+B+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0, fv1. B(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.031 | 0.029 | 0.029 | 3 |
| floor~tp500~A+C | `(EXISTS fv0, fv1. A(fv0, fv1) AND NOT (fv0 = fv0)) OR (EXISTS fv0. C(fv0) AND NOT (fv0 = fv0))` | 0.024 | 0.022 | 0.021 | 18 |
| floor~tp500~none | `FALSE` | 0.015 | 0.013 | 0.013 | 0 |

verimon/old: the floor is a median 76% of a formula's CPU time; more than half on 211 of 320 formulas, more than 80% on 151; the net time is at least 0.05 s on 249.

verimon: the floor is a median 68% of a formula's CPU time; more than half on 218 of 349 formulas, more than 80% on 135; the net time is at least 0.05 s on 255.

verimon/main: the floor is a median 63% of a formula's CPU time; more than half on 206 of 349 formulas, more than 80% on 132; the net time is at least 0.05 s on 251.

verimon/verimon/old: geometric mean of the net CPU times 0.85 over the 238 formulas with a net time of at least 0.05 s for both (median 0.99); of the floors, 0.91.

verimon/main/verimon/old: geometric mean of the net CPU times 0.92 over the 234 formulas with a net time of at least 0.05 s for both (median 0.98); of the floors, 0.91.

## verimon against verimon/old

| | verimon/old | verimon |
|---|---|---|
| ok | 320 | 349 |
| timeout | 5 | 0 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 320 formulas both finish: geometric mean of verimon/verimon/old = **0.81**, median 0.88, 309 where verimon is faster, 129 within 10%, 0 where verimon is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/verimon/old = **0.80**, median 0.88.
Peak RSS: geometric mean of verimon/verimon/old = **1.42**, median 1.56, 0 formulas where verimon needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.83 | 0.72 | 0.87 | 0.83 | 1.61 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.89 | 0.86 | 0.94 | 0.89 | 1.59 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.85 | 0.81 | 0.88 | 0.85 | 1.62 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.81 | 0.77 | 0.87 | 0.81 | 1.60 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.84 | 0.81 | 0.85 | 0.84 | 1.61 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.79 | 0.67 | 0.85 | 0.79 | 1.60 | 0 | 0 | 0 |
| once | 16 | 16 | 0.91 | 0.70 | 0.98 | 0.91 | 1.39 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.88 | 0.86 | 0.90 | 0.89 | 1.56 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.95 | 0.93 | 0.98 | 0.95 | 1.55 | 0 | 0 | 0 |
| since | 13 | 13 | 0.92 | 0.88 | 0.97 | 0.92 | 1.43 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.92 | 0.76 | 1.00 | 0.92 | 1.43 | 0 | 0 | 0 |
| until | 6 | 6 | 0.91 | 0.87 | 0.97 | 0.91 | 1.48 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.92 | 0.84 | 1.02 | 0.92 | 1.38 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.97 | 0.92 | 1.03 | 0.97 | 1.52 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.85 | 0.78 | 0.89 | 0.85 | 1.61 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.88 | 0.69 | 0.97 | 0.88 | 1.51 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.92 | 0.89 | 0.98 | 0.92 | 1.58 | 0 | 0 | 0 |
| let | 4 | 4 | 0.86 | 0.84 | 0.87 | 0.86 | 1.60 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.82 | 0.76 | 0.90 | 0.82 | 1.56 | 0 | 0 | 0 |
| long | 12 | 12 | 0.90 | 0.74 | 1.00 | 0.90 | 1.41 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.91 | 0.83 | 0.98 | 0.91 | 1.50 | 0 | 0 | 0 |
| match | 11 | 11 | 0.83 | 0.68 | 0.89 | 0.83 | 1.55 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.89 | 0.87 | 0.92 | 0.89 | 1.47 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.12 | 0.09 | 0.20 | 0.12 | 1.31 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.94 | 0.42 | 1.03 | 0.93 | 1.50 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.76 | 0.56 | 0.88 | 0.76 | 1.12 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.19 | 0.07 | 0.76 | 0.19 | 0.27 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.91 | 0.85 | 0.96 | 0.91 | 1.21 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.84 | 0.79 | 0.89 | 0.85 | 1.60 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.83 | 0.78 | 0.87 | 0.83 | 1.57 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.91 | 0.77 | 0.96 | 0.91 | 1.57 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.82 | 0.65 | 0.96 | 0.82 | 1.53 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.97 | 0.94 | 1.01 | 0.97 | 1.29 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.67 | 0.44 | 0.96 | 0.67 | 1.39 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.32 | 0.12 | 0.76 | 0.32 | 1.44 | 0 | 0 | 0 |

### Where verimon is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.03 | 0.03 | 1.03 |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | 0.85 | 0.88 | 1.03 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.36 | 1.39 | 1.02 |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 1.02 |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.17 | 0.17 | 1.01 |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.25 | 0.25 | 1.01 |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | 2.12 | 2.15 | 1.01 |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.17 | 0.17 | 1.01 |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | 0.21 | 0.21 | 1.01 |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 0.24 | 0.24 | 1.01 |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.14 | 0.14 | 1.00 |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | 1.25 | 1.25 | 1.00 |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 1.00 |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.58 | 1.57 | 1.00 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.40 | 1.39 | 1.00 |

### Where verimon is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon s | ratio |
|---|---|---|---|---|---|
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 2.96 | 0.20 | 0.07 |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.00 | 0.34 | 0.09 |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.03 | 0.37 | 0.09 |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 2.19 | 0.21 | 0.10 |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 2.23 | 0.22 | 0.10 |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.53 | 0.18 | 0.12 |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.31 | 0.19 | 0.14 |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 1.51 | 0.29 | 0.19 |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 2.06 | 0.41 | 0.20 |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.03 | 0.41 | 0.20 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.25 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.41 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.58 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.84 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.90 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.26 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.51 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.07 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.31 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.25 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.31 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.86 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 2.25 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.53 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.30 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.59 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.59 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.27 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.25 s |

## verimon/main against verimon/old

| | verimon/old | verimon/main |
|---|---|---|
| ok | 320 | 349 |
| timeout | 5 | 0 |
| refused | 0 | 0 |
| unmonitorable | 2 | 0 |
| error | 22 | 0 |

Over the 320 formulas both finish: geometric mean of verimon/main/verimon/old = **0.84**, median 0.88, 311 where verimon/main is faster, 127 within 10%, 0 where verimon/main is more than 2x slower, 0 more than 4x slower.

CPU time (user+sys, best of): geometric mean of verimon/main/verimon/old = **0.84**, median 0.88.
Peak RSS: geometric mean of verimon/main/verimon/old = **1.47**, median 1.55, 0 formulas where verimon/main needs more than 2x the memory.

Verdict disagreements: arel-5, arel-narrow, arel-b5

### By family

| family | n | both ok | geomean verimon/main/verimon/old | min | max | CPU | RSS | verimon/old timeouts | verimon/main timeouts | refused |
|---|---|---|---|---|---|---|---|---|---|---|
| join | 9 | 9 | 0.82 | 0.71 | 0.86 | 0.82 | 1.59 | 0 | 0 | 0 |
| join_scale | 5 | 5 | 0.87 | 0.85 | 0.88 | 0.87 | 1.57 | 0 | 0 | 0 |
| andnot | 8 | 8 | 0.85 | 0.80 | 0.87 | 0.85 | 1.59 | 0 | 0 | 0 |
| rel | 8 | 8 | 0.80 | 0.76 | 0.87 | 0.80 | 1.56 | 0 | 0 | 0 |
| or_exists | 6 | 6 | 0.83 | 0.80 | 0.86 | 0.83 | 1.58 | 0 | 0 | 0 |
| prevnext | 8 | 8 | 0.78 | 0.66 | 0.85 | 0.78 | 1.58 | 0 | 0 | 0 |
| once | 16 | 16 | 0.91 | 0.69 | 0.99 | 0.91 | 1.38 | 0 | 0 | 0 |
| once_exists | 5 | 5 | 0.87 | 0.85 | 0.88 | 0.87 | 1.55 | 0 | 0 | 0 |
| once_scale | 4 | 4 | 0.94 | 0.91 | 0.97 | 0.94 | 1.53 | 0 | 0 | 0 |
| since | 13 | 13 | 0.91 | 0.88 | 0.97 | 0.91 | 1.42 | 0 | 0 | 0 |
| eventually | 8 | 8 | 0.91 | 0.75 | 0.98 | 0.91 | 1.42 | 0 | 0 | 0 |
| until | 6 | 6 | 0.89 | 0.87 | 0.95 | 0.89 | 1.47 | 0 | 0 | 0 |
| burst | 9 | 9 | 0.91 | 0.83 | 1.01 | 0.91 | 1.37 | 0 | 0 | 0 |
| nested | 11 | 11 | 0.95 | 0.90 | 0.99 | 0.95 | 1.52 | 0 | 0 | 0 |
| agg | 8 | 8 | 0.84 | 0.78 | 0.88 | 0.84 | 1.60 | 0 | 0 | 0 |
| agg_once | 22 | 22 | 0.89 | 0.70 | 1.01 | 0.89 | 1.50 | 0 | 0 | 0 |
| agg_fut | 5 | 5 | 0.93 | 0.87 | 0.97 | 0.93 | 1.57 | 0 | 0 | 0 |
| let | 4 | 4 | 0.85 | 0.82 | 0.86 | 0.85 | 1.59 | 0 | 0 | 0 |
| wide | 8 | 8 | 0.81 | 0.75 | 0.88 | 0.81 | 1.55 | 0 | 0 | 0 |
| long | 12 | 12 | 0.89 | 0.74 | 0.97 | 0.89 | 1.40 | 0 | 0 | 0 |
| policy | 10 | 10 | 0.90 | 0.83 | 0.98 | 0.89 | 1.49 | 0 | 0 | 0 |
| match | 11 | 11 | 0.83 | 0.68 | 0.88 | 0.83 | 1.54 | 0 | 0 | 0 |
| andtrigger | 6 | 5 | 0.88 | 0.86 | 0.90 | 0.88 | 1.47 | 0 | 0 | 0 |
| andrelease | 8 | 3 | 0.12 | 0.08 | 0.21 | 0.12 | 1.29 | 4 | 0 | 0 |
| frz | 30 | 30 | 0.95 | 0.80 | 1.02 | 0.95 | 1.51 | 0 | 0 | 0 |
| frz_rw | 11 | 10 | 0.83 | 0.78 | 0.91 | 0.83 | 1.40 | 1 | 0 | 0 |
| restrict | 9 | 9 | 0.94 | 0.83 | 1.09 | 0.94 | 0.93 | 0 | 0 | 0 |
| past_inf | 5 | 5 | 0.90 | 0.84 | 0.95 | 0.90 | 1.19 | 0 | 0 | 0 |
| derived | 6 | 6 | 0.84 | 0.77 | 0.88 | 0.84 | 1.58 | 0 | 0 | 0 |
| terms | 10 | 10 | 0.82 | 0.77 | 0.85 | 0.82 | 1.55 | 0 | 0 | 0 |
| agg_more | 10 | 10 | 0.90 | 0.76 | 0.96 | 0.90 | 1.56 | 0 | 0 | 0 |
| vm_only | 16 | 16 | 0.82 | 0.64 | 0.94 | 0.82 | 1.52 | 0 | 0 | 0 |
| probe | 7 | 7 | 0.97 | 0.94 | 1.02 | 0.97 | 1.29 | 0 | 0 | 0 |
| letrec | 22 | 0 | - | - | - | - | - | 0 | 0 | 0 |
| cstr | 6 | 6 | 0.66 | 0.44 | 0.96 | 0.66 | 1.38 | 0 | 0 | 0 |
| ceq | 7 | 7 | 0.32 | 0.12 | 0.76 | 0.32 | 1.44 | 0 | 0 | 0 |

### Where verimon/main is slowest relative to verimon/old

| name | log | formula | verimon/old s | verimon/main s | ratio |
|---|---|---|---|---|---|
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 2.19 | 2.39 | 1.09 |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.25 | 0.25 | 1.02 |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.04 | 0.04 | 1.02 |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | 1.08 | 1.09 | 1.01 |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.03 | 0.03 | 1.01 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.36 | 1.37 | 1.01 |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 0.24 | 0.24 | 1.00 |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 1.00 |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | 0.21 | 0.21 | 1.00 |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.14 | 0.14 | 1.00 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.01 | 0.01 | 0.99 |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.17 | 0.17 | 0.99 |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.17 | 0.17 | 0.99 |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.99 |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | 1.67 | 1.66 | 0.99 |

### Where verimon/main is fastest relative to verimon/old

| name | log | formula | verimon/old s | verimon/main s | ratio |
|---|---|---|---|---|---|
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.00 | 0.34 | 0.08 |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.03 | 0.37 | 0.09 |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.53 | 0.18 | 0.12 |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.31 | 0.18 | 0.14 |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.03 | 0.42 | 0.21 |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 0.41 | 0.11 | 0.28 |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 0.52 | 0.17 | 0.32 |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 0.44 | 0.18 | 0.41 |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | 2.67 | 1.17 | 0.44 |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 0.45 | 0.28 | 0.63 |

### Timeouts, refusals and errors

| name | log | formula | verimon/old | verimon/main |
|---|---|---|---|---|
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | 0.25 s |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | 0.41 s |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | 0.58 s |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | 0.82 s |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | 0.87 s |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | 0.26 s |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | 0.50 s |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.07 s |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.30 s |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.24 s |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.04 s |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.31 s |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.02 s |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.85 s |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 2.24 s |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 1.58 s |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.29 s |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.01 s |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.58 s |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.59 s |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.03 s |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.27 s |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error: Fatal error: exception Failure("[Main.main] the verified parser rejects the formula") | 0.25 s |

## All formulas

Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.

| name | log | formula | verimon/old s | verimon/old CPU s | verimon/old net s | verimon/old MB | verimon s | verimon CPU s | verimon net s | verimon MB | verimon/main s | verimon/main CPU s | verimon/main net s | verimon/main MB | ratio | agree | why |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| join-both | base | `A(x,y) AND B(x,y)` | 0.30 | 0.30 | 0.01 | 13 | 0.26 | 0.26 | 0.01 | 21 | 0.25 | 0.25 | -0.00 | 21 | 0.85 | yes | equi-join on both columns: a set intersection |
| join-one | base | `A(x,y) AND B(y,z)` | 0.36 | 0.36 | 0.07 | 13 | 0.32 | 0.32 | 0.07 | 21 | 0.31 | 0.31 | 0.06 | 21 | 0.87 | yes | one shared column, the common case |
| join-swap | base | `A(x,y) AND B(y,x)` | 0.34 | 0.34 | 0.05 | 13 | 0.29 | 0.29 | 0.04 | 21 | 0.29 | 0.29 | 0.04 | 21 | 0.85 | yes | both columns shared, permuted: the index must reorder |
| join-first | base | `A(x,y) AND B(z,x)` | 0.42 | 0.41 | 0.12 | 13 | 0.35 | 0.35 | 0.10 | 21 | 0.35 | 0.35 | 0.10 | 21 | 0.84 | yes | shared column in different positions |
| join-chain3 | base | `A(x,y) AND B(y,z) AND C(z)` | 0.39 | 0.39 | 0.07 | 13 | 0.33 | 0.33 | 0.06 | 21 | 0.32 | 0.32 | 0.06 | 21 | 0.84 | yes | a chain closed by a unary filter |
| join-chain4 | base | `A(x,y) AND B(y,z) AND A(z,w) AND B(w,v)` | 0.39 | 0.39 | 0.10 | 13 | 0.34 | 0.34 | 0.09 | 21 | 0.34 | 0.34 | 0.08 | 21 | 0.86 | yes | four-way chain: the multi-way join |
| join-ternary | base | `A(x,y) AND D(y,z,w)` | 0.26 | 0.26 | 0.02 | 13 | 0.22 | 0.22 | 0.02 | 21 | 0.21 | 0.21 | 0.02 | 21 | 0.83 | yes | binary with ternary |
| join-self3 | base | `D(x,y,z) AND D(z,y,x)` | 0.17 | 0.17 | 0.02 | 13 | 0.13 | 0.13 | 0.01 | 20 | 0.12 | 0.12 | 0.01 | 20 | 0.72 | yes | ternary self-join, all columns permuted |
| join-star | base | `A(x,y) AND B(x,y) AND C(x) AND C(y)` | 0.32 | 0.32 | 0.00 | 13 | 0.27 | 0.27 | 0.00 | 21 | 0.26 | 0.26 | -0.00 | 21 | 0.85 | yes | intersection with unary filters on both columns |
| join-rate10 | rate10 | `A(x,y) AND B(y,z)` | 0.09 | 0.09 | 0.01 | 13 | 0.08 | 0.08 | 0.01 | 20 | 0.08 | 0.08 | 0.01 | 20 | 0.90 | yes | 10 events per predicate per time point |
| join-rate40 | base | `A(x,y) AND B(y,z)` | 0.37 | 0.37 | 0.07 | 13 | 0.32 | 0.32 | 0.07 | 21 | 0.32 | 0.32 | 0.06 | 21 | 0.88 | yes | 40 (the base log) |
| join-rate80 | rate80 | `A(x,y) AND B(y,z)` | 0.78 | 0.77 | 0.18 | 14 | 0.73 | 0.72 | 0.22 | 21 | 0.68 | 0.68 | 0.18 | 21 | 0.94 | yes | 80: result size grows with the square of the rate |
| join-dom50 | dom50 | `A(x,y) AND B(y,z)` | 0.39 | 0.39 | 0.11 | 13 | 0.35 | 0.35 | 0.11 | 21 | 0.35 | 0.34 | 0.10 | 21 | 0.89 | yes | small domain: many matches per key |
| join-dom1000 | dom1000 | `A(x,y) AND B(y,z)` | 0.35 | 0.35 | 0.06 | 13 | 0.30 | 0.30 | 0.06 | 21 | 0.30 | 0.29 | 0.06 | 21 | 0.86 | yes | large domain: few matches, more distinct keys |
| andnot-both | base | `A(x,y) AND NOT B(x,y)` | 0.34 | 0.34 | 0.05 | 13 | 0.30 | 0.30 | 0.05 | 22 | 0.30 | 0.29 | 0.04 | 21 | 0.86 | yes | difference on both columns |
| andnot-one | base | `A(x,y) AND NOT C(x)` | 0.28 | 0.28 | 0.05 | 13 | 0.23 | 0.23 | 0.05 | 21 | 0.23 | 0.23 | 0.05 | 21 | 0.81 | yes | anti-join on one column |
| andnot-swap | base | `A(x,y) AND NOT B(y,x)` | 0.38 | 0.38 | 0.08 | 13 | 0.33 | 0.33 | 0.08 | 21 | 0.33 | 0.33 | 0.08 | 21 | 0.87 | yes | permuted |
| andnot-exists | base | `A(x,y) AND NOT (EXISTS z. B(x,z))` | 0.41 | 0.41 | 0.11 | 13 | 0.36 | 0.35 | 0.11 | 21 | 0.36 | 0.35 | 0.10 | 21 | 0.86 | yes | projection, then anti-join |
| andnot-wide | base | `D(x,y,z) AND NOT A(x,y)` | 0.25 | 0.25 | 0.01 | 13 | 0.20 | 0.20 | 0.01 | 21 | 0.20 | 0.20 | 0.01 | 21 | 0.81 | yes | ternary minus binary |
| andnot-chain | base | `A(x,y) AND B(y,z) AND NOT A(z,x)` | 0.41 | 0.41 | 0.12 | 13 | 0.36 | 0.36 | 0.11 | 21 | 0.36 | 0.36 | 0.10 | 21 | 0.88 | yes | anti-join after a join |
| andnot-dom50 | dom50 | `A(x,y) AND NOT B(x,y)` | 0.33 | 0.33 | 0.05 | 13 | 0.29 | 0.29 | 0.04 | 21 | 0.28 | 0.28 | 0.04 | 21 | 0.86 | yes | small domain: most tuples are removed |
| andnot-dom1000 | dom1000 | `A(x,y) AND NOT B(x,y)` | 0.34 | 0.34 | 0.05 | 13 | 0.29 | 0.29 | 0.05 | 21 | 0.29 | 0.29 | 0.05 | 21 | 0.87 | yes | large domain: almost nothing is removed |
| rel-lt | base | `A(x,y) AND x < y` | 0.25 | 0.25 | 0.03 | 13 | 0.20 | 0.20 | 0.03 | 22 | 0.20 | 0.19 | 0.03 | 20 | 0.79 | yes | a filter that keeps half |
| rel-eq | base | `A(x,y) AND x = y` | 0.22 | 0.22 | 0.00 | 13 | 0.18 | 0.17 | 0.01 | 21 | 0.17 | 0.17 | 0.00 | 20 | 0.80 | yes | a filter that keeps almost nothing |
| rel-const | base | `A(x,y) AND x < 20` | 0.23 | 0.23 | 0.01 | 13 | 0.18 | 0.18 | 0.01 | 21 | 0.17 | 0.17 | 0.01 | 20 | 0.77 | yes | constant bound |
| rel-notlt | base | `A(x,y) AND NOT x < y` | 0.25 | 0.25 | 0.03 | 13 | 0.20 | 0.20 | 0.03 | 21 | 0.20 | 0.20 | 0.03 | 20 | 0.80 | yes | negated constraint |
| rel-assign | base | `A(x,y) AND z = x + y` | 0.30 | 0.29 | 0.07 | 13 | 0.24 | 0.24 | 0.07 | 22 | 0.24 | 0.24 | 0.07 | 20 | 0.80 | yes | an assignment adds a column |
| rel-assign2 | base | `A(x,y) AND B(y,z) AND w = x + z` | 0.38 | 0.37 | 0.08 | 13 | 0.33 | 0.33 | 0.08 | 21 | 0.33 | 0.32 | 0.07 | 21 | 0.87 | yes | assignment after a join |
| rel-joinlt | base | `A(x,y) AND B(y,z) AND x < z` | 0.37 | 0.37 | 0.07 | 13 | 0.32 | 0.32 | 0.07 | 21 | 0.31 | 0.31 | 0.06 | 21 | 0.86 | yes | constraint across a join |
| rel-two | base | `A(x,y) AND x < y AND y < 100` | 0.24 | 0.24 | 0.02 | 13 | 0.19 | 0.19 | 0.02 | 21 | 0.19 | 0.19 | 0.02 | 20 | 0.79 | yes | two constraints |
| or-plain | base | `A(x,y) OR B(x,y)` | 0.38 | 0.38 | 0.08 | 13 | 0.32 | 0.32 | 0.07 | 21 | 0.32 | 0.32 | 0.07 | 21 | 0.85 | yes | union |
| or-filtered | base | `(A(x,y) AND x < 100) OR (B(x,y) AND y < 100)` | 0.36 | 0.36 | 0.07 | 13 | 0.31 | 0.31 | 0.06 | 21 | 0.31 | 0.31 | 0.06 | 21 | 0.85 | yes | union of filtered operands |
| exists-one | base | `EXISTS y. A(x,y)` | 0.30 | 0.30 | 0.08 | 13 | 0.24 | 0.24 | 0.08 | 21 | 0.24 | 0.24 | 0.07 | 20 | 0.81 | yes | projection |
| exists-join | base | `(EXISTS x. A(x,y)) AND B(y,z)` | 0.34 | 0.34 | 0.05 | 13 | 0.29 | 0.29 | 0.04 | 21 | 0.29 | 0.29 | 0.04 | 21 | 0.85 | yes | projection feeding a join |
| exists-guard | base | `C(x) AND (EXISTS y. A(x,y) AND B(y,x))` | 0.36 | 0.36 | 0.05 | 13 | 0.30 | 0.30 | 0.04 | 22 | 0.30 | 0.30 | 0.04 | 21 | 0.85 | yes | quantifier over a join, guarded |
| exists-wide | base | `(EXISTS z. D(x,y,z)) AND NOT A(x,y)` | 0.27 | 0.26 | 0.03 | 13 | 0.22 | 0.22 | 0.03 | 21 | 0.21 | 0.21 | 0.02 | 21 | 0.82 | yes | projection of a ternary, then anti-join |
| prev-unary | base | `PREV[0,1] C(x)` | 0.16 | 0.16 | 0.01 | 13 | 0.11 | 0.11 | 0.01 | 20 | 0.11 | 0.11 | 0.01 | 19 | 0.67 | yes | one time point back |
| next-unary | base | `NEXT[0,1] C(x)` | 0.16 | 0.16 | 0.01 | 13 | 0.11 | 0.11 | 0.01 | 20 | 0.11 | 0.11 | 0.01 | 19 | 0.68 | yes | one time point ahead: a one-step buffer |
| prev-join | base | `A(x,y) AND PREV[0,1] B(x,y)` | 0.30 | 0.30 | 0.01 | 13 | 0.25 | 0.25 | 0.00 | 21 | 0.25 | 0.25 | -0.00 | 21 | 0.83 | yes | joined with the previous table |
| next-join | base | `A(x,y) AND NEXT[0,1] B(x,y)` | 0.30 | 0.30 | 0.01 | 13 | 0.25 | 0.25 | 0.00 | 21 | 0.25 | 0.25 | -0.00 | 21 | 0.84 | yes | joined with the next table |
| prev-first | base | `A(x,y) AND NOT PREV[0,1] A(x,y)` | 0.28 | 0.28 | 0.06 | 13 | 0.23 | 0.23 | 0.06 | 21 | 0.22 | 0.22 | 0.06 | 21 | 0.82 | yes | tuples new since the previous time point |
| prev-join3 | base | `A(x,y) AND PREV[0,1] (B(x,z) AND C(z))` | 0.33 | 0.33 | 0.02 | 13 | 0.28 | 0.28 | 0.02 | 21 | 0.28 | 0.28 | 0.02 | 21 | 0.85 | yes | Prev of a join |
| prev-burst | burst | `A(x,y) AND PREV[0,0] B(x,y)` | 0.31 | 0.31 | 0.01 | 13 | 0.25 | 0.25 | 0.01 | 21 | 0.25 | 0.25 | 0.01 | 21 | 0.82 | yes | previous time point with the same timestamp |
| next-burst | burst | `A(x,y) AND NEXT[0,0] B(x,y)` | 0.31 | 0.30 | 0.00 | 13 | 0.25 | 0.25 | 0.01 | 21 | 0.25 | 0.25 | 0.01 | 21 | 0.82 | yes | next time point with the same timestamp |
| once-raw0 | base | `ONCE[0,0] C(x)` | 0.18 | 0.18 | 0.03 | 13 | 0.12 | 0.12 | 0.02 | 20 | 0.12 | 0.12 | 0.02 | 20 | 0.70 | yes | the current time point only |
| once-raw5 | base | `ONCE[0,5] C(x)` | 0.23 | 0.23 | 0.07 | 13 | 0.17 | 0.17 | 0.07 | 21 | 0.17 | 0.17 | 0.07 | 21 | 0.76 | yes | unguarded, small predicate: the verdict is the window |
| once-raw20 | base | `ONCE[0,20] C(x)` | 0.28 | 0.28 | 0.12 | 13 | 0.22 | 0.22 | 0.11 | 21 | 0.22 | 0.21 | 0.11 | 21 | 0.79 | yes | window of 200 tuples, at most 200 distinct |
| once-g1 | base | `A(x,y) AND ONCE[0,1] B(x,y)` | 0.49 | 0.49 | 0.19 | 14 | 0.45 | 0.45 | 0.20 | 21 | 0.44 | 0.44 | 0.19 | 21 | 0.92 | yes | guarded: the window is probed, not printed |
| once-g5 | base | `A(x,y) AND ONCE[0,5] B(x,y)` | 0.58 | 0.58 | 0.28 | 14 | 0.55 | 0.55 | 0.30 | 22 | 0.54 | 0.54 | 0.29 | 22 | 0.96 | yes | 240 tuples in the window |
| once-g50 | base | `A(x,y) AND ONCE[0,50] B(x,y)` | 0.86 | 0.86 | 0.56 | 17 | 0.84 | 0.84 | 0.59 | 24 | 0.82 | 0.82 | 0.57 | 24 | 0.97 | yes | 2000 |
| once-g500 | base | `A(x,y) AND ONCE[0,500] B(x,y)` | 1.51 | 1.50 | 1.21 | 35 | 1.46 | 1.46 | 1.21 | 43 | 1.47 | 1.47 | 1.22 | 43 | 0.97 | yes | 20000: half of the 40000 possible tuples |
| once-g2000 | base | `A(x,y) AND ONCE[0,2000] B(x,y)` | 1.29 | 1.29 | 0.99 | 85 | 1.24 | 1.23 | 0.99 | 93 | 1.27 | 1.27 | 1.02 | 92 | 0.96 | yes | the window saturates: every tuple has been seen |
| once-first5 | base | `A(x,y) AND NOT ONCE[1,5] A(x,y)` | 0.55 | 0.55 | 0.33 | 14 | 0.51 | 0.51 | 0.34 | 22 | 0.51 | 0.51 | 0.34 | 22 | 0.93 | yes | first occurrence within the window |
| once-first50 | base | `A(x,y) AND NOT ONCE[1,50] A(x,y)` | 0.80 | 0.80 | 0.58 | 16 | 0.78 | 0.78 | 0.62 | 25 | 0.77 | 0.77 | 0.61 | 25 | 0.98 | yes |  |
| once-first500 | base | `A(x,y) AND NOT ONCE[1,500] A(x,y)` | 1.37 | 1.37 | 1.15 | 36 | 1.34 | 1.34 | 1.17 | 44 | 1.32 | 1.32 | 1.15 | 44 | 0.98 | yes |  |
| once-lb5 | base | `C(x) AND ONCE[5,25] A(x,y)` | 0.96 | 0.96 | 0.73 | 15 | 0.93 | 0.92 | 0.74 | 23 | 0.92 | 0.92 | 0.74 | 23 | 0.96 | yes | positive lower bound: entries wait before they count |
| once-lb500 | base | `C(x) AND ONCE[500,520] A(x,y)` | 0.88 | 0.88 | 0.64 | 26 | 0.86 | 0.86 | 0.67 | 34 | 0.86 | 0.86 | 0.68 | 34 | 0.97 | yes | a long wait, a short window |
| once-inf | base | `A(x,y) AND ONCE[0,*) B(x,y)` | 0.96 | 0.95 | 0.66 | 88 | 0.93 | 0.93 | 0.68 | 92 | 0.94 | 0.94 | 0.69 | 92 | 0.97 | yes | unbounded: the window only grows |
| once-infnot | base | `A(x,y) AND NOT ONCE[1,*) A(x,y)` | 0.82 | 0.82 | 0.60 | 79 | 0.75 | 0.75 | 0.58 | 89 | 0.75 | 0.75 | 0.59 | 89 | 0.92 | yes | first occurrence ever |
| once-half | base | `A(x,y) AND ONCE[0,50) B(x,y)` | 0.86 | 0.85 | 0.56 | 16 | 0.82 | 0.82 | 0.57 | 24 | 0.81 | 0.81 | 0.56 | 24 | 0.96 | yes | half-open interval |
| onceex-5 | base | `C(x) AND (EXISTS y. ONCE[0,5] A(x,y))` | 0.46 | 0.46 | 0.22 | 13 | 0.41 | 0.41 | 0.23 | 22 | 0.40 | 0.40 | 0.22 | 21 | 0.90 | yes | the window is projected before the guard applies |
| onceex-20 | base | `C(x) AND (EXISTS y. ONCE[0,20] A(x,y))` | 0.45 | 0.45 | 0.21 | 14 | 0.40 | 0.40 | 0.22 | 22 | 0.39 | 0.39 | 0.21 | 22 | 0.89 | yes |  |
| onceex-50 | base | `C(x) AND (EXISTS y. ONCE[0,50] A(x,y))` | 0.43 | 0.43 | 0.20 | 15 | 0.39 | 0.39 | 0.21 | 22 | 0.38 | 0.38 | 0.20 | 22 | 0.89 | yes |  |
| onceex-not5 | base | `C(x) AND NOT (EXISTS y. ONCE[1,5] A(x,y))` | 0.46 | 0.46 | 0.22 | 14 | 0.41 | 0.41 | 0.23 | 22 | 0.40 | 0.40 | 0.22 | 21 | 0.89 | yes | negated |
| onceex-not50 | base | `C(x) AND NOT (EXISTS y. ONCE[1,50] A(x,y))` | 0.43 | 0.43 | 0.20 | 15 | 0.37 | 0.37 | 0.19 | 22 | 0.37 | 0.37 | 0.19 | 22 | 0.86 | yes |  |
| once-rate10 | rate10 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.16 | 0.16 | 0.07 | 14 | 0.14 | 0.14 | 0.07 | 21 | 0.14 | 0.14 | 0.07 | 21 | 0.93 | yes | 200 tuples in the window |
| once-rate80 | rate80 | `A(x,y) AND ONCE[0,20] B(x,y)` | 1.59 | 1.58 | 0.99 | 16 | 1.53 | 1.53 | 1.03 | 24 | 1.54 | 1.53 | 1.03 | 24 | 0.96 | yes | 1600 |
| once-dom50 | dom50 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.68 | 0.68 | 0.39 | 15 | 0.66 | 0.66 | 0.42 | 23 | 0.65 | 0.65 | 0.41 | 23 | 0.98 | yes | 2500 possible tuples: the window nearly saturates |
| once-dom1000 | dom1000 | `A(x,y) AND ONCE[0,20] B(x,y)` | 0.67 | 0.67 | 0.38 | 15 | 0.63 | 0.63 | 0.38 | 23 | 0.62 | 0.62 | 0.38 | 23 | 0.93 | yes | a million possible: every tuple new |
| since-bb5 | base | `A(x,y) SINCE[0,5] B(x,y)` | 0.43 | 0.43 | 0.14 | 14 | 0.38 | 0.38 | 0.13 | 21 | 0.38 | 0.38 | 0.13 | 21 | 0.88 | yes | both binary: the left operand must hold at every time point |
| since-bb50 | base | `A(x,y) SINCE[0,50] B(x,y)` | 0.46 | 0.46 | 0.16 | 15 | 0.41 | 0.41 | 0.16 | 23 | 0.41 | 0.41 | 0.16 | 23 | 0.89 | yes |  |
| since-bb500 | base | `A(x,y) SINCE[0,500] B(x,y)` | 0.46 | 0.46 | 0.17 | 26 | 0.42 | 0.42 | 0.17 | 33 | 0.41 | 0.41 | 0.16 | 33 | 0.91 | yes |  |
| since-u5 | base | `B(x,y) AND (C(x) SINCE[0,5] A(x,y))` | 0.50 | 0.50 | 0.19 | 14 | 0.44 | 0.44 | 0.18 | 22 | 0.44 | 0.44 | 0.18 | 22 | 0.89 | yes | unary left operand |
| since-u50 | base | `B(x,y) AND (C(x) SINCE[0,50] A(x,y))` | 0.52 | 0.52 | 0.21 | 15 | 0.47 | 0.47 | 0.20 | 23 | 0.46 | 0.46 | 0.19 | 23 | 0.90 | yes |  |
| since-u500 | base | `B(x,y) AND (C(x) SINCE[0,500] A(x,y))` | 0.52 | 0.52 | 0.21 | 26 | 0.48 | 0.48 | 0.21 | 33 | 0.47 | 0.47 | 0.20 | 33 | 0.92 | yes |  |
| since-nu5 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,5] A(x,y))` | 0.78 | 0.78 | 0.46 | 14 | 0.74 | 0.74 | 0.47 | 22 | 0.73 | 0.73 | 0.46 | 22 | 0.95 | yes | negated unary left operand |
| since-nu50 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,50] A(x,y))` | 0.84 | 0.84 | 0.53 | 16 | 0.81 | 0.81 | 0.54 | 24 | 0.81 | 0.81 | 0.54 | 24 | 0.96 | yes |  |
| since-nu500 | base | `B(x,y) AND ((NOT C(x)) SINCE[0,500] A(x,y))` | 0.87 | 0.87 | 0.55 | 26 | 0.83 | 0.83 | 0.56 | 34 | 0.82 | 0.82 | 0.56 | 34 | 0.95 | yes |  |
| since-nb5 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,5] A(x,y))` | 0.73 | 0.73 | 0.41 | 14 | 0.69 | 0.69 | 0.42 | 22 | 0.68 | 0.68 | 0.42 | 22 | 0.95 | yes | negated binary left operand |
| since-nb20 | base | `C(x) AND ((NOT B(x,y)) SINCE[0,20] A(x,y))` | 1.12 | 1.12 | 0.81 | 15 | 1.09 | 1.09 | 0.82 | 23 | 1.09 | 1.09 | 0.82 | 23 | 0.97 | yes |  |
| since-lb | base | `A(x,y) SINCE[2,500] B(x,y)` | 0.52 | 0.52 | 0.22 | 26 | 0.48 | 0.48 | 0.23 | 33 | 0.48 | 0.48 | 0.23 | 33 | 0.92 | yes | positive lower bound |
| since-inf | base | `C(x) SINCE[5,*) A(x,y)` | 0.42 | 0.42 | 0.18 | 46 | 0.37 | 0.37 | 0.19 | 54 | 0.37 | 0.37 | 0.19 | 54 | 0.89 | yes | unbounded |
| ev-g1 | base | `A(x,y) AND EVENTUALLY[0,1] B(x,y)` | 0.48 | 0.48 | 0.19 | 14 | 0.44 | 0.44 | 0.20 | 22 | 0.44 | 0.44 | 0.19 | 21 | 0.92 | yes | one time point of delay |
| ev-g20 | base | `A(x,y) AND EVENTUALLY[0,20] B(x,y)` | 0.75 | 0.75 | 0.46 | 16 | 0.72 | 0.72 | 0.47 | 24 | 0.71 | 0.71 | 0.46 | 24 | 0.95 | yes | verdicts delayed by 20 time points |
| ev-g500 | base | `A(x,y) AND EVENTUALLY[0,500] B(x,y)` | 1.58 | 1.57 | 1.28 | 47 | 1.57 | 1.57 | 1.32 | 55 | 1.55 | 1.55 | 1.30 | 55 | 1.00 | yes | 500 time points buffered |
| ev-n1 | base | `A(x,y) AND NOT EVENTUALLY[0,1] B(x,y)` | 0.53 | 0.53 | 0.23 | 14 | 0.49 | 0.49 | 0.24 | 22 | 0.48 | 0.48 | 0.23 | 21 | 0.92 | yes | negated (the P2 shape) |
| ev-n20 | base | `A(x,y) AND NOT EVENTUALLY[0,20] B(x,y)` | 0.79 | 0.79 | 0.49 | 16 | 0.77 | 0.77 | 0.52 | 24 | 0.76 | 0.76 | 0.51 | 24 | 0.97 | yes |  |
| ev-n500 | base | `A(x,y) AND NOT EVENTUALLY[0,500] B(x,y)` | 1.57 | 1.57 | 1.27 | 48 | 1.54 | 1.54 | 1.29 | 56 | 1.53 | 1.53 | 1.28 | 56 | 0.98 | yes |  |
| ev-raw5 | base | `EVENTUALLY[0,5] C(x)` | 0.22 | 0.22 | 0.07 | 13 | 0.17 | 0.17 | 0.07 | 21 | 0.17 | 0.17 | 0.07 | 21 | 0.76 | yes | unguarded, small predicate |
| ev-exists20 | base | `C(x) AND (EXISTS y. EVENTUALLY[0,20] A(x,y))` | 0.45 | 0.45 | 0.22 | 14 | 0.40 | 0.40 | 0.21 | 22 | 0.39 | 0.39 | 0.21 | 22 | 0.87 | yes | quantifier over the future window |
| until-bb5 | base | `A(x,y) UNTIL[0,5] B(x,y)` | 0.44 | 0.44 | 0.15 | 14 | 0.40 | 0.39 | 0.15 | 22 | 0.39 | 0.39 | 0.14 | 22 | 0.89 | yes | both binary |
| until-bb50 | base | `A(x,y) UNTIL[0,50] B(x,y)` | 0.48 | 0.48 | 0.19 | 16 | 0.42 | 0.42 | 0.17 | 23 | 0.42 | 0.42 | 0.17 | 23 | 0.87 | yes |  |
| until-bb500 | base | `A(x,y) UNTIL[0,500] B(x,y)` | 0.48 | 0.48 | 0.19 | 30 | 0.44 | 0.44 | 0.19 | 38 | 0.43 | 0.43 | 0.18 | 37 | 0.90 | yes |  |
| until-u5 | base | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.45 | 0.45 | 0.14 | 14 | 0.40 | 0.40 | 0.13 | 22 | 0.40 | 0.39 | 0.13 | 22 | 0.89 | yes | unary left operand |
| until-u50 | base | `B(x,y) AND (C(x) UNTIL[0,50] A(x,y))` | 0.49 | 0.49 | 0.18 | 16 | 0.45 | 0.45 | 0.18 | 25 | 0.45 | 0.44 | 0.18 | 24 | 0.91 | yes |  |
| until-nu20 | base | `B(x,y) AND ((NOT C(x)) UNTIL[0,20] A(x,y))` | 0.85 | 0.85 | 0.54 | 16 | 0.83 | 0.83 | 0.56 | 24 | 0.81 | 0.81 | 0.55 | 24 | 0.97 | yes | negated unary left operand |
| burst-n0 | burst | `A(x,y) AND NOT EVENTUALLY[0,0] B(x,y)` | 0.72 | 0.72 | 0.42 | 17 | 0.70 | 0.70 | 0.45 | 26 | 0.69 | 0.69 | 0.45 | 26 | 0.96 | yes | the same timestamp only: 60 time points |
| burst-n2 | burst | `A(x,y) AND NOT EVENTUALLY[0,2] B(x,y)` | 0.99 | 0.98 | 0.68 | 23 | 0.96 | 0.96 | 0.71 | 32 | 0.95 | 0.95 | 0.71 | 30 | 0.97 | yes | 180 |
| burst-n10 | burst | `A(x,y) AND NOT EVENTUALLY[0,10] B(x,y)` | 1.36 | 1.36 | 1.06 | 43 | 1.39 | 1.39 | 1.15 | 46 | 1.37 | 1.37 | 1.13 | 47 | 1.02 | yes | 660 time points buffered under the conjunction |
| burst-p2 | burst | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,5] C(y)` | 0.32 | 0.32 | 0.08 | 17 | 0.27 | 0.27 | 0.09 | 25 | 0.27 | 0.27 | 0.08 | 25 | 0.84 | yes | the P2 policy shape |
| burst-u1 | burst | `A(x,y) UNTIL[0,1] B(x,y)` | 0.46 | 0.46 | 0.16 | 16 | 0.41 | 0.41 | 0.17 | 24 | 0.41 | 0.41 | 0.16 | 24 | 0.89 | yes | Until over 120 time points |
| burst-u5 | burst | `A(x,y) UNTIL[0,5] B(x,y)` | 0.46 | 0.46 | 0.16 | 20 | 0.41 | 0.41 | 0.17 | 28 | 0.41 | 0.41 | 0.16 | 28 | 0.90 | yes |  |
| burst-uu5 | burst | `B(x,y) AND (C(x) UNTIL[0,5] A(x,y))` | 0.49 | 0.49 | 0.17 | 24 | 0.44 | 0.44 | 0.18 | 34 | 0.44 | 0.44 | 0.18 | 33 | 0.91 | yes | unary left operand |
| burst-once5 | burst | `A(x,y) AND ONCE[0,5] B(x,y)` | 1.16 | 1.16 | 0.86 | 22 | 1.09 | 1.09 | 0.84 | 32 | 1.10 | 1.10 | 0.85 | 32 | 0.93 | yes | the past on the same log, for comparison |
| burst-p3 | burst | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.47 | 0.47 | 0.17 | 24 | 0.42 | 0.42 | 0.17 | 31 | 0.41 | 0.41 | 0.16 | 31 | 0.89 | yes | the P3 policy shape |
| nest-oo5 | base | `A(x,y) AND ONCE[0,5] (B(y,z) AND ONCE[0,5] C(z))` | 0.53 | 0.53 | 0.22 | 14 | 0.49 | 0.48 | 0.22 | 21 | 0.48 | 0.48 | 0.21 | 21 | 0.92 | yes | a window over a window |
| nest-oo20 | base | `A(x,y) AND ONCE[0,20] (B(y,z) AND ONCE[0,20] C(z))` | 1.23 | 1.23 | 0.92 | 15 | 1.22 | 1.22 | 0.95 | 23 | 1.19 | 1.19 | 0.93 | 23 | 0.99 | yes |  |
| nest-oo50 | base | `A(x,y) AND ONCE[0,50] (B(y,z) AND ONCE[0,20] C(z))` | 2.12 | 2.12 | 1.81 | 16 | 2.15 | 2.15 | 1.88 | 24 | 2.10 | 2.10 | 1.83 | 24 | 1.01 | yes |  |
| nest-oo500 | rate10 | `A(x,y) AND ONCE[0,500] (B(y,z) AND ONCE[0,20] C(z))` | 0.85 | 0.85 | 0.76 | 16 | 0.88 | 0.88 | 0.80 | 23 | 0.85 | 0.85 | 0.77 | 23 | 1.03 | yes | a long outer window, on the thin log |
| nest-eo | base | `A(x,y) AND EVENTUALLY[0,20] (B(x,z) AND ONCE[0,20] C(z))` | 1.25 | 1.25 | 0.94 | 15 | 1.24 | 1.24 | 0.97 | 24 | 1.21 | 1.21 | 0.95 | 24 | 0.99 | yes | future over past |
| nest-oe | base | `A(x,y) AND ONCE[0,20] (B(x,z) AND EVENTUALLY[0,20] C(z))` | 1.25 | 1.25 | 0.94 | 16 | 1.25 | 1.25 | 0.99 | 24 | 1.22 | 1.22 | 0.96 | 24 | 1.00 | yes | past over future |
| nest-so | base | `C(x) AND ((ONCE[0,20] A(x,y)) SINCE[0,20] B(x,y))` | 1.04 | 1.04 | 0.73 | 16 | 1.02 | 1.02 | 0.75 | 24 | 1.01 | 1.01 | 0.74 | 24 | 0.98 | yes | a window as the left operand of Since |
| nest-notso | base | `A(x,y) AND NOT ((B(x,y) SINCE[0,20] A(x,y)) AND ONCE[0,20] C(y))` | 0.58 | 0.58 | 0.27 | 14 | 0.54 | 0.54 | 0.27 | 22 | 0.53 | 0.53 | 0.27 | 22 | 0.93 | yes | negated Since |
| nest-notsince | base | `A(x,y) AND NOT (C(x) SINCE[0,20] B(x,y))` | 0.56 | 0.56 | 0.25 | 14 | 0.52 | 0.52 | 0.25 | 22 | 0.51 | 0.51 | 0.25 | 22 | 0.92 | yes | anti-join with a Since |
| nest-notuntil | base | `A(x,y) AND NOT (C(x) UNTIL[0,20] B(x,y))` | 0.55 | 0.55 | 0.24 | 15 | 0.51 | 0.51 | 0.25 | 23 | 0.51 | 0.51 | 0.25 | 23 | 0.94 | yes | anti-join with an Until |
| nest-pastfut | base | `A(x,y) AND (ONCE[0,20] B(x,y)) AND NOT (EVENTUALLY[0,20] B(x,y))` | 1.25 | 1.25 | 0.96 | 19 | 1.21 | 1.21 | 0.96 | 28 | 1.18 | 1.18 | 0.93 | 28 | 0.97 | yes | last occurrence: past and future together |
| agg-cnt | base | `r <- CNT y; x A(x,y)` | 0.35 | 0.35 | 0.13 | 13 | 0.30 | 0.30 | 0.14 | 21 | 0.30 | 0.30 | 0.13 | 21 | 0.86 | yes | grouped count, about 200 groups |
| agg-sum | base | `r <- SUM y; x A(x,y)` | 0.36 | 0.36 | 0.14 | 13 | 0.30 | 0.30 | 0.14 | 21 | 0.30 | 0.30 | 0.13 | 21 | 0.85 | yes |  |
| agg-min | base | `r <- MIN y; x A(x,y)` | 0.34 | 0.34 | 0.12 | 13 | 0.29 | 0.29 | 0.12 | 21 | 0.28 | 0.28 | 0.12 | 21 | 0.84 | yes |  |
| agg-max | base | `r <- MAX y; x A(x,y)` | 0.34 | 0.34 | 0.12 | 13 | 0.29 | 0.29 | 0.12 | 21 | 0.28 | 0.28 | 0.12 | 21 | 0.85 | yes |  |
| agg-avg | base | `r <- AVG y; x A(x,y)` | 0.46 | 0.45 | 0.24 | 14 | 0.40 | 0.40 | 0.23 | 22 | 0.39 | 0.39 | 0.23 | 22 | 0.88 | yes |  |
| agg-med | base | `r <- MED y; x A(x,y)` | 0.48 | 0.48 | 0.26 | 14 | 0.42 | 0.42 | 0.25 | 22 | 0.42 | 0.42 | 0.25 | 22 | 0.89 | yes | the median needs the whole group |
| agg-nogroup | base | `r <- CNT y A(x,y)` | 0.23 | 0.23 | 0.01 | 13 | 0.18 | 0.18 | 0.01 | 21 | 0.18 | 0.18 | 0.01 | 21 | 0.78 | yes | one group |
| agg-join | base | `r <- CNT z; x (A(x,y) AND B(y,z))` | 0.41 | 0.41 | 0.11 | 13 | 0.36 | 0.36 | 0.11 | 22 | 0.35 | 0.35 | 0.10 | 21 | 0.88 | yes | aggregation of a join |
| aggonce-cnt5 | base | `r <- CNT y; x ONCE[0,5] A(x,y)` | 0.68 | 0.68 | 0.46 | 14 | 0.63 | 0.63 | 0.46 | 22 | 0.63 | 0.63 | 0.46 | 22 | 0.93 | yes | grouped count of the window |
| aggonce-cnt50 | base | `r <- CNT y; x ONCE[0,50] A(x,y)` | 0.94 | 0.94 | 0.72 | 16 | 0.88 | 0.88 | 0.71 | 23 | 0.87 | 0.87 | 0.71 | 23 | 0.93 | yes |  |
| aggonce-cnt500 | base | `r <- CNT y; x ONCE[0,500] A(x,y)` | 1.33 | 1.33 | 1.12 | 31 | 1.26 | 1.26 | 1.09 | 39 | 1.29 | 1.29 | 1.12 | 39 | 0.94 | yes |  |
| aggonce-sum5 | base | `r <- SUM y; x ONCE[0,5] A(x,y)` | 0.69 | 0.69 | 0.47 | 14 | 0.62 | 0.62 | 0.45 | 22 | 0.62 | 0.62 | 0.45 | 22 | 0.91 | yes |  |
| aggonce-sum50 | base | `r <- SUM y; x ONCE[0,50] A(x,y)` | 0.95 | 0.95 | 0.73 | 16 | 0.86 | 0.86 | 0.69 | 24 | 0.87 | 0.87 | 0.70 | 24 | 0.91 | yes |  |
| aggonce-sum500 | base | `r <- SUM y; x ONCE[0,500] A(x,y)` | 1.36 | 1.36 | 1.14 | 31 | 1.31 | 1.31 | 1.14 | 39 | 1.29 | 1.29 | 1.12 | 39 | 0.96 | yes |  |
| aggonce-min5 | base | `r <- MIN y; x ONCE[0,5] A(x,y)` | 0.81 | 0.81 | 0.59 | 14 | 0.76 | 0.76 | 0.60 | 23 | 0.77 | 0.77 | 0.60 | 22 | 0.95 | yes | the extremum leaves with its tuple: an order per group |
| aggonce-min50 | base | `r <- MIN y; x ONCE[0,50] A(x,y)` | 1.09 | 1.08 | 0.87 | 17 | 1.03 | 1.03 | 0.87 | 25 | 1.03 | 1.03 | 0.87 | 25 | 0.95 | yes |  |
| aggonce-max50 | base | `r <- MAX y; x ONCE[0,50] A(x,y)` | 1.08 | 1.08 | 0.86 | 17 | 1.04 | 1.03 | 0.87 | 25 | 1.02 | 1.02 | 0.85 | 25 | 0.96 | yes |  |
| aggonce-avg5 | base | `r <- AVG y; x ONCE[0,5] A(x,y)` | 1.08 | 1.08 | 0.86 | 14 | 1.01 | 1.01 | 0.84 | 22 | 1.09 | 1.09 | 0.92 | 22 | 0.93 | yes |  |
| aggonce-avg50 | base | `r <- AVG y; x ONCE[0,50] A(x,y)` | 1.61 | 1.60 | 1.38 | 16 | 1.51 | 1.50 | 1.33 | 24 | 1.50 | 1.49 | 1.33 | 24 | 0.94 | yes |  |
| aggonce-med5 | base | `r <- MED y; x ONCE[0,5] A(x,y)` | 1.34 | 1.33 | 1.11 | 15 | 1.25 | 1.25 | 1.08 | 23 | 1.26 | 1.25 | 1.08 | 23 | 0.93 | yes |  |
| aggonce-med20 | base | `r <- MED y; x ONCE[0,20] A(x,y)` | 1.88 | 1.88 | 1.66 | 16 | 1.77 | 1.76 | 1.60 | 24 | 1.76 | 1.76 | 1.59 | 24 | 0.94 | yes |  |
| aggonce-c5 | base | `r <- CNT x ONCE[0,5] C(x)` | 0.19 | 0.19 | 0.04 | 13 | 0.13 | 0.13 | 0.03 | 21 | 0.13 | 0.13 | 0.03 | 21 | 0.69 | yes | closed left operand, no group: the fused window |
| aggonce-c50 | base | `r <- CNT x ONCE[0,50] C(x)` | 0.21 | 0.21 | 0.06 | 14 | 0.15 | 0.15 | 0.04 | 21 | 0.15 | 0.15 | 0.05 | 21 | 0.70 | yes |  |
| aggonce-c500 | base | `r <- CNT x ONCE[0,500] C(x)` | 0.21 | 0.21 | 0.05 | 16 | 0.15 | 0.15 | 0.04 | 24 | 0.15 | 0.15 | 0.05 | 23 | 0.71 | yes |  |
| aggonce-c2000 | base | `r <- CNT x ONCE[0,2000] C(x)` | 0.20 | 0.20 | 0.04 | 19 | 0.14 | 0.14 | 0.04 | 27 | 0.14 | 0.14 | 0.04 | 27 | 0.70 | yes |  |
| aggonce-wide | base | `r <- CNT z; x,y ONCE[0,5] D(x,y,z)` | 0.31 | 0.31 | 0.15 | 13 | 0.27 | 0.27 | 0.15 | 22 | 0.27 | 0.27 | 0.16 | 21 | 0.86 | yes | two group columns over a ternary window |
| aggonce-rate10 | rate10 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.35 | 0.35 | 0.28 | 14 | 0.32 | 0.32 | 0.27 | 22 | 0.32 | 0.32 | 0.27 | 22 | 0.94 | yes | the same sum as the rate and the domain grow |
| aggonce-rate80 | rate80 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.47 | 1.47 | 1.04 | 16 | 1.31 | 1.31 | 0.98 | 24 | 1.32 | 1.32 | 0.99 | 24 | 0.89 | yes |  |
| aggonce-dom50 | dom50 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 0.55 | 0.55 | 0.35 | 15 | 0.49 | 0.49 | 0.33 | 23 | 0.49 | 0.49 | 0.33 | 23 | 0.88 | yes | 50 groups, many tuples each |
| aggonce-dom1000 | dom1000 | `r <- SUM y; x ONCE[0,20] A(x,y)` | 1.72 | 1.72 | 1.51 | 15 | 1.67 | 1.67 | 1.50 | 23 | 1.67 | 1.66 | 1.50 | 23 | 0.97 | yes | up to 840 groups of one or two tuples |
| aggev-cnt5 | base | `r <- CNT y; x EVENTUALLY[0,5] A(x,y)` | 0.81 | 0.80 | 0.59 | 14 | 0.79 | 0.78 | 0.62 | 22 | 0.77 | 0.77 | 0.61 | 22 | 0.98 | yes | the window completes late |
| aggev-sum20 | base | `r <- SUM y; x EVENTUALLY[0,20] A(x,y)` | 1.03 | 1.02 | 0.80 | 15 | 0.98 | 0.98 | 0.81 | 23 | 1.00 | 0.99 | 0.83 | 23 | 0.95 | yes |  |
| aggguard-cnt | base | `A(x,y) AND (r <- CNT z; y B(y,z)) AND r < 3` | 0.48 | 0.47 | 0.18 | 13 | 0.43 | 0.42 | 0.18 | 22 | 0.41 | 0.41 | 0.16 | 21 | 0.89 | yes | aggregate joined and filtered |
| aggguard-sum | base | `C(x) AND (r <- SUM y; x ONCE[0,20] A(x,y)) AND r < 500` | 0.74 | 0.74 | 0.51 | 15 | 0.66 | 0.66 | 0.48 | 23 | 0.68 | 0.67 | 0.49 | 23 | 0.89 | yes | aggregate of a window, guarded |
| aggguard-not | base | `(r <- CNT y; x ONCE[0,20] A(x,y)) AND NOT C(x)` | 1.06 | 1.06 | 0.83 | 15 | 0.96 | 0.96 | 0.78 | 23 | 1.00 | 1.00 | 0.82 | 23 | 0.90 | yes | aggregate of a window, anti-joined |
| let-once | base | `LET P(x) = ONCE[0,50] C(x) IN A(x,y) AND P(x)` | 0.35 | 0.35 | 0.11 | 14 | 0.29 | 0.29 | 0.11 | 21 | 0.29 | 0.29 | 0.11 | 21 | 0.84 | yes | a window bound once, used as a predicate |
| let-twice | base | `LET Q(x,y) = A(x,y) AND B(y,x) IN Q(x,y) AND ONCE[0,50] Q(y,x)` | 0.35 | 0.35 | 0.05 | 13 | 0.30 | 0.30 | 0.05 | 22 | 0.30 | 0.30 | 0.05 | 21 | 0.86 | yes | one definition used twice, permuted |
| let-neg | base | `LET P(x) = C(x) AND NOT (EXISTS y. A(x,y)) IN B(x,y) AND P(x)` | 0.39 | 0.39 | 0.08 | 13 | 0.34 | 0.34 | 0.08 | 21 | 0.34 | 0.34 | 0.07 | 21 | 0.87 | yes | a negated definition |
| let-nested | base | `LET P(x,y) = A(x,y) AND NOT B(x,y) IN LET Q(x) = EXISTS y. P(x,y) IN C(x) AND Q(x)` | 0.41 | 0.41 | 0.10 | 13 | 0.36 | 0.36 | 0.09 | 21 | 0.36 | 0.36 | 0.09 | 21 | 0.87 | yes | two levels |
| wide-once5 | base | `D(x,y,z) AND ONCE[0,5] D(x,y,z)` | 0.24 | 0.24 | 0.08 | 13 | 0.19 | 0.19 | 0.08 | 21 | 0.18 | 0.18 | 0.07 | 21 | 0.79 | yes | three-column tuples in the window |
| wide-once50 | base | `D(x,y,z) AND ONCE[0,50] D(x,y,z)` | 0.29 | 0.29 | 0.13 | 14 | 0.24 | 0.24 | 0.12 | 22 | 0.23 | 0.23 | 0.12 | 22 | 0.82 | yes |  |
| wide-once500 | base | `D(x,y,z) AND ONCE[0,500] D(x,y,z)` | 0.41 | 0.40 | 0.25 | 20 | 0.35 | 0.35 | 0.24 | 28 | 0.36 | 0.36 | 0.25 | 28 | 0.87 | yes |  |
| wide-first | base | `D(x,y,z) AND NOT ONCE[1,50] D(x,y,z)` | 0.29 | 0.29 | 0.13 | 14 | 0.24 | 0.24 | 0.12 | 22 | 0.23 | 0.23 | 0.12 | 22 | 0.82 | yes | first occurrence of a ternary tuple |
| wide-ev | base | `D(x,y,z) AND EVENTUALLY[0,20] D(x,y,z)` | 0.26 | 0.26 | 0.10 | 14 | 0.21 | 0.21 | 0.10 | 22 | 0.21 | 0.21 | 0.10 | 21 | 0.81 | yes |  |
| wide-since | base | `D(x,y,z) SINCE[0,20] D(z,y,x)` | 0.21 | 0.21 | 0.05 | 13 | 0.16 | 0.16 | 0.05 | 21 | 0.16 | 0.16 | 0.04 | 21 | 0.76 | yes | Since with permuted ternary operands |
| wide-until | base | `D(x,y,z) UNTIL[0,20] D(z,y,x)` | 0.22 | 0.22 | 0.06 | 13 | 0.17 | 0.17 | 0.05 | 21 | 0.17 | 0.16 | 0.05 | 21 | 0.76 | yes |  |
| wide-oncejoin | base | `D(x,y,z) AND ONCE[0,50] (A(x,y) AND B(y,z))` | 0.48 | 0.48 | 0.16 | 14 | 0.43 | 0.43 | 0.16 | 22 | 0.42 | 0.42 | 0.15 | 22 | 0.90 | yes | a join inside the window |
| long-g10 | long | `A(x,y) AND ONCE[0,10] B(x,y)` | 0.58 | 0.58 | 0.16 | 13 | 0.52 | 0.52 | 0.23 | 21 | 0.51 | 0.51 | 0.23 | 21 | 0.90 | yes | 88 tuples in the window |
| long-g100 | long | `A(x,y) AND ONCE[0,100] B(x,y)` | 0.80 | 0.80 | 0.38 | 15 | 0.75 | 0.75 | 0.47 | 23 | 0.75 | 0.75 | 0.47 | 23 | 0.94 | yes | 808 |
| long-g1000 | long | `A(x,y) AND ONCE[0,1000] B(x,y)` | 1.40 | 1.40 | 0.98 | 23 | 1.37 | 1.37 | 1.09 | 31 | 1.34 | 1.34 | 1.06 | 31 | 0.98 | yes | 8008 |
| long-g10000 | long | `A(x,y) AND ONCE[0,10000] B(x,y)` | 1.40 | 1.40 | 0.98 | 88 | 1.39 | 1.39 | 1.11 | 96 | 1.33 | 1.33 | 1.05 | 96 | 1.00 | yes | 80008: twice the 40000 possible tuples |
| long-first100 | long | `A(x,y) AND NOT ONCE[1,100] A(x,y)` | 0.79 | 0.79 | 0.52 | 15 | 0.72 | 0.72 | 0.52 | 23 | 0.72 | 0.72 | 0.52 | 23 | 0.92 | yes |  |
| long-first10000 | long | `A(x,y) AND NOT ONCE[1,10000] A(x,y)` | 1.16 | 1.16 | 0.90 | 86 | 1.11 | 1.11 | 0.91 | 96 | 1.12 | 1.12 | 0.92 | 96 | 0.96 | yes |  |
| long-ev100 | long | `A(x,y) AND NOT EVENTUALLY[0,100] B(x,y)` | 0.91 | 0.91 | 0.49 | 15 | 0.86 | 0.86 | 0.57 | 24 | 0.85 | 0.85 | 0.57 | 23 | 0.94 | yes | 100 time points buffered |
| long-ev1000 | long | `A(x,y) AND NOT EVENTUALLY[0,1000] B(x,y)` | 1.56 | 1.56 | 1.15 | 28 | 1.53 | 1.53 | 1.25 | 37 | 1.51 | 1.51 | 1.23 | 37 | 0.98 | yes | 1000 |
| long-since100 | long | `C(x) SINCE[0,100] A(x,y)` | 0.47 | 0.47 | 0.17 | 14 | 0.39 | 0.39 | 0.15 | 22 | 0.39 | 0.39 | 0.15 | 22 | 0.83 | yes |  |
| long-cnt100 | long | `r <- CNT x ONCE[0,100] C(x)` | 0.34 | 0.34 | 0.13 | 14 | 0.25 | 0.25 | 0.10 | 22 | 0.25 | 0.25 | 0.10 | 21 | 0.74 | yes | the fused count over 400 tuples |
| long-cnt10000 | long | `r <- CNT x ONCE[0,10000] C(x)` | 0.32 | 0.32 | 0.11 | 28 | 0.24 | 0.24 | 0.09 | 34 | 0.24 | 0.24 | 0.09 | 33 | 0.74 | yes | over 40000 |
| long-sum100 | long | `r <- SUM y; x ONCE[0,100] A(x,y)` | 2.34 | 2.34 | 2.08 | 15 | 2.30 | 2.30 | 2.10 | 23 | 2.25 | 2.25 | 2.05 | 23 | 0.98 | yes | grouped sum over 800 tuples |
| pol-p2 | base | `(A(x,y) AND x < 100) AND NOT EVENTUALLY[0,6] C(y)` | 0.32 | 0.32 | 0.09 | 14 | 0.26 | 0.26 | 0.08 | 22 | 0.27 | 0.26 | 0.09 | 21 | 0.83 | yes | P2: no report within six seconds |
| pol-p3 | base | `A(x,y) AND x < 100 AND NOT ONCE[2,21] (EXISTS z. B(z,y))` | 0.48 | 0.48 | 0.18 | 14 | 0.44 | 0.44 | 0.19 | 22 | 0.43 | 0.43 | 0.18 | 22 | 0.91 | yes | P3: no earlier authorisation |
| pol-unmatched | base | `C(x) AND NOT (EXISTS y. ONCE[0,30] A(x,y) AND NOT ONCE[0,30] B(y,x))` | 1.07 | 1.06 | 0.75 | 17 | 1.04 | 1.04 | 0.77 | 24 | 1.02 | 1.02 | 0.76 | 24 | 0.97 | yes | an A without a matching B in the window |
| pol-chain | base | `A(x,y) AND (EXISTS z. ONCE[0,10] (B(y,z) AND NOT ONCE[0,5] C(z)))` | 0.64 | 0.64 | 0.33 | 14 | 0.59 | 0.59 | 0.32 | 22 | 0.58 | 0.58 | 0.32 | 22 | 0.92 | yes | a nested chain of conditions |
| pol-threshold | base | `(r <- CNT y; x ONCE[0,60] A(x,y)) AND 40 < r` | 0.58 | 0.58 | 0.36 | 16 | 0.51 | 0.51 | 0.34 | 25 | 0.51 | 0.50 | 0.34 | 25 | 0.87 | yes | a count over a window against a threshold |
| pol-sumfilter | base | `(r <- SUM y; x ONCE[0,60] A(x,y)) AND NOT C(x) AND 4000 < r` | 0.62 | 0.62 | 0.39 | 16 | 0.55 | 0.55 | 0.37 | 24 | 0.56 | 0.56 | 0.38 | 24 | 0.89 | yes | a sum over a window, anti-joined and thresholded |
| pol-repeat | base | `A(x,y) AND B(y,z) AND NOT ONCE[0,100] (A(x,y) AND B(y,z))` | 0.54 | 0.54 | 0.24 | 15 | 0.49 | 0.49 | 0.25 | 22 | 0.49 | 0.49 | 0.24 | 22 | 0.92 | yes | first occurrence of a joined pair |
| pol-sincefut | base | `A(x,y) AND ((NOT C(x)) SINCE[0,100] B(x,y)) AND NOT EVENTUALLY[0,10] C(y)` | 1.03 | 1.03 | 0.72 | 19 | 1.01 | 1.01 | 0.74 | 27 | 1.01 | 1.00 | 0.74 | 27 | 0.98 | yes | past and future conditions together |
| pol-sincefutb | burst | `A(x,y) AND ((NOT C(x)) SINCE[0,10] B(x,y)) AND NOT EVENTUALLY[0,3] C(y)` | 1.35 | 1.34 | 1.03 | 34 | 1.29 | 1.28 | 1.02 | 45 | 1.23 | 1.23 | 0.97 | 45 | 0.95 | yes | the same on the bursty log |
| pol-let | base | `LET Bad(x) = ONCE[0,50] (C(x) AND NOT PREV[0,1] C(x)) IN A(x,y) AND Bad(x) AND NOT Bad(y)` | 0.36 | 0.36 | 0.13 | 14 | 0.31 | 0.31 | 0.13 | 21 | 0.30 | 0.30 | 0.12 | 21 | 0.85 | yes | a Let-bound condition used positively and negatively |
| match-p1 | base | `A(x,y) AND MATCHP[0,10] B(x,y)?` | 0.31 | 0.31 | 0.01 | 13 | 0.26 | 0.26 | 0.01 | 21 | 0.26 | 0.26 | 0.01 | 21 | 0.84 | yes | a one-test past regex, guarded |
| match-p50 | base | `A(x,y) AND MATCHP[0,50] B(x,y)?` | 0.35 | 0.35 | 0.05 | 14 | 0.29 | 0.29 | 0.04 | 21 | 0.29 | 0.29 | 0.04 | 21 | 0.84 | yes | the same over a longer window |
| match-palt | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? + B(x,y)?)` | 0.39 | 0.39 | 0.10 | 14 | 0.34 | 0.34 | 0.09 | 21 | 0.34 | 0.34 | 0.09 | 21 | 0.87 | yes | a choice: two tables per step |
| match-pseq | base | `A(x,y) AND MATCHP[0,10] (A(x,y)? . B(x,y)?)` | 0.35 | 0.35 | 0.06 | 13 | 0.30 | 0.30 | 0.05 | 21 | 0.30 | 0.30 | 0.05 | 21 | 0.85 | yes | a concatenation: the derivative walks two states |
| match-pstar | base | `A(x,y) AND MATCHP[0,10] (B(x,y)? . (A(x,y)? . B(x,y)?)*)` | 0.45 | 0.45 | 0.15 | 13 | 0.38 | 0.38 | 0.13 | 21 | 0.38 | 0.38 | 0.12 | 21 | 0.85 | yes | a star: the derivative set grows |
| match-f1 | base | `A(x,y) AND MATCHF[0,10] B(x,y)?` | 0.34 | 0.34 | 0.04 | 14 | 0.28 | 0.28 | 0.03 | 22 | 0.29 | 0.29 | 0.03 | 22 | 0.84 | yes | the future twin, which buffers the window |
| match-falt | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? + B(x,y)?)` | 0.44 | 0.44 | 0.15 | 15 | 0.39 | 0.39 | 0.15 | 22 | 0.39 | 0.39 | 0.14 | 22 | 0.89 | yes | a choice in the future |
| match-fseq | base | `A(x,y) AND MATCHF[0,10] (A(x,y)? . B(x,y)?)` | 0.36 | 0.36 | 0.06 | 14 | 0.31 | 0.30 | 0.06 | 22 | 0.30 | 0.30 | 0.05 | 22 | 0.85 | yes | a concatenation in the future |
| match-fburst | burst | `A(x,y) AND MATCHF[0,3] B(x,y)?` | 0.64 | 0.64 | 0.34 | 20 | 0.55 | 0.55 | 0.31 | 28 | 0.55 | 0.55 | 0.31 | 28 | 0.87 | yes | the future regex on the bursty log |
| match-pnarrow | base | `C(x) AND MATCHP[0,20] (EXISTS y. A(x,y))?` | 0.32 | 0.32 | 0.09 | 13 | 0.26 | 0.26 | 0.08 | 21 | 0.26 | 0.26 | 0.08 | 21 | 0.81 | yes | the operand is narrower than the node's frame |
| match-pcnt | base | `r <- CNT x MATCHP[0,20] C(x)?` | 0.18 | 0.18 | 0.03 | 13 | 0.12 | 0.12 | 0.02 | 20 | 0.12 | 0.12 | 0.02 | 20 | 0.68 | yes | an aggregate over a past regex |
| atrig-5 | base | `A(x,y) AND (A(x,y) TRIGGER[1,5] B(x,y))` | 0.41 | 0.41 | 0.12 | 14 | 0.36 | 0.36 | 0.11 | 21 | 0.36 | 0.36 | 0.11 | 21 | 0.88 | yes | a short window, the trigger at the conjunct's frame |
| atrig-50 | base | `A(x,y) AND (A(x,y) TRIGGER[1,50] B(x,y))` | 0.43 | 0.43 | 0.13 | 15 | 0.38 | 0.38 | 0.13 | 23 | 0.37 | 0.37 | 0.12 | 23 | 0.87 | yes | a longer window |
| atrig-lb | base | `A(x,y) AND (A(x,y) TRIGGER[5,20] B(x,y))` | 0.62 | 0.62 | 0.32 | 14 | 0.57 | 0.56 | 0.32 | 23 | 0.55 | 0.55 | 0.30 | 23 | 0.92 | yes | a positive lower bound: the window starts empty |
| atrig-inf | base | `A(x,y) AND (A(x,y) TRIGGER[1,*) B(x,y))` | 0.42 | 0.42 | 0.13 | 47 | 0.38 | 0.38 | 0.13 | 55 | 0.37 | 0.37 | 0.12 | 55 | 0.89 | yes | unbounded |
| atrig-narrow | base | `A(x,y) AND (C(x) TRIGGER[1,10] (EXISTS y. B(x,y)))` | 0.45 | 0.45 | 0.13 | 14 | 0.39 | 0.39 | 0.12 | 22 | 0.39 | 0.39 | 0.12 | 22 | 0.87 | yes | the trigger narrower than the conjunct |
| atrig-hist | base | `A(x,y) AND PAST_ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.25 | 0.25 | 0.00 | 22 | 0.25 | 0.25 | -0.00 | 21 | - | yes | PAST_ALWAYS as a conjunct: the left operand B(x,y) AND FALSE |
| arel-5 | base | `A(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.03 | 4.03 | 3.73 | 17 | 0.37 | 0.37 | 0.12 | 22 | 0.37 | 0.37 | 0.12 | 22 | 0.09 | NO | the release twin of atrig-5 |
| arel-20 | base | `A(x,y) AND (A(x,y) RELEASE[1,20] B(x,y))` | timeout | - | - | - | 0.41 | 0.41 | 0.16 | 23 | 0.41 | 0.41 | 0.15 | 23 | - | yes | a longer window |
| arel-lb | base | `A(x,y) AND (A(x,y) RELEASE[5,20] B(x,y))` | timeout | - | - | - | 0.58 | 0.58 | 0.33 | 23 | 0.58 | 0.58 | 0.33 | 23 | - | yes | a positive lower bound |
| arel-narrow | base | `A(x,y) AND (C(x) RELEASE[1,10] (EXISTS y. B(x,y)))` | 2.03 | 2.03 | 1.72 | 17 | 0.41 | 0.41 | 0.15 | 22 | 0.42 | 0.42 | 0.15 | 22 | 0.20 | NO | the release narrower than the conjunct |
| arel-b5 | base | `B(x,y) AND (A(x,y) RELEASE[1,5] B(x,y))` | 4.00 | 4.00 | 3.70 | 17 | 0.34 | 0.34 | 0.10 | 22 | 0.34 | 0.34 | 0.09 | 22 | 0.09 | NO | releases that decide the verdict |
| arel-neg | base | `A(x,y) AND ((NOT B(x,y)) RELEASE[1,5] A(x,y))` | timeout | - | - | - | 0.84 | 0.83 | 0.59 | 99 | 0.82 | 0.82 | 0.57 | 99 | - | yes | a negated left operand through the freeze rewrite |
| arel-alpha | base | `(ONCE[0,20] A(x,y)) AND (A(x,y) RELEASE[1,5] B(x,y))` | timeout | - | - | - | 0.90 | 0.90 | 0.65 | 24 | 0.87 | 0.87 | 0.62 | 24 | - | yes | a temporal conjunct |
| arel-always | base | `A(x,y) AND ALWAYS[1,5] B(x,y)` | unmonitorable | - | - | - | 0.26 | 0.26 | 0.01 | 22 | 0.26 | 0.26 | 0.01 | 22 | - | yes | ALWAYS as a conjunct: the left operand B(x,y) AND FALSE (Rewriting.thy) |
| frz-now | tp500 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 20 | 0.02 | 0.02 | 0.00 | 20 | 0.91 | yes | no temporal operator under the freeze: the cost of FRZ itself |
| frz-once5 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,5] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 21 | 0.05 | 0.05 | 0.03 | 21 | 0.99 | yes | a past window over the frozen predicate |
| frz-once20 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.08 | 0.08 | 0.06 | 14 | 0.08 | 0.08 | 0.06 | 22 | 0.08 | 0.08 | 0.06 | 22 | 0.97 | yes | a wider one |
| frz-once100 | tp500 | `FRZ q(x) = C(x) IN ONCE[0,100] (A(x,y) AND q(x))` | 0.21 | 0.21 | 0.18 | 18 | 0.21 | 0.21 | 0.19 | 27 | 0.21 | 0.21 | 0.19 | 27 | 1.01 | yes | wider still |
| frz-onceinf | tp500 | `FRZ q(x) = C(x) IN ONCE[0,*) (A(x,y) AND q(x))` | 0.15 | 0.15 | 0.13 | 24 | 0.12 | 0.12 | 0.10 | 32 | 0.12 | 0.12 | 0.10 | 32 | 0.81 | yes | the unbounded past |
| frz-oncelb | tp500 | `FRZ q(x) = C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.06 | 0.06 | 0.04 | 22 | 0.06 | 0.06 | 0.04 | 22 | 1.00 | yes | a window that misses the current time point |
| frz-prev | tp500 | `FRZ q(x) = C(x) IN PREV[0,5] (A(x,y) AND q(x))` | 0.02 | 0.02 | 0.00 | 13 | 0.02 | 0.02 | -0.00 | 20 | 0.02 | 0.02 | 0.00 | 20 | 0.90 | yes | the previous time point |
| frz-sincelb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[2,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.01 | 14 | 0.04 | 0.04 | 0.01 | 22 | 0.04 | 0.04 | 0.01 | 21 | 0.95 | yes | a Since whose interval misses the current time point |
| frz-evlb | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[2,10] (A(x,y) AND q(x))` | 0.06 | 0.06 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 21 | 0.05 | 0.05 | 0.03 | 21 | 0.96 | yes | the future dual of frz-oncelb |
| frz-untillb | tp500 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[2,10] (A(x,y) AND q(x)))` | 0.03 | 0.03 | 0.00 | 13 | 0.03 | 0.03 | 0.00 | 21 | 0.03 | 0.03 | 0.00 | 20 | 0.95 | yes | and of frz-sincelb |
| frz-lagphi | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[2,10] (A(x,y) AND q(x))` | 0.08 | 0.08 | 0.06 | 16 | 0.08 | 0.08 | 0.05 | 24 | 0.08 | 0.08 | 0.06 | 24 | 0.97 | yes | a frozen formula that lags: the window is replayed |
| frz-neglag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.17 | 0.17 | 0.15 | 19 | 0.17 | 0.17 | 0.15 | 28 | 0.17 | 0.17 | 0.15 | 27 | 1.01 | yes | it lags, and the frozen predicate is negated: nothing to hoist |
| frz-sincelag | tp500 | `FRZ q(x) = EVENTUALLY[0,3] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.14 | 0.14 | 0.12 | 18 | 0.14 | 0.14 | 0.12 | 26 | 0.14 | 0.14 | 0.12 | 26 | 1.00 | yes | it lags, and the frozen predicate is the left operand of a Since |
| frz-neglag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN ONCE[0,5] (A(x,y) AND NOT q(x))` | 0.08 | 0.08 | 0.06 | 18 | 0.08 | 0.08 | 0.06 | 25 | 0.08 | 0.08 | 0.06 | 25 | 0.99 | yes | frz-neglag with a lag of 30 time points: many pending verdicts |
| frz-sincelag30 | tp500 | `FRZ q(x) = EVENTUALLY[0,30] C(x) IN (q(x) SINCE[0,4] A(x,y))` | 0.17 | 0.17 | 0.14 | 19 | 0.17 | 0.17 | 0.15 | 27 | 0.17 | 0.17 | 0.15 | 27 | 1.01 | yes | and frz-sincelag |
| frz-next | tp500 | `FRZ q(x) = C(x) IN NEXT[0,5] (A(x,y) AND q(x))` | 0.03 | 0.03 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 20 | 0.02 | 0.02 | 0.00 | 20 | 0.90 | yes | the next time point |
| frz-ev5 | tp500 | `FRZ q(x) = C(x) IN EVENTUALLY[0,5] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 21 | 0.05 | 0.05 | 0.03 | 21 | 0.99 | yes | a future window |
| frz-since | tp500 | `FRZ q(x) = C(x) IN (B(x,y) SINCE[0,10] (A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.01 | 14 | 0.04 | 0.04 | 0.01 | 22 | 0.04 | 0.04 | 0.01 | 21 | 0.96 | yes | the frozen predicate in Since's right operand |
| frz-until | tp250 | `FRZ q(x) = C(x) IN (B(x,y) UNTIL[0,5] (A(x,y) AND q(x)))` | 0.02 | 0.02 | 0.00 | 13 | 0.02 | 0.02 | 0.00 | 21 | 0.02 | 0.02 | 0.00 | 21 | 0.98 | yes | and in Until's |
| frz-tbody | tp250 | `FRZ q(x) = ONCE[0,10] C(x) IN ONCE[0,10] (A(x,y) AND q(x))` | 0.05 | 0.05 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.05 | 0.05 | 0.03 | 21 | 1.02 | yes | a temporal formula frozen |
| frz-nested | tp250 | `FRZ q(x) = C(x) IN FRZ r(y) = C(y) IN ONCE[0,10] (A(x,y) AND q(x) AND r(y))` | 0.03 | 0.03 | 0.02 | 13 | 0.03 | 0.03 | 0.02 | 21 | 0.03 | 0.03 | 0.02 | 21 | 1.03 | yes | two freezes, nested |
| frz-binary | tp500 | `FRZ q(x,y) = B(x,y) IN ONCE[0,10] (A(x,y) AND q(x,y))` | 0.06 | 0.06 | 0.03 | 14 | 0.05 | 0.05 | 0.03 | 22 | 0.05 | 0.05 | 0.03 | 22 | 0.98 | yes | a binary frozen predicate |
| frz-agg | tp500 | `FRZ q(x) = C(x) IN (r <- CNT y; x ONCE[0,10] (A(x,y) AND q(x)))` | 0.07 | 0.07 | 0.05 | 14 | 0.07 | 0.07 | 0.05 | 22 | 0.07 | 0.07 | 0.05 | 22 | 0.98 | yes | an aggregation over the frozen window |
| frz-exists | tp500 | `FRZ q(x) = C(x) IN EXISTS y. ONCE[0,10] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 21 | 0.04 | 0.04 | 0.02 | 21 | 0.96 | yes | a projection over it |
| frz-outer | tp500 | `C(x) AND (FRZ q(x) = C(x) IN ONCE[0,10] (EXISTS y. A(x,y) AND q(x)))` | 0.04 | 0.04 | 0.02 | 13 | 0.04 | 0.04 | 0.02 | 21 | 0.04 | 0.04 | 0.02 | 21 | 0.94 | yes | the freeze under a conjunction |
| frz-len250 | tp250 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.03 | 14 | 0.04 | 0.04 | 0.03 | 22 | 0.04 | 0.04 | 0.03 | 22 | 0.99 | yes | frz-once20 on 250 time points |
| frz-len1000 | tp1000 | `FRZ q(x) = C(x) IN ONCE[0,20] (A(x,y) AND q(x))` | 0.16 | 0.16 | 0.12 | 15 | 0.15 | 0.15 | 0.11 | 23 | 0.15 | 0.15 | 0.11 | 23 | 0.95 | yes | and on 1000 |
| frz-now250 | tp250 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.01 | 0.01 | -0.00 | 13 | 0.01 | 0.01 | -0.00 | 20 | 0.01 | 0.01 | -0.00 | 20 | 0.97 | yes | frz-now on 250 time points |
| frz-now1000 | tp1000 | `FRZ q(x) = C(x) IN (A(x,y) AND q(x))` | 0.04 | 0.04 | 0.00 | 13 | 0.04 | 0.04 | 0.00 | 20 | 0.04 | 0.04 | 0.00 | 20 | 0.87 | yes | and on 1000 |
| frz-relnest | base | `FRZ q(x) = C(x) IN ONCE[0,2] (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] (C(x) OR (q(x) RELEASE[0,2] C(x))))))` | 1.29 | 1.29 | 1.14 | 38 | 0.54 | 0.54 | 0.44 | 32 | 1.16 | 1.16 | 1.06 | 44 | 0.42 | yes | nested releases with 0 in their intervals below a freeze: the right operands are shared |
| frzrw-once | base | `C(x) AND ONCE[0,5] NOT B(x,x)` | 0.24 | 0.24 | 0.00 | 13 | 0.19 | 0.19 | 0.00 | 21 | 0.18 | 0.18 | 0.00 | 21 | 0.79 | yes | the guard frozen into a past window |
| frzrw-once20 | base | `C(x) AND ONCE[0,20] NOT B(x,x)` | 0.24 | 0.24 | 0.01 | 13 | 0.19 | 0.19 | 0.00 | 21 | 0.19 | 0.19 | 0.01 | 21 | 0.78 | yes | a wider one |
| frzrw-oncelb | base | `C(x) AND ONCE[2,10] NOT B(x,x)` | 0.42 | 0.41 | 0.18 | 22 | 0.37 | 0.37 | 0.18 | 24 | 0.36 | 0.36 | 0.18 | 24 | 0.88 | yes | a window that misses the current time point |
| frzrw-once2 | base | `A(x,y) AND ONCE[0,5] NOT B(x,y)` | 0.33 | 0.33 | 0.03 | 14 | 0.28 | 0.28 | 0.03 | 22 | 0.28 | 0.28 | 0.03 | 21 | 0.85 | yes | a binary guard |
| frzrw-sincer | base | `C(x) AND (C(x) SINCE[0,5] NOT B(x,x))` | 0.24 | 0.24 | 0.01 | 13 | 0.19 | 0.19 | 0.00 | 21 | 0.19 | 0.19 | 0.01 | 21 | 0.78 | yes | into Since's right operand |
| frzrw-sincelb | base | `C(x) AND ((EXISTS y. A(x,y)) SINCE[1,5] NOT B(x,x))` | 0.83 | 0.83 | 0.52 | 52 | 0.72 | 0.72 | 0.46 | 22 | 0.76 | 0.76 | 0.49 | 59 | 0.87 | yes | and with an interval that misses the current time point |
| frzrw-ev | base | `C(x) AND EVENTUALLY[0,5] NOT B(x,x)` | 0.25 | 0.25 | 0.01 | 13 | 0.20 | 0.20 | 0.01 | 22 | 0.19 | 0.19 | 0.01 | 21 | 0.79 | yes | into a future window |
| frzrw-untilr | base | `C(x) AND (C(x) UNTIL[0,5] NOT B(x,x))` | 0.25 | 0.25 | 0.02 | 13 | 0.20 | 0.20 | 0.01 | 21 | 0.20 | 0.19 | 0.01 | 21 | 0.79 | yes | into Until's right operand |
| frzrw-negs | base | `D(x,x,y) AND NOT ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,20] NOT B(x,y))` | 0.74 | 0.74 | 0.42 | 62 | 0.44 | 0.44 | 0.16 | 22 | 0.65 | 0.65 | 0.37 | 70 | 0.60 | yes | a rare guard outside a negated Since, whose left operand restricts the right one by NEXT |
| frzrw-ors | base | `D(x,x,x) AND (C(x) OR ((C(x) AND (EXISTS z. A(x,z))) SINCE[1,20] NOT B(x,x)))` | 0.68 | 0.68 | 0.34 | 20 | 0.38 | 0.38 | 0.09 | 22 | 0.58 | 0.58 | 0.29 | 28 | 0.56 | yes | and outside a disjunction |
| frzrw-large | base | `D(x,x,x) AND ((ONCE (EXISTS z. A(x,z))) SINCE[1,2] NOT B(x,x))` | timeout | - | - | - | 0.51 | 0.51 | 0.23 | 50 | 0.50 | 0.50 | 0.23 | 51 | - | yes | a rare guard outside a Since with a large left operand: frozen |
| rst-since1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y)` | 1.67 | 1.67 | 1.38 | 86 | 0.42 | 0.42 | 0.17 | 22 | 1.66 | 1.66 | 1.41 | 98 | 0.25 | yes | an interval without 0: the left operand restricts the right one, without a guard |
| rst-until1 | base | `(A(x,y) AND (EXISTS z. B(x,z))) UNTIL[1,20] NOT B(x,y)` | 1.20 | 1.19 | 0.90 | 15 | 0.38 | 0.38 | 0.13 | 22 | 1.17 | 1.17 | 0.92 | 24 | 0.32 | yes | and its future dual |
| rst-since1-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,3] NOT B(x,y))` | 2.96 | 2.96 | 2.81 | 142 | 0.20 | 0.20 | 0.07 | 22 | 2.89 | 2.89 | 2.76 | 102 | 0.07 | yes | below a past window, a frequent guard outside |
| rst-since1-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[1,5] NOT B(x,y))` | 2.18 | 2.18 | 1.86 | 147 | 0.48 | 0.48 | 0.20 | 22 | 1.93 | 1.93 | 1.65 | 171 | 0.22 | yes | and a rare guard outside |
| rst-since0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] NOT B(x,y))` | 2.19 | 2.18 | 2.03 | 126 | 0.21 | 0.21 | 0.08 | 22 | 2.39 | 2.30 | 2.17 | 100 | 0.10 | yes | an interval with 0: only distance 0 needs the frequent guard |
| rst-since0-r | base | `D(x,x,y) AND ONCE[0,5] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] NOT B(x,y))` | 2.06 | 2.05 | 1.73 | 155 | 0.41 | 0.41 | 0.14 | 22 | 1.72 | 1.71 | 1.44 | 156 | 0.20 | yes | and a rare guard outside |
| rst-since0-c | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,3] x > 100)` | 1.51 | 1.51 | 1.36 | 82 | 0.29 | 0.29 | 0.16 | 24 | 1.49 | 1.48 | 1.36 | 41 | 0.19 | yes | a comparison as the right operand |
| rst-since0-d | base | `D(x,x,y) AND ((A(x,y) AND (EXISTS z. B(x,z))) SINCE[0,5] x > 100)` | 0.56 | 0.56 | 0.24 | 26 | 0.43 | 0.43 | 0.15 | 22 | 0.49 | 0.48 | 0.21 | 33 | 0.76 | yes | and directly under a rare guard, where the split gains nothing |
| rst-until0-o | rate20 | `A(x,y) AND ONCE[0,1] ((A(x,y) AND (EXISTS z. B(x,z))) UNTIL[0,3] NOT B(x,y))` | 2.23 | 2.22 | 2.07 | 138 | 0.22 | 0.22 | 0.09 | 22 | 2.06 | 2.06 | 1.94 | 96 | 0.10 | yes | rst-since0-o with Until |
| inf-since | base | `A(x,y) SINCE[0,*) B(x,y)` | 0.43 | 0.43 | 0.13 | 46 | 0.38 | 0.38 | 0.13 | 54 | 0.38 | 0.38 | 0.13 | 54 | 0.89 | yes | unbounded Since |
| inf-sincelb | base | `A(x,y) SINCE[5,*) B(x,y)` | 0.40 | 0.40 | 0.11 | 47 | 0.36 | 0.36 | 0.11 | 54 | 0.36 | 0.36 | 0.11 | 54 | 0.90 | yes | with a lower bound |
| inf-negsince | base | `(NOT C(x)) SINCE[0,*) A(x,y)` | 1.32 | 1.31 | 1.08 | 81 | 1.27 | 1.27 | 1.08 | 84 | 1.25 | 1.25 | 1.07 | 84 | 0.96 | yes | with a negated left operand |
| inf-prev | base | `A(x,y) AND PREV[1,*) B(x,y)` | 0.30 | 0.30 | 0.01 | 13 | 0.26 | 0.26 | 0.01 | 22 | 0.25 | 0.25 | 0.00 | 21 | 0.85 | yes | Prev with an unbounded interval |
| inf-agg | base | `r <- CNT y; x ONCE[0,*) A(x,y)` | 1.02 | 1.02 | 0.80 | 86 | 0.98 | 0.97 | 0.81 | 94 | 0.95 | 0.95 | 0.78 | 94 | 0.95 | yes | an aggregation over the whole past |
| der-implies | base | `A(x,y) AND (C(x) IMPLIES B(x,y))` | 0.38 | 0.37 | 0.06 | 13 | 0.33 | 0.32 | 0.06 | 22 | 0.32 | 0.32 | 0.06 | 21 | 0.87 | yes | an implication under a guard |
| der-forall | base | `C(x) AND FORALL y. (A(x,y) IMPLIES y < 150)` | 0.30 | 0.30 | 0.06 | 13 | 0.24 | 0.24 | 0.06 | 21 | 0.24 | 0.24 | 0.06 | 21 | 0.80 | yes | a universal quantifier: an anti-join with a filter |
| der-true | base | `A(x,y) AND TRUE` | 0.25 | 0.25 | 0.03 | 13 | 0.20 | 0.19 | 0.03 | 21 | 0.19 | 0.19 | 0.02 | 21 | 0.79 | yes | a trivially true conjunct |
| der-false | base | `A(x,y) OR (FALSE AND B(x,y))` | 0.31 | 0.31 | 0.02 | 13 | 0.27 | 0.27 | 0.02 | 21 | 0.27 | 0.27 | 0.01 | 21 | 0.85 | yes | a trivially false disjunct |
| der-guardhist | base | `C(x) AND HISTORICALLY[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.53 | 0.53 | 0.22 | 14 | 0.47 | 0.47 | 0.20 | 21 | 0.46 | 0.46 | 0.20 | 21 | 0.88 | yes | a guarded past Always |
| der-guardalw | base | `C(x) AND ALWAYS[0,5] (EXISTS y. A(x,y) OR B(x,y))` | 0.54 | 0.54 | 0.23 | 14 | 0.48 | 0.48 | 0.21 | 22 | 0.48 | 0.47 | 0.21 | 22 | 0.89 | yes | a guarded future Always |
| term-mul | base | `A(x,y) AND z = x * y` | 0.29 | 0.29 | 0.07 | 13 | 0.24 | 0.24 | 0.07 | 21 | 0.24 | 0.24 | 0.07 | 20 | 0.83 | yes | multiplication |
| term-mod | base | `A(x,y) AND z = x MOD 7` | 0.28 | 0.28 | 0.07 | 13 | 0.23 | 0.23 | 0.07 | 21 | 0.23 | 0.23 | 0.07 | 20 | 0.82 | yes | remainder |
| term-div | base | `A(x,y) AND z = x / 3` | 0.29 | 0.29 | 0.07 | 13 | 0.24 | 0.23 | 0.07 | 21 | 0.23 | 0.23 | 0.07 | 20 | 0.82 | yes | division |
| term-neg | base | `A(x,y) AND z = -x` | 0.28 | 0.28 | 0.06 | 13 | 0.23 | 0.23 | 0.06 | 21 | 0.23 | 0.23 | 0.06 | 20 | 0.83 | yes | negation |
| term-i2f | base | `A(x,y) AND z = i2f(x)` | 0.36 | 0.36 | 0.15 | 13 | 0.32 | 0.32 | 0.15 | 21 | 0.31 | 0.31 | 0.14 | 21 | 0.87 | yes | to a float |
| term-f2i | base | `A(x,y) AND z = f2i(i2f(x) + 0.5)` | 0.28 | 0.28 | 0.07 | 13 | 0.24 | 0.23 | 0.07 | 21 | 0.24 | 0.24 | 0.07 | 21 | 0.83 | yes | float arithmetic and back |
| term-modfilt | base | `A(x,y) AND x MOD 10 = 0` | 0.23 | 0.23 | 0.01 | 13 | 0.18 | 0.18 | 0.01 | 21 | 0.18 | 0.18 | 0.01 | 20 | 0.78 | yes | a constraint over a term |
| term-chain | base | `A(x,y) AND z = x + y AND w = z * 2 AND w < 300` | 0.33 | 0.33 | 0.11 | 13 | 0.28 | 0.28 | 0.11 | 21 | 0.28 | 0.28 | 0.11 | 21 | 0.85 | yes | assignments feeding assignments and a filter |
| term-tp | base | `A(x,y) AND tp(i)` | 0.28 | 0.28 | 0.06 | 13 | 0.23 | 0.23 | 0.07 | 21 | 0.23 | 0.23 | 0.07 | 21 | 0.83 | yes | the time point as a column |
| term-ts | base | `A(x,y) AND ts(t) AND t MOD 10 = 0` | 0.27 | 0.27 | 0.05 | 13 | 0.22 | 0.21 | 0.05 | 21 | 0.21 | 0.21 | 0.05 | 21 | 0.80 | yes | the timestamp as a column, filtered |
| agg-avgonce | base | `r <- AVG y; x ONCE[0,20] A(x,y)` | 1.47 | 1.47 | 1.25 | 15 | 1.38 | 1.38 | 1.21 | 23 | 1.37 | 1.37 | 1.21 | 23 | 0.94 | yes | AVG over a past window |
| agg-medonce | base | `r <- MED y; x ONCE[0,50] A(x,y)` | 2.08 | 2.08 | 1.86 | 17 | 1.98 | 1.98 | 1.81 | 26 | 1.96 | 1.96 | 1.79 | 26 | 0.95 | yes | MED over a wide one |
| agg-since | base | `r <- CNT y; x (B(x,y) SINCE[0,10] A(x,y))` | 0.62 | 0.62 | 0.33 | 14 | 0.58 | 0.58 | 0.33 | 22 | 0.57 | 0.57 | 0.32 | 22 | 0.93 | yes | over a Since |
| agg-until | base | `r <- SUM y; x (B(x,y) UNTIL[0,5] A(x,y))` | 0.62 | 0.62 | 0.32 | 14 | 0.56 | 0.56 | 0.32 | 22 | 0.56 | 0.56 | 0.31 | 22 | 0.91 | yes | over an Until |
| agg-avgev | base | `r <- AVG y; x EVENTUALLY[0,20] A(x,y)` | 1.59 | 1.59 | 1.37 | 15 | 1.53 | 1.53 | 1.37 | 23 | 1.52 | 1.52 | 1.36 | 23 | 0.96 | yes | AVG over a future window |
| agg-minev | base | `r <- MIN y; x EVENTUALLY[0,20] A(x,y)` | 1.16 | 1.16 | 0.94 | 15 | 1.10 | 1.10 | 0.93 | 24 | 1.09 | 1.09 | 0.92 | 24 | 0.95 | yes | MIN over a future window |
| agg-nested | base | `s <- MAX r (r <- CNT y; x ONCE[0,10] A(x,y))` | 0.76 | 0.76 | 0.54 | 14 | 0.70 | 0.70 | 0.53 | 23 | 0.70 | 0.70 | 0.53 | 22 | 0.92 | yes | an aggregation of an aggregation |
| agg-exists | base | `r <- CNT x (EXISTS y. ONCE[0,10] A(x,y))` | 0.43 | 0.43 | 0.21 | 14 | 0.36 | 0.36 | 0.20 | 22 | 0.36 | 0.36 | 0.19 | 22 | 0.84 | yes | over a projected window |
| agg-empty | base | `r <- CNT y ONCE[0,5] (A(x,y) AND x < 0)` | 0.22 | 0.22 | 0.00 | 13 | 0.17 | 0.17 | 0.00 | 21 | 0.17 | 0.17 | 0.00 | 21 | 0.77 | yes | over an always empty table: the default value |
| agg-float | base | `r <- SUM z; x (A(x,y) AND z = i2f(y))` | 0.57 | 0.57 | 0.36 | 14 | 0.52 | 0.52 | 0.35 | 22 | 0.51 | 0.51 | 0.34 | 22 | 0.90 | yes | a sum of floats |
| trig-plain | base | `A(x,y) TRIGGER[0,5] B(x,y)` | 0.35 | 0.35 | 0.05 | 14 | 0.30 | 0.30 | 0.05 | 21 | 0.30 | 0.30 | 0.05 | 21 | 0.86 | yes | Trigger |
| trig-neg | base | `(NOT A(x,y)) TRIGGER[0,5] B(x,y)` | 0.38 | 0.38 | 0.08 | 14 | 0.32 | 0.32 | 0.08 | 21 | 0.32 | 0.32 | 0.07 | 21 | 0.86 | yes | with a negated left operand |
| trig-inf | base | `C(x) TRIGGER[0,*) (EXISTS y. B(x,y))` | 0.36 | 0.36 | 0.12 | 34 | 0.30 | 0.30 | 0.12 | 41 | 0.30 | 0.30 | 0.12 | 41 | 0.85 | yes | over the unbounded past |
| rel-plain | base | `A(x,y) RELEASE[0,5] B(x,y)` | 0.32 | 0.32 | 0.02 | 14 | 0.27 | 0.27 | 0.02 | 21 | 0.26 | 0.26 | 0.01 | 21 | 0.85 | yes | Release |
| rel-neg | base | `(NOT A(x,y)) RELEASE[0,5] B(x,y)` | 0.40 | 0.40 | 0.11 | 14 | 0.36 | 0.36 | 0.11 | 21 | 0.36 | 0.36 | 0.10 | 21 | 0.89 | yes | with a negated left operand |
| lp-reach | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,*) r(y) AND A(y,x)) IN r(x)` | 0.26 | 0.26 | 0.02 | 13 | 0.20 | 0.20 | 0.02 | 21 | 0.20 | 0.20 | 0.02 | 21 | 0.80 | yes | recursion through the past: reachability along A |
| lp-reach5 | base | `LETPAST r(x) = C(x) OR (EXISTS y. PREV[0,5] r(y) AND A(y,x)) IN r(x)` | 0.26 | 0.26 | 0.02 | 13 | 0.20 | 0.20 | 0.02 | 21 | 0.20 | 0.20 | 0.02 | 21 | 0.79 | yes | with a bounded step |
| lp-once | base | `LETPAST r(x) = C(x) OR (EXISTS y. ONCE[1,5] r(y) AND A(y,x)) IN r(x)` | 0.40 | 0.40 | 0.17 | 14 | 0.35 | 0.35 | 0.17 | 22 | 0.35 | 0.35 | 0.17 | 21 | 0.87 | yes | through a window |
| lp-count | base | `LETPAST r(x) = C(x) OR PREV[0,*) (r(x) AND NOT (EXISTS y. B(x,y))) IN r(x)` | 0.36 | 0.36 | 0.13 | 13 | 0.31 | 0.31 | 0.12 | 22 | 0.30 | 0.30 | 0.12 | 21 | 0.85 | yes | a state kept until B resets it |
| lp-chain | tp1000 | `LETPAST r(x,y) = A(x,y) OR (PREV[0,1] r(x,y) AND NOT B(x,y)) IN r(x,y)` | 2.05 | 2.05 | 2.00 | 30 | 1.96 | 1.96 | 1.91 | 34 | 1.92 | 1.92 | 1.87 | 38 | 0.96 | yes | a binary state; on a short log, its cost grows faster than the log |
| der-hist5 | dom50 | `HISTORICALLY[0,5] (EXISTS y. A(x,y))` | 0.29 | 0.29 | 0.09 | 13 | 0.24 | 0.24 | 0.08 | 21 | 0.24 | 0.24 | 0.08 | 21 | 0.82 | yes | unguarded past Always |
| der-hist20 | dom50 | `HISTORICALLY[0,20] C(x)` | 0.15 | 0.15 | 0.00 | 13 | 0.10 | 0.10 | 0.00 | 21 | 0.10 | 0.10 | 0.00 | 21 | 0.65 | yes | over a wider window |
| der-always5 | dom50 | `ALWAYS[0,5] (EXISTS y. A(x,y))` | 0.30 | 0.30 | 0.09 | 13 | 0.25 | 0.25 | 0.09 | 21 | 0.24 | 0.24 | 0.09 | 21 | 0.83 | yes | unguarded future Always |
| der-equiv | base | `A(x,y) AND (C(x) EQUIV C(y))` | 0.40 | 0.40 | 0.16 | 13 | 0.30 | 0.30 | 0.12 | 22 | 0.34 | 0.34 | 0.16 | 21 | 0.75 | yes | an equivalence |
| vm-frztrig | base | `C(x) AND (NOT B(x,x) TRIGGER[0,5] C(x))` | 0.25 | 0.25 | 0.02 | 13 | 0.20 | 0.20 | 0.01 | 21 | 0.19 | 0.19 | 0.01 | 21 | 0.78 | yes | the rewriter's freeze into a trigger |
| vm-frzrel | base | `C(x) AND (NOT B(x,x) RELEASE[0,5] C(x))` | 0.26 | 0.26 | 0.03 | 13 | 0.21 | 0.21 | 0.02 | 21 | 0.21 | 0.21 | 0.02 | 21 | 0.80 | yes | and into a release |
| probe-once50-c | miss | `C(x) AND ONCE[0,50] A(x,y)` | 0.24 | 0.24 | 0.20 | 17 | 0.24 | 0.24 | 0.21 | 25 | 0.24 | 0.24 | 0.21 | 24 | 1.01 | yes | unary guard, bounded window of about 2000 A tuples |
| probe-once-c | miss | `C(x) AND ONCE A(x,y)` | 0.15 | 0.14 | 0.10 | 31 | 0.14 | 0.14 | 0.10 | 39 | 0.14 | 0.14 | 0.10 | 39 | 0.94 | yes | unary guard, unbounded window |
| probe-once-b | miss | `B(y,z) AND ONCE A(x,y)` | 0.17 | 0.17 | 0.11 | 34 | 0.17 | 0.16 | 0.12 | 40 | 0.16 | 0.16 | 0.12 | 40 | 0.99 | yes | the guard shares the window's second column |
| probe-once-eq | miss | `A(x,y) AND ONCE A(x,y)` | 0.13 | 0.13 | 0.09 | 27 | 0.13 | 0.13 | 0.09 | 34 | 0.13 | 0.12 | 0.09 | 34 | 0.94 | yes | control: the guard binds all of the window's columns |
| probe-since-c | miss | `C(x) AND ((NOT B(x,y)) SINCE A(x,y))` | 0.17 | 0.17 | 0.12 | 37 | 0.17 | 0.17 | 0.12 | 43 | 0.17 | 0.17 | 0.12 | 43 | 0.97 | yes | unary guard, unbounded SINCE |
| probe-ev50-c | miss | `C(x) AND EVENTUALLY[0,50] A(x,y)` | 0.25 | 0.25 | 0.20 | 17 | 0.25 | 0.25 | 0.21 | 25 | 0.25 | 0.25 | 0.22 | 25 | 1.01 | yes | unary guard, bounded future window |
| probe-let-c | miss | `LET P(x,y) = ONCE A(x,y) IN C(x) AND P(x,y)` | 0.14 | 0.14 | 0.10 | 31 | 0.14 | 0.14 | 0.10 | 37 | 0.14 | 0.14 | 0.10 | 37 | 0.95 | yes | the window bound by LET |
| lr-tc-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.01 | 22 | 0.02 | 0.02 | 0.02 | 22 | - | yes | linear transitive closure, a chain of 100 edges: 100 rounds, 5050 pairs |
| lr-tc-c200 | chain200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.07 | 0.07 | 0.06 | 29 | 0.07 | 0.07 | 0.06 | 29 | - | yes | 200 edges |
| lr-tc-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.31 | 0.31 | 0.30 | 61 | 0.30 | 0.30 | 0.30 | 61 | - | yes | 400 edges, 80200 pairs |
| lr-tc-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 24 | 0.04 | 0.04 | 0.03 | 24 | - | yes | a random graph, 300 edges over 200 nodes |
| lr-tcl-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.25 | 0.25 | 0.24 | 50 | 0.24 | 0.24 | 0.24 | 49 | - | yes | the left-recursive mirror, also linear |
| lr-tcl-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. e(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.03 | 0.03 | 0.03 | 23 | 0.03 | 0.03 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc2-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.02 | 22 | 0.02 | 0.02 | 0.02 | 22 | - | yes | the closure by squaring, which the preparation evaluates as the linear closure |
| lr-tc2-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.04 | 0.04 | 0.03 | 24 | 0.04 | 0.04 | 0.03 | 24 | - | yes | on the random graph |
| lr-tc2-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.31 | 0.31 | 0.30 | 62 | 0.31 | 0.31 | 0.30 | 62 | - | yes | 400 edges |
| lr-tc2r-c100 | chain100 | `LETREC tc(x, y) = (EXISTS z. tc(z, y) AND tc(x, z)) OR e(x, y) IN tc(x, y)` | error | - | - | - | 0.02 | 0.02 | 0.01 | 22 | 0.02 | 0.02 | 0.02 | 22 | - | yes | both orders swapped |
| lr-tc2-iso | iso100k | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)` | error | - | - | - | 0.86 | 0.86 | 0.76 | 120 | 0.85 | 0.85 | 0.75 | 118 | - | yes | a chain of 100 edges beside 100 000 disjoint ones: the linear closure's 100 rounds each scan the large base relation |
| lr-cosucc-c100 | chain100 | `LETREC p(x, y) = e(x, y) OR (EXISTS z. p(x, z) AND p(y, z)) IN p(x, y)` | error | - | - | - | 2.25 | 2.24 | 2.24 | 319 | 2.24 | 2.24 | 2.23 | 319 | - | yes | control: not a composition, stays naive |
| lr-tc3-c100 | chain100 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z, w. tc(x, z) AND tc(z, w) AND tc(w, y)) IN tc(x, y)` | error | - | - | - | 1.53 | 1.53 | 1.52 | 211 | 1.58 | 1.57 | 1.57 | 182 | - | yes | control: three factors, stays naive |
| lr-const-c400 | chain400 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.30 | 0.30 | 0.29 | 56 | 0.29 | 0.29 | 0.28 | 56 | - | yes | a constant query: the whole closure is computed, then filtered |
| lr-const-rand | rand200 | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(1, y)` | error | - | - | - | 0.03 | 0.03 | 0.03 | 24 | 0.03 | 0.03 | 0.03 | 23 | - | yes | on the random graph |
| lr-tc-grow | grow | `LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND e(z, y)) IN tc(x, y)` | error | - | - | - | 0.01 | 0.01 | 0.00 | 20 | 0.01 | 0.01 | 0.00 | 20 | - | yes | control: 3 edges per time point, the closure of each time point's own edges |
| lr-reach-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND (ONCE e(z, y))) IN r(x, y)` | error | - | - | - | 0.59 | 0.59 | 0.58 | 39 | 0.58 | 0.58 | 0.57 | 36 | - | yes | reachability over all edges so far (600 by the end, over 600 nodes), recomputed at every time point |
| lr-reach2-grow | grow | `LETREC r(x, y) = (ONCE e(x, y)) OR (EXISTS z. r(x, z) AND r(z, y)) IN r(x, y)` | error | - | - | - | 0.59 | 0.59 | 0.59 | 34 | 0.59 | 0.59 | 0.58 | 35 | - | yes | the same by squaring |
| lr-reach1-c4000 | chain4000 | `LETREC r(y) = e(0, y) OR (EXISTS z. r(z) AND e(z, y)) IN r(y)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 23 | 0.03 | 0.03 | 0.02 | 22 | - | yes | single-source reachability on a chain of 4000 edges: 4000 rounds, each a one-tuple delta against the edge relation |
| lr-reach1l-c4000 | chain4000 | `LETREC r(x) = e(x, 4000) OR (EXISTS z. e(x, z) AND r(z)) IN r(x)` | error | - | - | - | 0.03 | 0.03 | 0.02 | 23 | 0.03 | 0.03 | 0.02 | 23 | - | yes | the mirror: the edge relation is the first operand of the join |
| lr-reach1-gchain | gchain400 | `LETREC r(y) = (ONCE e(0, y)) OR (EXISTS z. r(z) AND (ONCE e(z, y))) IN r(y)` | error | - | - | - | 0.27 | 0.27 | 0.26 | 23 | 0.27 | 0.27 | 0.26 | 23 | - | yes | single-source reachability over a chain that grows by one edge per time point: the window is joined in every round |
| lr-reach1-let | gchain400 | `LET E(x, y) = ONCE e(x, y) IN LETREC r(y) = E(0, y) OR (EXISTS z. r(z) AND E(z, y)) IN r(y)` | error | - | - | - | 0.25 | 0.25 | 0.25 | 23 | 0.25 | 0.25 | 0.25 | 23 | - | yes | the same with the window bound by an outer LET |
| cstr-once50 | base | `(ONCE[0,50] A(x,y)) AND x < y` | 2.67 | 2.67 | 2.45 | 17 | 1.18 | 1.18 | 1.01 | 22 | 1.17 | 1.17 | 1.01 | 22 | 0.44 | yes | the filter runs on each new A table, not on the window at every time point |
| cstr-once50-in | base | `ONCE[0,50] (A(x,y) AND x < y)` | 1.22 | 1.22 | 1.01 | 15 | 1.18 | 1.17 | 1.01 | 22 | 1.17 | 1.17 | 1.01 | 22 | 0.96 | yes | control: the comparison written inside by hand |
| cstr-gonce50 | base | `B(x,y) AND (ONCE[0,50] A(x,y)) AND x < y` | 0.84 | 0.84 | 0.55 | 17 | 0.53 | 0.53 | 0.28 | 23 | 0.53 | 0.53 | 0.28 | 23 | 0.63 | yes | in a multiway conjunction |
| cstr-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x < 100` | 0.45 | 0.45 | 0.22 | 14 | 0.28 | 0.28 | 0.10 | 21 | 0.28 | 0.28 | 0.10 | 21 | 0.63 | yes | a unary left operand, a constant bound |
| cstr-until20 | base | `(C(x) UNTIL[0,20] A(x,y)) AND y < x` | 0.41 | 0.41 | 0.18 | 14 | 0.28 | 0.28 | 0.10 | 22 | 0.28 | 0.28 | 0.10 | 22 | 0.68 | yes | the future: filtered before it enters the Until's tables |
| cstr-burst-u5 | burst | `(A(x,y) UNTIL[0,5] B(x,y)) AND x < y` | 0.47 | 0.47 | 0.17 | 21 | 0.36 | 0.36 | 0.11 | 25 | 0.35 | 0.35 | 0.11 | 24 | 0.76 | yes | Until over many time points per timestamp |
| ceq-once50 | base | `(ONCE[0,50] A(x,y)) AND x = 5` | 1.31 | 1.31 | 1.09 | 17 | 0.19 | 0.19 | 0.02 | 22 | 0.18 | 0.18 | 0.02 | 21 | 0.14 | yes | the constant instantiates A: the window holds only A(5,y) |
| ceq-once50-in | base | `ONCE[0,50] (A(x,y) AND x = 5)` | 0.24 | 0.24 | 0.02 | 13 | 0.18 | 0.18 | 0.01 | 21 | 0.18 | 0.18 | 0.01 | 21 | 0.76 | yes | control: the equality written inside by hand |
| ceq-twice50 | base | `(ONCE[0,50] D(x,y,z)) AND y = 7 AND z = 3` | 0.41 | 0.41 | 0.25 | 14 | 0.12 | 0.12 | 0.00 | 20 | 0.11 | 0.11 | 0.00 | 20 | 0.28 | yes | two equalities instantiate one predicate |
| ceq-since20 | base | `(C(x) SINCE[0,20] A(x,y)) AND x = 7` | 0.44 | 0.44 | 0.20 | 14 | 0.18 | 0.18 | -0.00 | 22 | 0.18 | 0.18 | 0.00 | 22 | 0.41 | yes | into the right operand of a Since |
| ceq-ev5 | base | `(EVENTUALLY[0,5] B(x,y)) AND y = 9` | 0.52 | 0.52 | 0.31 | 14 | 0.17 | 0.17 | 0.00 | 21 | 0.17 | 0.17 | 0.00 | 21 | 0.33 | yes | the future: instantiated before it enters the window |
| ceq-join | base | `A(x,y) AND B(y,z) AND x = 5` | 0.35 | 0.35 | 0.06 | 13 | 0.24 | 0.24 | -0.01 | 21 | 0.23 | 0.23 | -0.02 | 21 | 0.67 | yes | in a multiway conjunction, into the predicate binding x |
| ceq-varvar50 | base | `(ONCE[0,50] A(x,y)) AND x = y` | 1.53 | 1.53 | 1.31 | 17 | 0.18 | 0.18 | 0.02 | 21 | 0.18 | 0.18 | 0.02 | 21 | 0.12 | yes | an equality of two variables filters like x < y |
