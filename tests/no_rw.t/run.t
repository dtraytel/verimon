With -no_rw the monitor runs on the formula as given: no closure by squaring evaluated as
the linear closure, no hoisting of frozen predicates, no quantifiers or equalities with
constants moved inward, no sharing of a release's right operand (eprep in
Exec_Preparation.thy).  Each formula below is one that a rewrite changes; its verdicts with
-no_rw, also with -no_mw, are those of the default run.  The release reports its last time
point (@9): no time point lies in its window [10,11], so the release holds there.

  $ while IFS= read -r phi; do
  >   printf '%s\n' "$phi" > f.mfotl
  >   echo "=== $phi"
  >   verimon -sig no_rw.sig -formula f.mfotl -log no_rw.log > default.out 2>&1
  >   cat default.out
  >   for flags in "-no_rw" "-no_rw -no_mw"; do
  >     verimon $flags -sig no_rw.sig -formula f.mfotl -log no_rw.log > other.out 2>&1
  >     if cmp -s default.out other.out; then echo "same with $flags"; else diff default.out other.out; fi
  >   done
  > done < formulas.txt
  === LETREC tc(x, y) = e(x, y) OR (EXISTS z. tc(x, z) AND tc(z, y)) IN tc(x, y)
  @0 (time point 0): (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)
  @1 (time point 1): (4,5)
  @2 (time point 2): (5,1)
  @4 (time point 3): (6,7)
  @9 (time point 5): (7,6)
  same with -no_rw
  same with -no_rw -no_mw
  === FRZ q(x) = a(x) IN ONCE[0,3] (q(x) AND b(x))
  @0 (time point 0): (1)
  @1 (time point 1): (2)
  @2 (time point 2): (1)
  @4 (time point 3): (3)
  @5 (time point 4): (1)
  same with -no_rw
  same with -no_rw -no_mw
  === EXISTS y. ONCE[0,3] P(x,y)
  @0 (time point 0): (1)
  @1 (time point 1): (1) (3)
  @2 (time point 2): (1) (3)
  @4 (time point 3): (1) (2) (3)
  @5 (time point 4): (1) (2)
  same with -no_rw
  same with -no_rw -no_mw
  === P(x,y) AND x = 1
  @0 (time point 0): (1,2)
  @2 (time point 2): (1,5)
  @5 (time point 4): (1,1)
  same with -no_rw
  same with -no_rw -no_mw
  === (ONCE[0,3] P(x,y)) AND x = 1
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @2 (time point 2): (1,2) (1,5)
  @4 (time point 3): (1,5)
  @5 (time point 4): (1,1) (1,5)
  same with -no_rw
  same with -no_rw -no_mw
  === Q(x,y) AND (P(x,y) RELEASE[1,2] (Q(x,y) OR P(x,y)))
  @0 (time point 0): (1,2) (3,4)
  @1 (time point 1): (1,2) (3,4)
  @2 (time point 2): (1,5)
  @4 (time point 3): (2,2)
  @5 (time point 4): (1,1)
  @9 (time point 5): (1,1)
  same with -no_rw
  same with -no_rw -no_mw
