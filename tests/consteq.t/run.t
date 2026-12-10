Equalities of a variable with a constant (and with another variable), conjoined to
predicates and windows, are moved into them (Exec_Preparation.thy): the constant
instantiates the predicate, which then matches fewer events.  Each formula is run with
and without multiway joins; the expected output was recorded from the verified monitor
before the rewrite.

  $ for mw in "" -no_mw; do
  >   while IFS= read -r phi; do
  >     [ -z "$phi" ] && continue
  >     printf '%s\n' "$phi" > f.mfotl
  >     echo "=== $phi${mw:+ $mw}"
  >     verimon $mw -sig cov.sig -formula f.mfotl -log cov.log 2>&1
  >   done < formulas.txt
  > done
  === (ONCE[0,3] P(x,y)) AND x = 1
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @1 (time point 2): (1,2)
  @3 (time point 3): (1,2)
  @4 (time point 4): (1,2)
  @7 (time point 6): (1,2)
  @9 (time point 7): (1,2)
  === (ONCE[0,3] P(x,y)) AND 1 = x
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @1 (time point 2): (1,2)
  @3 (time point 3): (1,2)
  @4 (time point 4): (1,2)
  @7 (time point 6): (1,2)
  @9 (time point 7): (1,2)
  === (ONCE[0,4] T(x,y,z)) AND y = 2 AND z = 6
  @0 (time point 0): (1,2,6)
  @1 (time point 1): (1,2,6)
  @1 (time point 2): (1,2,6)
  @3 (time point 3): (1,2,6)
  @4 (time point 4): (1,2,6)
  === P(x,y) AND Q(y,z) AND x = 1
  @0 (time point 0): (1,2,3)
  @3 (time point 3): (1,2,3)
  === (R(x) SINCE[0,5] P(x,y)) AND x = 1
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @3 (time point 3): (1,2)
  @7 (time point 6): (1,2)
  === (ONCE[0,3] P(x,y)) AND x = y
  @1 (time point 2): (5,5)
  @3 (time point 3): (5,5)
  @4 (time point 4): (5,5)
  === (EVENTUALLY[0,3] Q(x,y)) AND y = 3
  @0 (time point 0): (2,3)
  @1 (time point 1): (2,3)
  @1 (time point 2): (2,3)
  @3 (time point 3): (2,3)
  @4 (time point 4): (2,3)
  @7 (time point 5): (2,3)
  === LET Z(x,y) = P(x,y) IN (ONCE[0,3] Z(x,y)) AND x = 1
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @1 (time point 2): (1,2)
  @3 (time point 3): (1,2)
  @4 (time point 4): (1,2)
  @7 (time point 6): (1,2)
  @9 (time point 7): (1,2)
  === LET Z(x) = EXISTS y. P(x,y) IN Z(5)
  @1 (time point 2): true
  @9 (time point 7): true
  === (ONCE[0,3] Str(s)) AND s = "x"
  @0 (time point 0): ("x")
  @1 (time point 1): ("x")
  @1 (time point 2): ("x")
  @3 (time point 3): ("x")
  @4 (time point 4): ("x")
  @7 (time point 5): ("x")
  @7 (time point 6): ("x")
  === (ONCE[0,3] F(f)) AND f = 2.5
  @0 (time point 0): (2.5)
  @1 (time point 1): (2.5)
  @1 (time point 2): (2.5)
  @3 (time point 3): (2.5)
  @4 (time point 4): (2.5)
  === (ONCE[0,3] P(x,y)) AND x = 1 AND NOT Q(x,y)
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @1 (time point 2): (1,2)
  @3 (time point 3): (1,2)
  @4 (time point 4): (1,2)
  @7 (time point 6): (1,2)
  @9 (time point 7): (1,2)
  === (c <- CNT y; x ONCE[0,3] P(x,y)) AND x = 1
  @0 (time point 0): (1,1)
  @1 (time point 1): (1,1)
  @1 (time point 2): (1,1)
  @3 (time point 3): (1,1)
  @4 (time point 4): (1,1)
  @7 (time point 6): (1,1)
  @9 (time point 7): (1,1)
  === (c <- CNT y; x ONCE[0,3] P(x,y)) AND c = 1
  @0 (time point 0): (1,1) (1,2)
  @1 (time point 1): (1,1) (1,2) (1,3)
  @1 (time point 2): (1,1) (1,2) (1,3) (1,5)
  @3 (time point 3): (1,1) (1,2) (1,3) (1,5)
  @4 (time point 4): (1,1) (1,2) (1,3) (1,5)
  @7 (time point 5): (1,2) (1,3)
  @7 (time point 6): (1,1) (1,2) (1,3)
  @9 (time point 7): (1,1) (1,5)
  === (ONCE[0,3] P(x,y)) AND x = 1 AND (EXISTS u. ONCE[0,1] P(u,y))
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @1 (time point 2): (1,2)
  @3 (time point 3): (1,2)
  @4 (time point 4): (1,2)
  @7 (time point 6): (1,2)
  === EVENTUALLY[0,2] (P(x,y) AND x = 2)
  @0 (time point 0): (2,3)
  @3 (time point 3): (2,3)
  @4 (time point 4): (2,3)
  === (ONCE[0,3] P(x,y)) AND x = 1 -no_mw
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @1 (time point 2): (1,2)
  @3 (time point 3): (1,2)
  @4 (time point 4): (1,2)
  @7 (time point 6): (1,2)
  @9 (time point 7): (1,2)
  === (ONCE[0,3] P(x,y)) AND 1 = x -no_mw
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @1 (time point 2): (1,2)
  @3 (time point 3): (1,2)
  @4 (time point 4): (1,2)
  @7 (time point 6): (1,2)
  @9 (time point 7): (1,2)
  === (ONCE[0,4] T(x,y,z)) AND y = 2 AND z = 6 -no_mw
  @0 (time point 0): (1,2,6)
  @1 (time point 1): (1,2,6)
  @1 (time point 2): (1,2,6)
  @3 (time point 3): (1,2,6)
  @4 (time point 4): (1,2,6)
  === P(x,y) AND Q(y,z) AND x = 1 -no_mw
  @0 (time point 0): (1,2,3)
  @3 (time point 3): (1,2,3)
  === (R(x) SINCE[0,5] P(x,y)) AND x = 1 -no_mw
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @3 (time point 3): (1,2)
  @7 (time point 6): (1,2)
  === (ONCE[0,3] P(x,y)) AND x = y -no_mw
  @1 (time point 2): (5,5)
  @3 (time point 3): (5,5)
  @4 (time point 4): (5,5)
  === (EVENTUALLY[0,3] Q(x,y)) AND y = 3 -no_mw
  @0 (time point 0): (2,3)
  @1 (time point 1): (2,3)
  @1 (time point 2): (2,3)
  @3 (time point 3): (2,3)
  @4 (time point 4): (2,3)
  @7 (time point 5): (2,3)
  === LET Z(x,y) = P(x,y) IN (ONCE[0,3] Z(x,y)) AND x = 1 -no_mw
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @1 (time point 2): (1,2)
  @3 (time point 3): (1,2)
  @4 (time point 4): (1,2)
  @7 (time point 6): (1,2)
  @9 (time point 7): (1,2)
  === LET Z(x) = EXISTS y. P(x,y) IN Z(5) -no_mw
  @1 (time point 2): true
  @9 (time point 7): true
  === (ONCE[0,3] Str(s)) AND s = "x" -no_mw
  @0 (time point 0): ("x")
  @1 (time point 1): ("x")
  @1 (time point 2): ("x")
  @3 (time point 3): ("x")
  @4 (time point 4): ("x")
  @7 (time point 5): ("x")
  @7 (time point 6): ("x")
  === (ONCE[0,3] F(f)) AND f = 2.5 -no_mw
  @0 (time point 0): (2.5)
  @1 (time point 1): (2.5)
  @1 (time point 2): (2.5)
  @3 (time point 3): (2.5)
  @4 (time point 4): (2.5)
  === (ONCE[0,3] P(x,y)) AND x = 1 AND NOT Q(x,y) -no_mw
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @1 (time point 2): (1,2)
  @3 (time point 3): (1,2)
  @4 (time point 4): (1,2)
  @7 (time point 6): (1,2)
  @9 (time point 7): (1,2)
  === (c <- CNT y; x ONCE[0,3] P(x,y)) AND x = 1 -no_mw
  @0 (time point 0): (1,1)
  @1 (time point 1): (1,1)
  @1 (time point 2): (1,1)
  @3 (time point 3): (1,1)
  @4 (time point 4): (1,1)
  @7 (time point 6): (1,1)
  @9 (time point 7): (1,1)
  === (c <- CNT y; x ONCE[0,3] P(x,y)) AND c = 1 -no_mw
  @0 (time point 0): (1,1) (1,2)
  @1 (time point 1): (1,1) (1,2) (1,3)
  @1 (time point 2): (1,1) (1,2) (1,3) (1,5)
  @3 (time point 3): (1,1) (1,2) (1,3) (1,5)
  @4 (time point 4): (1,1) (1,2) (1,3) (1,5)
  @7 (time point 5): (1,2) (1,3)
  @7 (time point 6): (1,1) (1,2) (1,3)
  @9 (time point 7): (1,1) (1,5)
  === (ONCE[0,3] P(x,y)) AND x = 1 AND (EXISTS u. ONCE[0,1] P(u,y)) -no_mw
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2)
  @1 (time point 2): (1,2)
  @3 (time point 3): (1,2)
  @4 (time point 4): (1,2)
  @7 (time point 6): (1,2)
  === EVENTUALLY[0,2] (P(x,y) AND x = 2) -no_mw
  @0 (time point 0): (2,3)
  @3 (time point 3): (2,3)
  @4 (time point 4): (2,3)
