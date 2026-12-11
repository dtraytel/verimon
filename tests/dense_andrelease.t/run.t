The conjunction with a release whose interval misses zero, evaluated by its own node
(EAndRelease).  The log has equal timestamps, a gap longer than every window (@9 to @20)
and a jump over a whole window (@21 to @30).  Each formula is run with the default flags;
the runs with -no_mw and -no_rw must give the same verdicts, except where a rewrite is needed
to accept the formula (the negated left operand is frozen).  The run with -nonewlastts
reports a time point only once a later timestamp lies past its window, so it lacks the last
points.  The expected verdicts were checked point by point against the semantics of the
formulas, evaluated by brute force over the log.

  $ while IFS= read -r phi; do
  >   [ -z "$phi" ] && continue
  >   printf '%s\n' "$phi" > f.mfotl
  >   echo "=== $phi"
  >   verimon -sig cov.sig -formula f.mfotl -log cov.log > default.out 2>&1
  >   cat default.out
  >   for flags in "-no_mw" "-no_rw" "-nonewlastts"; do
  >     verimon $flags -sig cov.sig -formula f.mfotl -log cov.log > other.out 2>&1
  >     if cmp -s default.out other.out; then echo "same with $flags"; else echo "with $flags:"; diff default.out other.out || true; fi
  >   done
  > done < formulas.txt
  === P(x,y) AND (P(x,y) RELEASE[1,3] Q(x,y))
  @0 (time point 0): (1,2) (2,3)
  @1 (time point 1): (1,2) (3,4)
  @1 (time point 2): (5,5)
  @3 (time point 3): (1,2)
  @4 (time point 4): (2,3) (3,4)
  @7 (time point 6): (1,2)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  10,11d9
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === P(x,y) AND (R(x) RELEASE[1,3] S(x))
  @0 (time point 0): (1,2) (2,3)
  @4 (time point 4): (2,3)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  6,7d5
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === (P(x,y) AND (P(x,y) RELEASE[1,3] Q(x,y))) AND R(x)
  @0 (time point 0): (1,2)
  @4 (time point 4): (2,3)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  5d4
  < @31 (time point 11): (5,6)
  === EXISTS y. (P(x,y) AND (P(x,y) RELEASE[1,3] Q(x,y)))
  @0 (time point 0): (1) (2)
  @1 (time point 1): (1) (3)
  @1 (time point 2): (5)
  @3 (time point 3): (1)
  @4 (time point 4): (2) (3)
  @7 (time point 6): (1)
  @9 (time point 7): (5)
  @20 (time point 8): (1)
  @21 (time point 9): (1) (2)
  @30 (time point 10): (5)
  @31 (time point 11): (5)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  10,11d9
  < @30 (time point 10): (5)
  < @31 (time point 11): (5)
  === T(x,y,z) AND (P(x,y) RELEASE[1,2] Q(x,y))
  @0 (time point 0): (1,2,5) (1,2,6)
  @1 (time point 1): (1,2,6) (3,4,1)
  @1 (time point 2): (5,5,5)
  @3 (time point 3): (1,2,7)
  @4 (time point 4): (2,3,1)
  @9 (time point 7): (5,6,1)
  @20 (time point 8): (1,2,3)
  @30 (time point 10): (5,6,1)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  8d7
  < @30 (time point 10): (5,6,1)
  === P(x,y) AND (P(x,y) RELEASE[0,2] Q(x,y))
  @0 (time point 0): (2,3)
  @1 (time point 1): (3,4)
  @1 (time point 2): (5,5)
  @20 (time point 8): (1,2)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  5d4
  < @31 (time point 11): (5,6)
  === R(x) AND (R(x) RELEASE[1,1] S(x))
  @0 (time point 0): (1)
  @1 (time point 1): (2)
  @1 (time point 2): (2)
  @3 (time point 3): (3)
  @4 (time point 4): (2)
  @7 (time point 5): (1)
  @9 (time point 7): (9)
  @20 (time point 8): (1)
  @21 (time point 9): (1) (2)
  @31 (time point 11): (5)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  10d9
  < @31 (time point 11): (5)
  === P(x,y) AND (R(x) RELEASE[2,2] S(x))
  @0 (time point 0): (1,2) (2,3)
  @3 (time point 3): (1,2)
  @4 (time point 4): (2,3) (3,4)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  7,8d6
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === P(x,y) AND (R(x) RELEASE[3,5] S(x))
  @0 (time point 0): (1,2) (2,3)
  @1 (time point 1): (3,4)
  @4 (time point 4): (2,3)
  @7 (time point 6): (1,2)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  8,9d7
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === P(x,y) AND (P(x,y) RELEASE(0,3] Q(x,y))
  @0 (time point 0): (1,2) (2,3)
  @1 (time point 1): (1,2) (3,4)
  @1 (time point 2): (5,5)
  @3 (time point 3): (1,2)
  @4 (time point 4): (2,3) (3,4)
  @7 (time point 6): (1,2)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  10,11d9
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === P(x,y) AND (P(x,y) RELEASE[1,4) Q(x,y))
  @0 (time point 0): (1,2) (2,3)
  @1 (time point 1): (1,2) (3,4)
  @1 (time point 2): (5,5)
  @3 (time point 3): (1,2)
  @4 (time point 4): (2,3) (3,4)
  @7 (time point 6): (1,2)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  10,11d9
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === ONCE[0,3] (P(x,y) AND (R(x) RELEASE[1,3] S(x)))
  @0 (time point 0): (1,2) (2,3)
  @1 (time point 1): (1,2) (2,3)
  @1 (time point 2): (1,2) (2,3)
  @3 (time point 3): (1,2) (2,3)
  @4 (time point 4): (2,3)
  @7 (time point 5): (2,3)
  @7 (time point 6): (2,3)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  11,12d10
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === A() AND (B() RELEASE[1,2] A())
  @9 (time point 7): true
  @31 (time point 11): true
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  2d1
  < @31 (time point 11): true
  === P(x,y) AND ((NOT Q(x,y)) RELEASE[1,3] P(x,y))
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2) (3,4)
  @3 (time point 3): (1,2)
  @4 (time point 4): (2,3) (3,4)
  @7 (time point 6): (1,2)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  with -no_rw:
  1,10c1
  < @0 (time point 0): (1,2)
  < @1 (time point 1): (1,2) (3,4)
  < @3 (time point 3): (1,2)
  < @4 (time point 4): (2,3) (3,4)
  < @7 (time point 6): (1,2)
  < @9 (time point 7): (5,6)
  < @20 (time point 8): (1,2)
  < @21 (time point 9): (1,2) (2,3)
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  ---
  > The formula is NOT monitorable. Use the -check or -verbose flags.
  with -nonewlastts:
  9,10d8
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === (ONCE[0,3] P(x,y)) AND (P(x,y) RELEASE[1,3] Q(x,y))
  @0 (time point 0): (1,2) (2,3)
  @1 (time point 1): (1,2) (3,4)
  @1 (time point 2): (5,5)
  @3 (time point 3): (1,2)
  @4 (time point 4): (2,3) (3,4)
  @7 (time point 6): (1,2)
  @9 (time point 7): (1,2) (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  10,11d9
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === P(x,y) AND (P(x,y) RELEASE[1,3] (Q(x,y) OR P(x,y)))
  @0 (time point 0): (1,2) (2,3)
  @1 (time point 1): (1,2) (3,4)
  @1 (time point 2): (5,5)
  @3 (time point 3): (1,2)
  @4 (time point 4): (2,3) (3,4)
  @7 (time point 6): (1,2)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  10,11d9
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === P(x,y) AND (P(x,y) RELEASE[1,3] (Q(x,y) AND (Q(x,y) RELEASE[1,2] P(x,y))))
  @0 (time point 0): (1,2) (2,3)
  @1 (time point 1): (1,2) (3,4)
  @1 (time point 2): (5,5)
  @3 (time point 3): (1,2)
  @4 (time point 4): (2,3) (3,4)
  @7 (time point 6): (1,2)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  10,11d9
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === (P(x,y) AND (P(x,y) RELEASE[1,3] Q(x,y))) AND (Q(x,y) RELEASE[2,4] P(x,y))
  @0 (time point 0): (2,3)
  @1 (time point 1): (3,4)
  @1 (time point 2): (5,5)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  7,8d6
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
  === LETREC r(x,y) = (P(x,y) AND (P(x,y) RELEASE[1,3] Q(x,y))) OR (EXISTS z. r(x,z) AND P(z,y)) IN r(x,y)
  @0 (time point 0): (1,2) (1,3) (2,3)
  @1 (time point 1): (1,2) (3,4)
  @1 (time point 2): (5,5)
  @3 (time point 3): (1,2)
  @4 (time point 4): (2,3) (2,4) (3,4)
  @7 (time point 6): (1,2)
  @9 (time point 7): (5,6)
  @20 (time point 8): (1,2)
  @21 (time point 9): (1,2) (1,3) (2,3)
  @30 (time point 10): (5,6)
  @31 (time point 11): (5,6)
  same with -no_mw
  same with -no_rw
  with -nonewlastts:
  10,11d9
  < @30 (time point 10): (5,6)
  < @31 (time point 11): (5,6)
