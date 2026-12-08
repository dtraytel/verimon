LETREC: the transitive closure of the edges of each time point.  The monitor iterates the body
until no tuple is added; the safety check shows that the relation is finite (its values come
from the edges), so the iteration ends.
  $ verimon -sig e.sig -formula tcu.mfotl -log tc.log
  @0 (time point 0): (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)
  @1 (time point 1): (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,1) (1,2) (2,1) (2,2)

The same with a GUARD, which is shorthand for a conjunct of the body.
  $ verimon -sig e.sig -formula tc.mfotl -log tc.log
  @0 (time point 0): (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)
  @1 (time point 1): (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,1) (1,2) (2,1) (2,2)

Reachability over all edges seen so far; the recursion is not linear.
  $ verimon -sig e.sig -formula reachu.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2) (1,3) (2,3)
  @2 (time point 2): (1,2) (1,3) (2,3)
  @3 (time point 3): (1,1) (1,2) (1,3) (2,1) (2,2) (2,3) (3,1) (3,2) (3,3)

The body refers to the predicate at the current and at the previous time point: paths extend
only by an edge of the current time point.
  $ verimon -sig e.sig -formula prevu.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2) (1,3) (2,3)
  @2 (time point 2): (1,2) (1,3) (2,3)
  @3 (time point 3): (1,1) (1,2) (1,3) (2,1) (2,3) (3,1)

The defined predicate under a temporal operator.
  $ verimon -sig e.sig -formula windowu.mfotl -log tc.log
  @1 (time point 1): (2) (3) (4)
  @2 (time point 2): (2) (3) (4)
  @3 (time point 3): (1)
  @4 (time point 4): (1) (2)

A value computed from the predicate's own values fails the boundedness check: the least fixpoint
may be infinite, and the formula is rejected.
  $ verimon -sig e.sig -formula arith.mfotl -log tc.log
  Cannot infer a guard for the recursive definition of p: add GUARD
  [2]

Recursion through a negation and recursion into the future are rejected.
  $ verimon -sig e.sig -formula neg.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.
  $ verimon -sig e.sig -formula future.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.
