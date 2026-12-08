LETREC: the transitive closure of the edges of each time point.  The monitor iterates the body
until no tuple is added; the safety check shows that the relation is finite (its values come
from the edges), so the iteration ends.
  $ verimon -sig e.sig -formula tc.mfotl -log tc.log
  @0 (time point 0): (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)
  @1 (time point 1): (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,1) (1,2) (2,1) (2,2)

Reachability over all edges seen so far; the recursion is not linear.
  $ verimon -sig e.sig -formula reach.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2) (1,3) (2,3)
  @2 (time point 2): (1,2) (1,3) (2,3)
  @3 (time point 3): (1,1) (1,2) (1,3) (2,1) (2,2) (2,3) (3,1) (3,2) (3,3)

The body refers to the predicate at the current and at the previous time point: paths extend
only by an edge of the current time point.
  $ verimon -sig e.sig -formula prev.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2) (1,3) (2,3)
  @2 (time point 2): (1,2) (1,3) (2,3)
  @3 (time point 3): (1,1) (1,2) (1,3) (2,1) (2,3) (3,1)

The defined predicate under a temporal operator.
  $ verimon -sig e.sig -formula window.mfotl -log tc.log
  @1 (time point 1): (2) (3) (4)
  @2 (time point 2): (2) (3) (4)
  @3 (time point 3): (1)
  @4 (time point 4): (1) (2)

A value copied from the predicate's own tuples by an equation is accepted: the symmetric closure.
  $ verimon -sig e.sig -formula sym.mfotl -log tc.log
  @0 (time point 0): (1,2) (2,1) (2,3) (3,2) (3,4) (4,3)
  @1 (time point 1): (5,6) (6,5)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,2) (2,1)

The predicate under ONCE, at the current and at earlier time points: paths extend by an edge of
the current time point from any path found so far.
  $ verimon -sig e.sig -formula once.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,3) (2,3)
  @3 (time point 3): (1,1) (2,1) (3,1)

Nested definitions: a LET that does not mention the predicate inside the body, and a LETREC whose
predicate is used by another LETREC.
  $ verimon -sig e.sig -formula let_in_body.mfotl -log tc.log
  @0 (time point 0): (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)
  @1 (time point 1): (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,1) (1,2) (2,1) (2,2)
  $ verimon -sig e.sig -formula nested.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (2,3)
  @3 (time point 3): (3,1)

Predicates defined from the recursive one are followed: a LET that renames it, and a LETPAST
that collects its tuples of all time points so far (paths extend by an edge of the current time
point from any path found so far).
  $ verimon -sig e.sig -formula alias.mfotl -log tc.log
  @0 (time point 0): (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)
  @1 (time point 1): (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,1) (1,2) (2,1) (2,2)
  $ verimon -sig e.sig -formula letpast.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,3) (2,3)
  @3 (time point 3): (1,1) (2,1) (3,1)

The analysis also follows FRZ and nested LETREC, but recursion through them is rejected before:
through FRZ it is not positive at the current time point, and through a nested LETREC the
dependency on the recursive predicate is not known to be on the current and earlier time points.
  $ verimon -sig e.sig -formula frz.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.
  $ verimon -sig e.sig -formula inner.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.

A value computed from the predicate's own values fails the boundedness check: the least fixpoint
may be infinite, and the formula is rejected, also when the computation is in a LET.
  $ verimon -sig e.sig -formula arith.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.
  $ verimon -sig e.sig -formula alias_arith.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.

Recursion through a negation and recursion into the future are rejected.
  $ verimon -sig e.sig -formula neg.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.
  $ verimon -sig e.sig -formula future.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.
