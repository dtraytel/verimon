LETREC: the transitive closure of the edges of each time point.  The monitor iterates the body
until no tuple is added (as the body is linear in the predicate, each round evaluates it on the
tuples the previous one added); the safety check shows that the relation is finite (its values come
from the edges), so the iteration ends.
  $ verimon -sig e.sig -formula tc.mfotl -log tc.log
  @0 (time point 0): (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)
  @1 (time point 1): (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,1) (1,2) (2,1) (2,2)

The same closure by squaring: the body joins the predicate with itself, which is not linear.  The
preparation evaluates such a closure as the linear one (a LET binds the base relation e(x,y)).
  $ verimon -sig e.sig -formula tc_square.mfotl -log tc.log
  @0 (time point 0): (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)
  @1 (time point 1): (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,1) (1,2) (2,1) (2,2)

Reachability over all edges seen so far, also by squaring.
  $ verimon -sig e.sig -formula reach.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2) (1,3) (2,3)
  @2 (time point 2): (1,2) (1,3) (2,3)
  @3 (time point 3): (1,1) (1,2) (1,3) (2,1) (2,2) (2,3) (3,1) (3,2) (3,3)

The squaring is also recognized with the disjuncts and the atoms in the other order, and with a
base relation that refers to the predicate at the previous time point.
  $ verimon -sig e.sig -formula tc_square_rev.mfotl -log tc.log
  @0 (time point 0): (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)
  @1 (time point 1): (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,1) (1,2) (2,1) (2,2)
  $ verimon -sig e.sig -formula square_prev.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2) (1,3) (2,3)
  @2 (time point 2): (1,2) (1,3) (2,3)
  @3 (time point 3): (1,1) (1,2) (1,3) (2,1) (2,2) (2,3) (3,1) (3,2) (3,3)

Bodies that the rewrite does not cover stay non-linear and are evaluated on all tuples found so
far in each round: p(x,z) AND p(y,z), which is not a composition, and a composition of three
factors (paths of odd length).
  $ verimon -sig e.sig -formula cosucc.mfotl -log tc.log
  @0 (time point 0): (1,1) (1,2) (1,3) (2,1) (2,2) (2,3) (3,1) (3,2) (3,3) (3,4)
  @1 (time point 1): (5,5) (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,1) (1,2) (2,1) (2,2)
  $ verimon -sig e.sig -formula tc_cube.mfotl -log tc.log
  @0 (time point 0): (1,2) (1,4) (2,3) (3,4)
  @1 (time point 1): (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,2) (2,1)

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

A frozen definition may refer to the predicate at earlier time points: q is the relation r had
at the previous time point.  Its uses are then sources of values, also when q is frozen from a
predicate defined from r (the second formula), where q passes on the classification of s.
  $ verimon -sig e.sig -formula frz_prev.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,3) (2,3)
  @3 (time point 3): (3,1)
  $ verimon -sig e.sig -formula frz_flag.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,3) (2,3)
  @3 (time point 3): (3,1)

Recursion at the current time point through FRZ is rejected by the check of how the body refers
to the predicate, before the boundedness analysis: FRZ makes the current relation the frozen
predicate's value at every time point, so the reference does not count as a positive one at the
current time point.
  $ verimon -sig e.sig -formula frz.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.

A nested LETREC may refer to the predicates defined around it: here the transitive closure is
computed by an inner recursion started from the outer predicate's tuples, and in the second formula
a LETREC in a LETPAST body extends the previous time point's paths by the current edges.
  $ verimon -sig e.sig -formula inner.mfotl -log tc.log
  @0 (time point 0): (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)
  @1 (time point 1): (5,6)
  @2 (time point 2): (1,1)
  @3 (time point 3): (1,1) (1,2) (2,1) (2,2)
  $ verimon -sig e.sig -formula letpast_inner.mfotl -log reach.log
  @0 (time point 0): (1,2)
  @1 (time point 1): (1,2) (1,3) (2,3)
  @2 (time point 2): (1,2) (1,3) (2,3)
  @3 (time point 3): (1,1) (1,2) (1,3) (2,1) (2,3) (3,1)

A value computed from the predicate's own values fails the boundedness check: the least fixpoint
may be infinite, and the formula is rejected, also when the computation is in a LET.
  $ verimon -sig e.sig -formula arith.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.
  $ verimon -sig e.sig -formula alias_arith.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.

The analysis is not complete: here the computed values are bounded, so the fixpoint is finite,
but the formula is rejected.
  $ verimon -sig e.sig -formula bounded.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.

Single-source reachability: each round adds few tuples, which the join probes against the
edges.  The body is evaluated over indexed tables; in a join with an operand that does not refer
to the predicate, that operand's table gets an index once per time point.  The edges as the first
operand, and a window bound by a LET outside the definition.
  $ verimon -sig e.sig -formula source.mfotl -log tc.log
  @0 (time point 0): (2) (3) (4)
  @2 (time point 2): (1)
  @3 (time point 3): (1) (2)
  $ verimon -sig e.sig -formula source_left.mfotl -log tc.log
  @0 (time point 0): (1) (2) (3)
  $ verimon -sig e.sig -formula source_let.mfotl -log reach.log
  @0 (time point 0): (2)
  @1 (time point 1): (2) (3)
  @2 (time point 2): (2) (3)
  @3 (time point 3): (1) (2) (3)

The indices affect only the speed: without indices the outputs are the same.  The option's value
all is accepted and means the default.
  $ for f in tc tc_square window let_in_body alias source source_left; do
  >   verimon -sig e.sig -formula $f.mfotl -log tc.log > $f.out
  >   for ix in none all; do
  >     verimon -index $ix -sig e.sig -formula $f.mfotl -log tc.log | cmp -s - $f.out || echo "$f -index $ix differs"
  >   done
  > done
  $ for f in reach once nested prev source_let; do
  >   verimon -sig e.sig -formula $f.mfotl -log reach.log > $f.out
  >   for ix in none all; do
  >     verimon -index $ix -sig e.sig -formula $f.mfotl -log reach.log | cmp -s - $f.out || echo "$f -index $ix differs"
  >   done
  > done

Recursion through a negation and recursion into the future are rejected.
  $ verimon -sig e.sig -formula neg.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.
  $ verimon -sig e.sig -formula future.mfotl -log tc.log
  The formula is NOT monitorable. Use the -check or -verbose flags.
