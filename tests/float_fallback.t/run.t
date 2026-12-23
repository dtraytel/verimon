In the definition of a LETREC, an aggregation may produce a column of the recursive predicate p only if
it refers to p at earlier time points alone (bst in Safety.thy). Floating (float_opt in
Freeze_Floating.thy) would bind PREVIOUS p(y) outside the freeze, and the reference to the
definition no longer satisfies this. So the formula is evaluated as it is written.

  $ cat f.mfotl
  LETREC p(x) = P(x) OR (FRZ q(y) = Q(y) IN ((q(x) AND p(x)) OR (x <- CNT y; (q(y) AND (PREVIOUS p(y)))))) IN p(x)
  $ verimon -sig cov.sig -formula f.mfotl -check
  The sequence of free variables is: (x)
  The analyzed formula is monitorable.
  $ verimon -sig cov.sig -formula f.mfotl -log cov.log | tee f.out
  @0 (time point 0): (0) (1) (5)
  @1 (time point 1): (2)
  @2 (time point 2): (0) (7)
  @3 (time point 3): (1)
  @4 (time point 4): (0)
  $ verimon -no_rw -sig cov.sig -formula f.mfotl -log cov.log | cmp f.out -

The formula with the definition bound outside is not monitorable.

  $ cat > g.mfotl << 'EOF'
  > LETREC p(x) = P(x) OR (LET r(y) = PREVIOUS p(y) IN FRZ q(y) = Q(y) IN ((q(x) AND p(x)) OR (x <- CNT y; (q(y) AND r(y))))) IN p(x)
  > EOF
  $ verimon -no_rw -sig cov.sig -formula g.mfotl -check
  The sequence of free variables is: (x)
  The formula is NOT monitorable: not monitorable
