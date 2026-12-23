With 0 in its interval, a release psi RELEASE[0,b] phi is evaluated as (phi AND psi) RELEASE[0,b]
phi (convert_multiway in Multiway.thy). share_opt (Release_Sharing.thy) binds phi with LET to a
fresh predicate first, below every operator, so that only an atom is copied; float_opt then moves
the definition out of the freezes on which it does not depend. The check that a release is monitorable
looks at each operand once. So forty releases, each nested in the right operand of the next one, are
checked and evaluated at once, where the copies would double the time at each level.

In the first nest, the right operand does not depend on the freeze around the release; in the third
one a part of it does, and stays in the freeze. The others have the release below TRIGGER,
in the definition of a LETPAST, in a regular expression, in the left operand as well, below a
quantifier (where x is the second variable, so that the definition's variable is renumbered) and next
to one with a nonzero lower bound. Each nest gives the verdicts of the one after the bar,
which has the LET and is evaluated as it is (-no_rw).

  $ nest () {
  >   phi='P(x)'
  >   for i in $(seq 40); do phi="($1$phi$2)"; done
  >   printf '%s\n' "$phi"
  > }
  $ while IFS='|' read -r a b c d; do
  >   echo "=== $a alpha $b"
  >   nest "$a" "$b" > f.mfotl
  >   nest "$c" "$d" > g.mfotl
  >   timeout 10 verimon -sig cov.sig -formula f.mfotl -check > check.out 2>&1 || cat check.out
  >   timeout 10 verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out
  >   timeout 10 verimon -nonewlastts -sig cov.sig -formula f.mfotl -log cov.log > f2.out
  >   timeout 10 verimon -no_rw -sig cov.sig -formula g.mfotl -log cov.log > g.out
  >   timeout 10 verimon -no_rw -nonewlastts -sig cov.sig -formula g.mfotl -log cov.log > g2.out
  >   cat f.out
  >   cmp f.out g.out && cmp f2.out g2.out
  > done <<'EOF'
  > FRZ q(x) = S(x) IN (q(x) AND ((NOT q(x)) RELEASE[0,2] (P(x) OR |)))|LET r(x) = P(x) OR | IN FRZ q(x) = S(x) IN (q(x) AND ((NOT q(x)) RELEASE[0,2] r(x)))
  > FRZ q(x) = S(x) IN ONCE[0,1] (q(x) RELEASE[0,2] (P(x) OR |))|LET r(x) = P(x) OR | IN FRZ q(x) = S(x) IN ONCE[0,1] (q(x) RELEASE[0,2] r(x))
  > FRZ q(x) = S(x) IN ONCE[0,1] (S(x) RELEASE[0,2] (q(x) OR |))|LET r(x) = | IN FRZ q(x) = S(x) IN ONCE[0,1] (LET s(x) = q(x) OR r(x) IN (S(x) RELEASE[0,2] s(x)))
  > P(x) TRIGGER[0,2] (S(x) RELEASE[0,2] (P(x) OR |))|LET r(x) = P(x) OR | IN P(x) TRIGGER[0,2] (S(x) RELEASE[0,2] r(x))
  > LETPAST q(x) = (S(x) RELEASE[0,2] |) OR (PREVIOUS[0,1] q(x)) IN q(x)|LET r(x) = | IN LETPAST q(x) = (S(x) RELEASE[0,2] r(x)) OR (PREVIOUS[0,1] q(x)) IN q(x)
  > MATCHP[0,2] ((S(x) RELEASE[0,2] (P(x) OR |))? . .)|LET r(x) = P(x) OR | IN MATCHP[0,2] ((S(x) RELEASE[0,2] r(x))? . .)
  > (S(x) RELEASE[0,1] (P(x) OR S(x))) RELEASE[0,2] (P(x) OR |)|LET r(x) = P(x) OR | IN (S(x) RELEASE[0,1] (P(x) OR S(x))) RELEASE[0,2] r(x)
  > EXISTS y. (R(y,x) AND (S(x) RELEASE[0,2] (P(x) OR |)))|LET r(x) = P(x) OR | IN EXISTS y. (R(y,x) AND (S(x) RELEASE[0,2] r(x)))
  > (P(x) RELEASE[1,2] S(x)) RELEASE[0,2] (P(x) OR |)|LET r(x) = P(x) OR | IN (P(x) RELEASE[1,2] S(x)) RELEASE[0,2] r(x)
  > EOF
  === FRZ q(x) = S(x) IN (q(x) AND ((NOT q(x)) RELEASE[0,2] (P(x) OR  alpha )))
  @5 (time point 5): (6)
  @11 (time point 8): (9)
  === FRZ q(x) = S(x) IN ONCE[0,1] (q(x) RELEASE[0,2] (P(x) OR  alpha ))
  @0 (time point 0): (6)
  @1 (time point 1): (1) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (6) (7)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === FRZ q(x) = S(x) IN ONCE[0,1] (S(x) RELEASE[0,2] (q(x) OR  alpha ))
  @0 (time point 0): (6)
  @1 (time point 1): (1) (6)
  @1 (time point 2): (1) (6)
  @2 (time point 3): (1) (6) (7)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (6) (9)
  === P(x) TRIGGER[0,2] (S(x) RELEASE[0,2] (P(x) OR  alpha ))
  @0 (time point 0): (6)
  @2 (time point 3): (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === LETPAST q(x) = (S(x) RELEASE[0,2]  alpha ) OR (PREVIOUS[0,1] q(x)) IN q(x)
  @0 (time point 0): (6)
  @1 (time point 1): (6)
  @1 (time point 2): (6)
  @2 (time point 3): (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (6) (8) (9)
  === MATCHP[0,2] ((S(x) RELEASE[0,2] (P(x) OR  alpha ))? . .)
  @1 (time point 2): (6)
  @2 (time point 3): (6)
  @11 (time point 8): (8)
  === (S(x) RELEASE[0,1] (P(x) OR S(x))) RELEASE[0,2] (P(x) OR  alpha )
  @0 (time point 0): (1) (6)
  @1 (time point 1): (7)
  @1 (time point 2): (7)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === EXISTS y. (R(y,x) AND (S(x) RELEASE[0,2] (P(x) OR  alpha )))
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  === (P(x) RELEASE[1,2] S(x)) RELEASE[0,2] (P(x) OR  alpha )
  @0 (time point 0): (1) (6)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)

