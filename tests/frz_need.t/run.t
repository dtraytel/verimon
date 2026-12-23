A conjunct is frozen into an operand of a temporal operator only if the operand is not monitorable
after its own rewriting (prop_cond, frz_ok and rr in Rewriting.thy). A since or until whose interval
does not contain 0 is monitorable as soon as its left operand binds the variables: NEXT or PREVIOUS
of the left operand restricts the right one (right_push), so S(x) is not frozen into the ONCE around
the since in the second nest. A since whose interval contains 0 restricts its left operand by ONCE of
the right one (left_push). The operand that occurs twice is bound with LET to a fresh predicate. So
forty nested formulas are checked and evaluated at once, where a freeze or two copies for each level
would double the time. Each nest gives the verdicts of the one after the bar, which is monitorable as
it is (-no_rw).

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
  > S(x) OR ONCE[0,3] ((| AND S(x)) SINCE[1,2] NOT Q(x))|LET r(x) = | IN S(x) OR ONCE[0,3] (FRZ q(x) = r(x) IN ((r(x) AND S(x)) SINCE[1,2] (q(x) AND NOT Q(x))))
  > S(x) AND ONCE[0,3] ((| AND S(x)) SINCE[1,2] NOT Q(x))|LET r(x) = | IN S(x) AND ONCE[0,3] (FRZ q(x) = r(x) IN ((r(x) AND S(x)) SINCE[1,2] (q(x) AND NOT Q(x))))
  > S(x) OR EVENTUALLY[0,3] ((| AND S(x)) UNTIL[1,2] NOT Q(x))|LET r(x) = | IN S(x) OR EVENTUALLY[0,3] ((r(x) AND S(x)) UNTIL[1,2] ((ONCE[1,2] r(x)) AND NOT Q(x)))
  > (ONCE[1,1] NOT Q(x)) SINCE[0,3] (| AND S(x))|LET r(x) = | IN ((ONCE[0,3] r(x)) AND (FRZ q(x) = ONCE[0,3] r(x) IN ONCE[1,1] (q(x) AND NOT Q(x)))) SINCE[0,3] (r(x) AND S(x))
  > P(x) AND ONCE[0,3] ((S(x) AND S(x)) SINCE[1,2] (NOT |))|LET r(x) = | IN P(x) AND ONCE[0,3] (FRZ q(x) = S(x) IN (S(x) SINCE[1,2] (q(x) AND NOT r(x))))
  > EOF
  === S(x) OR ONCE[0,3] (( alpha  AND S(x)) SINCE[1,2] NOT Q(x))
  @0 (time point 0): (6)
  @1 (time point 1): (1)
  @2 (time point 3): (7)
  @4 (time point 4): (7)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8)
  @10 (time point 7): (6)
  @11 (time point 8): (6) (9)
  === S(x) AND ONCE[0,3] (( alpha  AND S(x)) SINCE[1,2] NOT Q(x))
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === S(x) OR EVENTUALLY[0,3] (( alpha  AND S(x)) UNTIL[1,2] NOT Q(x))
  @0 (time point 0): (6) (7)
  @1 (time point 1): (1) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (7)
  @5 (time point 5): (6)
  @9 (time point 6): (8)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === (ONCE[1,1] NOT Q(x)) SINCE[0,3] ( alpha  AND S(x))
  @0 (time point 0): (6)
  @1 (time point 1): (6)
  @1 (time point 2): (6)
  @2 (time point 3): (6)
  @5 (time point 5): (6)
  @9 (time point 6): (8)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (6) (8) (9)
  === P(x) AND ONCE[0,3] ((S(x) AND S(x)) SINCE[1,2] (NOT  alpha ))
  @5 (time point 5): (6) (7)
  @10 (time point 7): (6)
  @11 (time point 8): (9)

In these formulas, the outer conjunct P(x) alone does not bind the variables of the since or until.
The since or until itself does once its left conjunct is in the right operand, so they are
monitorable. Each one gives the verdicts of the formula below it, which has the freeze.

  $ while IFS= read -r phi && IFS= read -r psi; do
  >   printf '%s\n' "$phi" > f.mfotl
  >   printf '%s\n' "$psi" > g.mfotl
  >   echo "=== $phi"
  >   verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out 2>&1
  >   verimon -no_rw -sig cov.sig -formula g.mfotl -log cov.log > g.out 2>&1
  >   verimon -nonewlastts -sig cov.sig -formula f.mfotl -log cov.log > f2.out 2>&1
  >   verimon -no_rw -nonewlastts -sig cov.sig -formula g.mfotl -log cov.log > g2.out 2>&1
  >   cat f.out
  >   cmp f.out g.out && cmp f2.out g2.out
  > done <<'EOF'
  > P(x) AND ONCE[0,3] ((R(x,y) AND S(x)) SINCE[1,2] NOT Q(x))
  > P(x) AND ONCE[0,3] (FRZ q(x,y) = R(x,y) IN ((R(x,y) AND S(x)) SINCE[1,2] (q(x,y) AND NOT Q(x))))
  > P(x) AND EVENTUALLY[0,3] ((P(x) AND R(x,y)) UNTIL[1,2] NOT Q(y))
  > P(x) AND EVENTUALLY[0,3] ((P(x) AND R(x,y)) UNTIL[1,2] ((ONCE[1,2] R(x,y)) AND NOT Q(y)))
  > EOF
  === P(x) AND ONCE[0,3] ((R(x,y) AND S(x)) SINCE[1,2] NOT Q(x))
  @5 (time point 5): (6,6)
  @10 (time point 7): (6,6)
  === P(x) AND EVENTUALLY[0,3] ((P(x) AND R(x,y)) UNTIL[1,2] NOT Q(y))
  @0 (time point 0): (1,1)

A conjunct outside a negated or disjunctive since stays outside, as the since is monitorable with its
own left operand. Forty nested formulas are again checked and evaluated at once. The forms after the
bar have a LET and a freeze of the outer conjunct instead.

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
  > | AND NOT ((S(x) AND S(x)) SINCE[1,2] NOT Q(x))|LET r(x) = | IN r(x) AND NOT (FRZ q(x) = r(x) IN (q(x) AND (S(x) SINCE[1,2] (q(x) AND NOT Q(x)))))
  > | AND (P(x) OR ((S(x) AND S(x)) SINCE[1,2] NOT Q(x)))|LET r(x) = | IN (r(x) AND P(x)) OR (FRZ q(x) = r(x) IN (q(x) AND (S(x) SINCE[1,2] (q(x) AND NOT Q(x)))))
  > EOF
  ===  alpha  AND NOT ((S(x) AND S(x)) SINCE[1,2] NOT Q(x))
  @0 (time point 0): (1) (6)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (7)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (8)
  ===  alpha  AND (P(x) OR ((S(x) AND S(x)) SINCE[1,2] NOT Q(x)))
  @0 (time point 0): (1) (6)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)

On a log with 200 events of each predicate but G at each time point, these formulas take a fraction of
a second. In the first two, G(x,y) has an event at every 40th time point only, and freezing R(x,y) into
NOT Q(x) would take more than ten seconds.

  $ echo 'Q(int) S(int) G(int,int) R(int,int)' > many.sig
  $ awk 'function r() { s = (s * 1103 + 7919) % 100003; return s % 1000 }
  >   BEGIN { for (i = 0; i < 400; i++) { printf "@%d", i; if (i % 40 == 39) printf " G(%d,%d)", r(), r();
  >     for (j = 0; j < 200; j++) printf " S(%d) R(%d,%d) Q(%d)", r(), r(), r(), r(); print ";" } }' > many.log
  $ while IFS= read -r phi; do
  >   printf '%s\n' "$phi" > f.mfotl
  >   timeout 6 verimon -sig many.sig -formula f.mfotl -log many.log > f.out || echo "exit code $?"
  >   wc -l < f.out
  > done <<'EOF'
  > G(x,y) AND NOT ((R(x,y) AND S(x)) SINCE[1,*) NOT Q(x))
  > G(x,y) AND (S(x) OR ((R(x,y) AND S(x)) SINCE[1,*) NOT Q(x)))
  > S(x) AND ONCE[0,20] ((S(x) AND S(x)) SINCE[1,30] NOT Q(x))
  > S(x) AND ONCE[0,20] ((S(x) AND S(x)) UNTIL[1,30] NOT Q(x))
  > EOF
  10
  2
  399
  400

The restricting operand is the whole left one, or the whole right one for 0 in the interval, not only
one of its conjuncts. So these formulas are monitorable without a conjunction or a conjunct outside.
If the free variables are not all those below the largest one, nothing is shared, and one conjunct
that binds the missing variables is copied (guard); forty levels of this are checked at once, also if
the whole formula is not monitorable. A comparison binds no variable, so S(x) is frozen in the last
three; in SINCE and UNTIL, into the right operand, and into the left one if it misses x, too. Each formula gives the verdicts of the one below it,
which is monitorable as it is.

  $ while IFS= read -r phi && IFS= read -r psi; do
  >   printf '%s\n' "$phi" > f.mfotl
  >   printf '%s\n' "$psi" > g.mfotl
  >   echo "=== $phi"
  >   verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out 2>&1
  >   verimon -no_rw -sig cov.sig -formula g.mfotl -log cov.log > g.out 2>&1
  >   verimon -nonewlastts -sig cov.sig -formula f.mfotl -log cov.log > f2.out 2>&1
  >   verimon -no_rw -nonewlastts -sig cov.sig -formula g.mfotl -log cov.log > g2.out 2>&1
  >   cat f.out
  >   cmp f.out g.out && cmp f2.out g2.out
  > done <<'EOF'
  > P(x) SINCE[1,2] NOT Q(x)
  > FRZ q(x) = P(x) IN P(x) SINCE[1,2] (q(x) AND NOT Q(x))
  > P(x) UNTIL[1,2] NOT Q(x)
  > FRZ q(x) = P(x) IN P(x) UNTIL[1,2] (q(x) AND NOT Q(x))
  > (P(x) AND NOT S(x)) SINCE[1,*) ((x > 6) OR NOT Q(x))
  > FRZ q(x) = P(x) IN (P(x) AND NOT S(x)) SINCE[1,*) ((q(x) AND x > 6) OR (q(x) AND NOT Q(x)))
  > (x > 5) SINCE[0,*) (P(x) OR S(x))
  > (P(x) OR S(x)) OR ((ONCE[0,*) (P(x) OR S(x))) AND x > 5)
  > R(x,y) SINCE[1,3] P(x)
  > FRZ q(x,y) = R(x,y) IN R(x,y) SINCE[1,3] (q(x,y) AND P(x))
  > EXISTS y. EXISTS z. P(y) AND ((S(x) AND P(z)) SINCE[1,2] NOT Q(x))
  > EXISTS y. EXISTS z. P(y) AND (FRZ q(z,y,x) = S(x) AND P(z) AND P(y) IN (S(x) AND P(z)) SINCE[1,2] (q(z,y,x) AND NOT Q(x)))
  > S(x) AND ONCE[1,3] (x < 8)
  > FRZ q(x) = S(x) IN q(x) AND ONCE[1,3] (q(x) AND x < 8)
  > S(x) AND ((NOT Q(x)) SINCE[0,3] (x < 8))
  > FRZ q(x) = S(x) IN q(x) AND ((NOT Q(x)) SINCE[0,3] (q(x) AND x < 8))
  > S(x) AND ((x < 9) UNTIL[1,3] NOT Q(x))
  > FRZ q(x) = S(x) IN q(x) AND ((q(x) AND x < 9) UNTIL[1,3] (q(x) AND NOT Q(x)))
  > EOF
  === P(x) SINCE[1,2] NOT Q(x)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (2)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  === P(x) UNTIL[1,2] NOT Q(x)
  @0 (time point 0): (1) (6)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6) (8)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (8)
  === (P(x) AND NOT S(x)) SINCE[1,*) ((x > 6) OR NOT Q(x))
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (2)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (7)
  @9 (time point 6): (9)
  @10 (time point 7): (8)
  === (x > 5) SINCE[0,*) (P(x) OR S(x))
  @0 (time point 0): (1) (6)
  @1 (time point 1): (1) (6) (7)
  @1 (time point 2): (6) (7)
  @2 (time point 3): (2) (6) (7)
  @4 (time point 4): (6) (7) (8)
  @5 (time point 5): (6) (7) (8)
  @9 (time point 6): (6) (7) (8) (9)
  @10 (time point 7): (6) (7) (8) (9)
  @11 (time point 8): (6) (7) (8) (9)
  === R(x,y) SINCE[1,3] P(x)
  @1 (time point 1): (1,1)
  @4 (time point 4): (2,2)
  @5 (time point 5): (6,6)
  === EXISTS y. EXISTS z. P(y) AND ((S(x) AND P(z)) SINCE[1,2] NOT Q(x))
  @2 (time point 3): (7)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === S(x) AND ONCE[1,3] (x < 8)
  @1 (time point 1): (1)
  @2 (time point 3): (7)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  === S(x) AND ((NOT Q(x)) SINCE[0,3] (x < 8))
  @0 (time point 0): (6)
  @1 (time point 1): (1)
  @2 (time point 3): (7)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  === S(x) AND ((x < 9) UNTIL[1,3] NOT Q(x))
  @0 (time point 0): (6)
  @1 (time point 1): (1)
  @2 (time point 3): (7)
  @9 (time point 6): (8)
  $ for tail in '' ' AND NOT Q(w)'; do
  >   nest '(S(x) AND S(z) AND ' ') SINCE[1,2] NOT Q(x)' > f.mfotl
  >   echo "EXISTS z. EXISTS y. S(y) AND $(cat f.mfotl)$tail" > g.mfotl
  >   timeout 10 verimon -sig cov.sig -formula g.mfotl -check
  > done
  The sequence of free variables is: (x)
  The analyzed formula is monitorable.
  The sequence of free variables is: (x,w)
  The analyzed formula is NOT monitorable: not monitorable

The left operand of a since restricts the right one if it is small (small) or if no outer conjunct
binds all variables. A large one, such as ONCE S(x), would be joined as a whole at each time
point, so the outer conjunct is frozen instead. On this log, where 200 new values enter ONCE S(x) at
each time point, that takes a fraction of a second.

  $ awk 'BEGIN { for (i = 0; i < 400; i++) { printf "@%d", i; if (i % 10 == 9) printf " G(%d,%d)", 7*i, 9*i;
  >     for (j = 0; j < 200; j++) printf " S(%d)", 200*i+j; print " Q(63);" } }' > grow.log
  $ while IFS= read -r phi; do
  >   printf '%s\n' "$phi" > f.mfotl
  >   timeout 6 verimon -sig many.sig -formula f.mfotl -log grow.log > f.out || echo "exit code $?"
  >   wc -l < f.out
  > done <<'EOF'
  > G(x,y) AND ((ONCE S(x)) SINCE[1,2] NOT Q(x))
  > G(x,y) AND ONCE[0,2] ((ONCE S(x)) SINCE[1,2] NOT Q(x))
  > G(x,y) AND NOT ((ONCE S(x)) SINCE[1,2] NOT Q(x))
  > G(x,y) AND ((ONCE S(x)) SINCE[0,2] (x > 100))
  > EOF
  39
  39
  1
  39

A since or until whose interval contains 0 is split (split_0) if its right operand misses variables
that the left one binds: only the case where the current time point is the witness needs the outer
conjunct. A negated right operand gives the dual instead (dual_since), also below another operator.
In the last two formulas the outer conjunct is frozen, because the left operand is large.
Each formula gives the verdicts of the one below it, which has the freeze.

  $ while IFS= read -r phi && IFS= read -r psi; do
  >   printf '%s\n' "$phi" > f.mfotl
  >   printf '%s\n' "$psi" > g.mfotl
  >   echo "=== $phi"
  >   verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out
  >   verimon -nonewlastts -sig cov.sig -formula f.mfotl -log cov.log > f2.out
  >   verimon -no_rw -sig cov.sig -formula g.mfotl -log cov.log > g.out
  >   verimon -no_rw -nonewlastts -sig cov.sig -formula g.mfotl -log cov.log > g2.out
  >   cat f.out
  >   cmp f.out g.out && cmp f2.out g2.out
  > done <<'EOF'
  > P(x) AND ((P(x) AND P(x)) SINCE[0,3] (x < 8))
  > FRZ q(x) = P(x) IN q(x) AND (P(x) SINCE[0,3] (q(x) AND x < 8))
  > P(x) AND ((P(x) AND P(x)) SINCE[0,0] (x < 7 OR NOT P(x)))
  > FRZ q(x) = P(x) IN q(x) AND (P(x) SINCE[0,0] ((q(x) AND x < 7) OR (q(x) AND NOT P(x))))
  > P(x) AND NOT (P(x) SINCE[0,*) (x < 7))
  > P(x) AND NOT (FRZ q(x) = P(x) IN q(x) AND (P(x) SINCE[0,*) (q(x) AND x < 7)))
  > S(x) AND ONCE[0,2] (P(x) SINCE[0,3] (x < 8))
  > FRZ q(x) = S(x) IN q(x) AND ONCE[0,2] (P(x) SINCE[0,3] ((q(x) AND x < 8)))
  > S(x) AND EVENTUALLY[0,2] ((P(x) AND P(x)) UNTIL[0,3] (x < 7))
  > FRZ q(x) = S(x) IN q(x) AND EVENTUALLY[0,2] (P(x) UNTIL[0,3] (q(x) AND x < 7))
  > (R(x,y) AND P(x)) AND ONCE[0,5] (R(x,y) SINCE[0,2] P(x))
  > FRZ q(x,y) = R(x,y) AND P(x) IN q(x,y) AND ONCE[0,5] (R(x,y) SINCE[0,2] (q(x,y) AND P(x)))
  > S(x) AND ONCE[0,2] (P(x) SINCE[0,3] NOT P(x))
  > FRZ q(x) = S(x) IN q(x) AND ONCE[0,2] (P(x) SINCE[0,3] (q(x) AND NOT P(x)))
  > S(x) AND ONCE[0,2] (P(x) UNTIL[0,3] NOT P(x))
  > FRZ q(x) = S(x) IN q(x) AND ONCE[0,2] (P(x) UNTIL[0,3] (q(x) AND NOT P(x)))
  > S(y) AND ONCE[0,2] ((NOT Q(x)) SINCE[1,3] (P(x) SINCE[1,2] (x = y)))
  > FRZ q(y) = S(y) IN q(y) AND ONCE[0,2] ((NOT Q(x)) SINCE[1,3] (P(x) SINCE[1,2] (q(y) AND x = y)))
  > (P(x) AND P(y)) AND (R(y,y) UNTIL[1,5] (P(x) AND NOT Q(y)))
  > FRZ q(x,y) = P(x) AND P(y) IN q(x,y) AND (R(y,y) UNTIL[1,5] (q(x,y) AND P(x) AND NOT Q(y)))
  > P(x) AND ((ONCE S(x)) SINCE[0,2] (x > 5))
  > FRZ q(x) = P(x) IN q(x) AND ((ONCE S(x)) SINCE[0,2] (q(x) AND x > 5))
  > P(x) AND ONCE[0,2] ((ONCE[0,5] S(x)) SINCE[1,2] NOT Q(x))
  > FRZ q(x) = P(x) IN q(x) AND ONCE[0,2] ((ONCE[0,5] S(x)) SINCE[1,2] (q(x) AND NOT Q(x)))
  > EOF
  === P(x) AND ((P(x) AND P(x)) SINCE[0,3] (x < 8))
  @0 (time point 0): (1) (6)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @10 (time point 7): (6)
  === P(x) AND ((P(x) AND P(x)) SINCE[0,0] (x < 7 OR NOT P(x)))
  @0 (time point 0): (1) (6)
  @1 (time point 1): (6)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  === P(x) AND NOT (P(x) SINCE[0,*) (x < 7))
  @1 (time point 1): (7)
  @1 (time point 2): (7)
  @4 (time point 4): (8)
  @5 (time point 5): (7)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (8)
  @11 (time point 8): (9)
  === S(x) AND ONCE[0,2] (P(x) SINCE[0,3] (x < 8))
  @0 (time point 0): (6)
  @1 (time point 1): (1)
  @2 (time point 3): (7)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  === S(x) AND EVENTUALLY[0,2] ((P(x) AND P(x)) UNTIL[0,3] (x < 7))
  @0 (time point 0): (6)
  @1 (time point 1): (1)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  === (R(x,y) AND P(x)) AND ONCE[0,5] (R(x,y) SINCE[0,2] P(x))
  @0 (time point 0): (1,1)
  @5 (time point 5): (6,6)
  @10 (time point 7): (6,6)
  === S(x) AND ONCE[0,2] (P(x) SINCE[0,3] NOT P(x))
  @1 (time point 1): (1)
  @2 (time point 3): (7)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === S(x) AND ONCE[0,2] (P(x) UNTIL[0,3] NOT P(x))
  @0 (time point 0): (6)
  @1 (time point 1): (1)
  @2 (time point 3): (7)
  @9 (time point 6): (8)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === S(y) AND ONCE[0,2] ((NOT Q(x)) SINCE[1,3] (P(x) SINCE[1,2] (x = y)))
  @5 (time point 5): (6,6)
  === (P(x) AND P(y)) AND (R(y,y) UNTIL[1,5] (P(x) AND NOT Q(y)))
  @0 (time point 0): (6,1)
  @5 (time point 5): (6,6)
  === P(x) AND ((ONCE S(x)) SINCE[0,2] (x > 5))
  @0 (time point 0): (6)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  === P(x) AND ONCE[0,2] ((ONCE[0,5] S(x)) SINCE[1,2] NOT Q(x))
  @1 (time point 1): (6)
  @2 (time point 3): (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)

Such operators nested in the left operand do not double the formula.

  $ nest 'ONCE[0,2] ((P(x) AND ' ') SINCE[0,2] (x > 3))' > f.mfotl
  $ echo "P(x) AND $(cat f.mfotl)" > g.mfotl
  $ timeout 10 verimon -sig cov.sig -formula g.mfotl -check
  The sequence of free variables is: (x)
  The analyzed formula is monitorable.

Before the rewriting, a conjunct that binds its variables only after its own rewriting comes before
the others (sched_conjuncts). Each formula gives the verdicts of the one below it.

  $ while IFS= read -r phi && IFS= read -r psi; do
  >   printf '%s\n' "$phi" > f.mfotl
  >   printf '%s\n' "$psi" > g.mfotl
  >   verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out
  >   verimon -no_rw -sig cov.sig -formula g.mfotl -log cov.log > g.out
  >   cat f.out
  >   cmp f.out g.out
  > done <<'EOF'
  > ((NOT R(x,0)) RELEASE[1,1] Q(x)) AND (EXISTS z. (P(z) AND P(x)) AND ONCE[0,0] (z = x + 1))
  > FRZ q(x) = (EXISTS z. (P(z) AND P(x)) AND z = x + 1) IN q(x) AND ((q(x) AND NOT R(x,0)) RELEASE[1,1] (q(x) AND Q(x)))
  > ((R(x,y) OR (NOT R(x,x))) AND ((P(y) AND R(x,y)) UNTIL[1,1] (NOT S(x)))) SINCE[1,1] (NOT S(y))
  > LET a(x,y) = (LET u(x,y) = (P(y) AND R(x,y)) UNTIL[1,1] ((PREVIOUS (P(y) AND R(x,y))) AND NOT S(x)) IN (u(x,y) AND R(x,y)) OR (u(x,y) AND NOT R(x,x))) IN a(x,y) SINCE[1,1] ((NEXT a(x,y)) AND NOT S(y))
  > EOF
  @1 (time point 1): (6)
  @5 (time point 5): (6)
  @9 (time point 6): (8)
  @10 (time point 7): (6,6)

A trigger or release gets the outer conjunct also if only its right operand needs it. The dual form
goes from the inside out: ONCE around a since with a negated right operand becomes the negation of
PAST_ALWAYS around a trigger (dual_since).

  $ while IFS= read -r phi && IFS= read -r psi; do
  >   printf '%s\n' "$phi" > f.mfotl
  >   printf '%s\n' "$psi" > g.mfotl
  >   echo "=== $phi"
  >   verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out
  >   verimon -no_rw -sig cov.sig -formula g.mfotl -log cov.log > g.out
  >   cat f.out
  >   cmp f.out g.out
  > done <<'EOF'
  > P(x) AND ALWAYS[1,5] NOT Q(x)
  > P(x) AND NOT EVENTUALLY[1,5] Q(x)
  > EXISTS z. R(z,y) AND ((R(y,x) AND S(x)) UNTIL[1,3] (NOT P(x)))
  > EXISTS z. R(z,y) AND ((R(y,x) AND S(x)) UNTIL[1,3] ((PREVIOUS (R(y,x) AND S(x))) AND NOT P(x)))
  > S(x) AND PAST_ALWAYS[0,4] (x > 6)
  > S(x) AND NOT (FRZ q(x) = S(x) IN q(x) AND ONCE[0,4] (q(x) AND x <= 6))
  > (P(x) SINCE[1,3] NOT Q(x)) AND NOT ONCE[0,1] (S(x) SINCE[0,3] NOT P(x))
  > LET a(x) = P(x) SINCE[1,3] ((NEXT P(x)) AND NOT Q(x)) IN a(x) AND NOT (FRZ q(x) = a(x) IN q(x) AND ONCE[0,1] (S(x) SINCE[0,3] (q(x) AND NOT P(x))))
  > EOF
  === P(x) AND ALWAYS[1,5] NOT Q(x)
  @0 (time point 0): (1)
  @1 (time point 1): (6)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (8)
  @11 (time point 8): (9)
  === EXISTS z. R(z,y) AND ((R(y,x) AND S(x)) UNTIL[1,3] (NOT P(x)))
  @10 (time point 7): (6,6)
  === S(x) AND PAST_ALWAYS[0,4] (x > 6)
  @2 (time point 3): (7)
  @9 (time point 6): (8)
  @11 (time point 8): (9)
  === (P(x) SINCE[1,3] NOT Q(x)) AND NOT ONCE[0,1] (S(x) SINCE[0,3] NOT P(x))
  @1 (time point 1): (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6)
  @10 (time point 7): (8)
