A conjunct alpha that binds the free variables of an operand of a temporal operator is frozen
into it (rewrite in Rewriting.thy): alpha AND ONCE[1,2] NOT Q(x) becomes
FRZ q(x) = alpha IN q(x) AND ONCE[1,2] (q(x) AND NOT Q(x)).  The atom q(x) takes the place of alpha
also outside the operator, where it holds exactly where alpha does, so that alpha occurs once in
the result.  Each formula below is rewritten by one of the freeze rules (ONCE, EVENTUALLY, SINCE
and UNTIL with the conjunct frozen into either operand, RELEASE, TRIGGER, and frozen conjuncts that
contain PAST_ALWAYS and ALWAYS, which the front end turns into a TRIGGER and a RELEASE).  In the
last six, the body of the freeze contains a subformula with a temporal operator that does not
depend on the frozen predicate, which is bound with LET outside the freeze (float_opt in
Freeze_Floating.thy). Each formula comes with the hand-written frozen form, which is monitorable
without the rewriting, and both give the same verdicts, with the default flags and with
-nonewlastts.

  $ while IFS= read -r phi && IFS= read -r psi; do
  >   printf '%s\n' "$phi" > f.mfotl
  >   printf '%s\n' "$psi" > g.mfotl
  >   echo "=== $phi"
  >   verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out 2>&1
  >   verimon -sig cov.sig -formula g.mfotl -log cov.log > g.out 2>&1
  >   verimon -nonewlastts -sig cov.sig -formula f.mfotl -log cov.log > f2.out 2>&1
  >   verimon -nonewlastts -sig cov.sig -formula g.mfotl -log cov.log > g2.out 2>&1
  >   cat f.out
  >   cmp -s f.out g.out && cmp -s f2.out g2.out && echo "same as $psi"
  > done < pairs.txt
  === P(x) AND ONCE[1,2] NOT Q(x)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  same as FRZ q(x) = P(x) IN q(x) AND ONCE[1,2] (q(x) AND NOT Q(x))
  === P(x) AND ONCE[0,2] (x > 5)
  @0 (time point 0): (6)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  same as FRZ q(x) = P(x) IN q(x) AND ONCE[0,2] (q(x) AND x > 5)
  === P(x) AND EVENTUALLY[1,2] NOT Q(x)
  @0 (time point 0): (1) (6)
  @1 (time point 1): (6)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6) (8)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (8)
  same as FRZ q(x) = P(x) IN q(x) AND EVENTUALLY[1,2] (q(x) AND NOT Q(x))
  === P(x) AND ((x > 5) SINCE[0,3] S(x))
  @0 (time point 0): (6)
  @1 (time point 1): (6)
  @2 (time point 3): (6)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  same as FRZ q(x) = P(x) IN q(x) AND ((q(x) AND x > 5) SINCE[0,3] S(x))
  === P(x) AND (S(x) SINCE[0,3] (x > 5))
  @0 (time point 0): (6)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  same as FRZ q(x) = P(x) IN q(x) AND (S(x) SINCE[0,3] (q(x) AND x > 5))
  === P(x) AND ((x > 5) UNTIL[0,3] S(x))
  @0 (time point 0): (6)
  @1 (time point 1): (7)
  @1 (time point 2): (7)
  @2 (time point 3): (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  same as FRZ q(x) = P(x) IN q(x) AND ((q(x) AND x > 5) UNTIL[0,3] S(x))
  === P(x) AND (S(x) UNTIL[1,3] (x > 5))
  @0 (time point 0): (6)
  @9 (time point 6): (8)
  @10 (time point 7): (6)
  same as FRZ q(x) = P(x) IN q(x) AND (S(x) UNTIL[1,3] (q(x) AND x > 5))
  === P(x) AND ((x > 5) RELEASE[1,3] S(x))
  @0 (time point 0): (6)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  same as FRZ q(x) = P(x) IN q(x) AND ((q(x) AND x > 5) RELEASE[1,3] (q(x) AND S(x)))
  === P(x) AND ((x > 5) TRIGGER[0,3] S(x))
  @0 (time point 0): (6)
  @5 (time point 5): (6)
  @9 (time point 6): (8)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  same as FRZ q(x) = P(x) IN q(x) AND ((q(x) AND x > 5) TRIGGER[0,3] (q(x) AND S(x)))
  === P(x) AND ((x > 5) TRIGGER[1,3] S(x))
  @0 (time point 0): (1) (6)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @9 (time point 6): (8) (9)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  same as FRZ q(x) = P(x) IN q(x) AND ((q(x) AND x > 5) TRIGGER[1,3] (q(x) AND S(x)))
  === (P(x) AND PAST_ALWAYS[0,1] P(x)) AND ONCE[1,2] NOT Q(x)
  @1 (time point 1): (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6)
  @10 (time point 7): (8)
  same as FRZ q(x) = P(x) AND PAST_ALWAYS[0,1] P(x) IN q(x) AND ONCE[1,2] (q(x) AND NOT Q(x))
  === (P(x) AND ALWAYS[0,1] P(x)) AND ONCE[1,2] NOT Q(x)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @11 (time point 8): (9)
  same as FRZ q(x) = P(x) AND ALWAYS[0,1] P(x) IN q(x) AND ONCE[1,2] (q(x) AND NOT Q(x))
  === R(x,y) AND ONCE[1,2] NOT Q(y)
  @1 (time point 1): (3,3)
  @1 (time point 2): (2,2) (5,4)
  @2 (time point 3): (3,3) (4,5)
  @4 (time point 4): (2,2) (5,4)
  @5 (time point 5): (4,5) (6,6)
  @10 (time point 7): (6,6) (7,8)
  @11 (time point 8): (7,8)
  same as FRZ q(x,y) = R(x,y) IN q(x,y) AND ONCE[1,2] (q(x,y) AND NOT Q(y))
  === (P(x) AND ONCE[1,2] NOT Q(x)) AND ONCE[1,2] NOT Q(x)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  same as FRZ q(x) = (FRZ q(x) = P(x) IN q(x) AND ONCE[1,2] (q(x) AND NOT Q(x))) IN q(x) AND ONCE[1,2] (q(x) AND NOT Q(x))
  === P(x) AND ((x > 5) SINCE[0,3] (ONCE[1,2] S(x)))
  @1 (time point 1): (6)
  @2 (time point 3): (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @10 (time point 7): (8)
  same as LET qq(x) = ONCE[1,2] S(x) IN FRZ q(x) = P(x) IN q(x) AND ((q(x) AND x > 5) SINCE[0,3] qq(x))
  === P(x) AND ((ONCE[0,5] S(x)) SINCE[1,3] NOT Q(x))
  @1 (time point 1): (6)
  @2 (time point 3): (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  same as LET qq(x) = ONCE[0,5] S(x) IN FRZ q(x) = P(x) IN q(x) AND (qq(x) SINCE[1,3] (q(x) AND NOT Q(x)))
  === P(x) AND ((x > 5) UNTIL[0,3] (ONCE[1,2] S(x)))
  @0 (time point 0): (6)
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (6)
  @9 (time point 6): (8)
  @10 (time point 7): (6) (8)
  same as LET qq(x) = ONCE[1,2] S(x) IN FRZ q(x) = P(x) IN q(x) AND ((q(x) AND x > 5) UNTIL[0,3] qq(x))
  === P(x) AND ((ONCE[0,5] S(x)) UNTIL[1,3] NOT Q(x))
  @0 (time point 0): (6)
  @1 (time point 1): (6)
  @2 (time point 3): (6)
  @4 (time point 4): (6)
  @9 (time point 6): (8)
  @10 (time point 7): (8)
  same as LET qq(x) = ONCE[0,5] S(x) IN FRZ q(x) = P(x) IN q(x) AND (qq(x) UNTIL[1,3] (q(x) AND NOT Q(x)))
  === P(x) AND ((NOT (EXISTS y. ONCE[1,1] S(y))) SINCE[1,3] NOT Q(x))
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  same as LET qq() = EXISTS y. ONCE[1,1] S(y) IN FRZ q(x) = P(x) IN q(x) AND ((NOT qq()) SINCE[1,3] (q(x) AND NOT Q(x)))
  === (P(x) AND ONCE[0,9] S(x)) SINCE[1,2] NOT Q(x)
  @1 (time point 1): (6)
  @4 (time point 4): (6)
  @5 (time point 5): (6) (7)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)
  same as LET qq(x) = P(x) AND ONCE[0,9] S(x) IN FRZ q(x) = P(x) IN qq(x) SINCE[1,2] (q(x) AND NOT Q(x))

A freeze nested in the frozen conjunct: alpha is frozen once per level, and the result grows
linearly with the depth.  At depth 9 the check and the monitor take less than a second; the
formula is equivalent to the one of depth 1 and to the hand-written nested freezes, which are
monitorable as they are.

  $ timeout 20 verimon -sig cov.sig -formula d9.mfotl -check
  The sequence of free variables is: (x)
  The analyzed formula is monitorable.
  $ timeout 20 verimon -sig cov.sig -formula d9.mfotl -log cov.log > d9.out
  $ verimon -sig cov.sig -formula d1.mfotl -log cov.log > d1.out
  $ verimon -no_rw -sig cov.sig -formula d9_frz.mfotl -log cov.log > d9_frz.out
  $ cmp d1.out d9.out && cmp d1.out d9_frz.out && cat d9.out
  @1 (time point 1): (6) (7)
  @1 (time point 2): (7)
  @2 (time point 3): (2) (6)
  @4 (time point 4): (6) (8)
  @5 (time point 5): (6) (7)
  @10 (time point 7): (6) (8)
  @11 (time point 8): (9)

In (alpha AND gamma) SINCE[1,2] beta, the conjunct alpha frozen into beta also holds in the left
operand at the earlier time points, where the frozen atom does not stand for it.  alpha is bound
once with LET to a fresh predicate, whose atom is both the frozen formula and the conjunct in the
left operand: ((P(x) AND R(x,x)) AND S(x)) SINCE[1,2] NOT Q(x) becomes LET qq(x) = P(x) AND R(x,x)
IN FRZ q(x) = qq(x) IN (qq(x) AND S(x)) SINCE[1,2] (q(x) AND NOT Q(x)).  s7.mfotl nests this since
seven times in alpha; s7_frz.mfotl is the same nesting written with LET and FRZ, monitorable as it
is.  Both give the verdicts of the depth-1 formula s1.mfotl.

  $ timeout 20 verimon -sig cov.sig -formula s7.mfotl -check
  The sequence of free variables is: (x)
  The analyzed formula is monitorable.
  $ for f in s1 s7; do verimon -sig cov.sig -formula $f.mfotl -log h.log > $f.out; done
  $ verimon -no_rw -sig cov.sig -formula s7_frz.mfotl -log h.log > s7_frz.out
  $ cmp s1.out s7.out && cmp s1.out s7_frz.out && cat s7.out
  @2 (time point 2): (1)
  @3 (time point 3): (1)

The sharing next to the shared right operand of a trigger (h2.mfotl: LET q(x) = P(x) AND S(x) IN
(q(x) AND x > 5) TRIGGER[0,3] q(x)), and a frozen conjunct that itself contains a freeze
(h1.mfotl): when the inner freeze becomes a LET, the atom is hoisted out of the ONCE into the
conjunction that already has it as its left operand, and it is kept once there.  Both give the
verdicts of their hand-written forms, monitorable as they are.

  $ for f in h1 h2; do
  >   verimon -sig cov.sig -formula $f.mfotl -log h.log > $f.out
  >   verimon -no_rw -sig cov.sig -formula ${f}_frz.mfotl -log h.log > ${f}_frz.out
  >   cmp $f.out ${f}_frz.out && cat $f.out
  > done
  @2 (time point 2): (1,1)
  @1 (time point 1): (1) (2)
  @2 (time point 2): (1)

Nested sinces whose left operands are conjunctions give freezes nested in the bodies of freezes.
A freeze node starts with several copies of its body's initial state; the initial state holds one
value for them, which the compiler and the check for uncovered nodes treat once, and the safety
check of a conjunction checks each conjunct once.  Forty levels of the three shapes
((alpha AND R(x,x)) AND S(x), alpha AND S(x), S(x) AND (alpha AND R(x,x)), each the left operand
of SINCE[1,2] NOT Q(x)) are checked at once.

  $ for f in a40 b40 c40; do timeout 20 verimon -sig cov.sig -formula $f.mfotl -check; done
  The sequence of free variables is: (x)
  The analyzed formula is monitorable.
  The sequence of free variables is: (x)
  The analyzed formula is monitorable.
  The sequence of free variables is: (x)
  The analyzed formula is monitorable.

The inner freeze does not depend on the outer frozen predicate, so the subformula that contains it
is bound with LET outside the outer freeze, and the evaluation time per time point grows linearly
with the depth, not by a constant factor per level. Sixteen levels of five shapes run over a log at
once: the three above, S(x) AND (alpha SINCE[1,2] NOT Q(x)) and (alpha AND S(x)) UNTIL[1,2] NOT
Q(x). They give the verdicts of the nests written with LET, which are monitorable as they are.

  $ nest () {
  >   phi='P(x)'
  >   for i in $(seq 16); do phi="($1$phi$2)"; done
  >   printf '%s\n' "$phi"
  > }
  $ while IFS='|' read -r a b c d; do
  >   echo "=== $a alpha $b"
  >   nest "$a" "$b" > f.mfotl
  >   nest "$c" "$d" > g.mfotl
  >   timeout 20 verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out
  >   timeout 20 verimon -no_rw -sig cov.sig -formula g.mfotl -log cov.log > g.out
  >   cat f.out
  >   cmp f.out g.out
  > done <<'EOF'
  > ((| AND R(x,x)) AND S(x)) SINCE[1,2] NOT Q(x)|LET qq(x) = | AND R(x,x) IN FRZ q(x) = qq(x) IN (qq(x) AND S(x)) SINCE[1,2] (q(x) AND NOT Q(x))
  > (| AND S(x)) SINCE[1,2] NOT Q(x)|LET qq(x) = | AND S(x) IN FRZ q(x) = S(x) IN qq(x) SINCE[1,2] (q(x) AND NOT Q(x))
  > (S(x) AND (| AND R(x,x))) SINCE[1,2] NOT Q(x)|LET qq(x) = | AND R(x,x) IN FRZ q(x) = S(x) IN (S(x) AND qq(x)) SINCE[1,2] (q(x) AND NOT Q(x))
  > S(x) AND (| SINCE[1,2] NOT Q(x))|LET qq(x) = | IN FRZ q(x) = S(x) IN q(x) AND (qq(x) SINCE[1,2] (q(x) AND NOT Q(x)))
  > (| AND S(x)) UNTIL[1,2] NOT Q(x)|LET qq(x) = | AND S(x) IN qq(x) UNTIL[1,2] ((ONCE[1,2] S(x)) AND NOT Q(x))
  > EOF
  === (( alpha  AND R(x,x)) AND S(x)) SINCE[1,2] NOT Q(x)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  === ( alpha  AND S(x)) SINCE[1,2] NOT Q(x)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === (S(x) AND ( alpha  AND R(x,x))) SINCE[1,2] NOT Q(x)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  === S(x) AND ( alpha  SINCE[1,2] NOT Q(x))
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === ( alpha  AND S(x)) UNTIL[1,2] NOT Q(x)
  @0 (time point 0): (6)
  @9 (time point 6): (8)

The same holds for an inner freeze in the operand into which the outer conjunct is frozen, in the
body of a further temporal operator, and for freezes that the formula itself contains.  Sixteen
levels of each run over the log at once.  The second form of each line does not nest its freezes,
or has none.

  $ while IFS='|' read -r a b c d; do
  >   echo "=== $a alpha $b"
  >   nest "$a" "$b" > f.mfotl
  >   nest "$c" "$d" > g.mfotl
  >   timeout 20 verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out
  >   timeout 20 verimon -nonewlastts -sig cov.sig -formula f.mfotl -log cov.log > f2.out
  >   timeout 20 verimon -no_rw -sig cov.sig -formula g.mfotl -log cov.log > g.out
  >   timeout 20 verimon -no_rw -nonewlastts -sig cov.sig -formula g.mfotl -log cov.log > g2.out
  >   cat f.out
  >   cmp f.out g.out && cmp f2.out g2.out
  > done <<'EOF'
  > ONCE[0,3] ((| AND S(x)) SINCE[1,2] NOT Q(x))|LET qq(x) = | AND S(x) IN ONCE[0,3] (FRZ q(x) = S(x) IN qq(x) SINCE[1,2] (q(x) AND NOT Q(x)))
  > S(x) AND ONCE[1,2] (NOT Q(x) OR |)|(S(x) AND ONCE[1,2] |) OR (FRZ q(x) = S(x) IN ONCE[1,2] (q(x) AND NOT Q(x)))
  > S(x) AND EVENTUALLY[1,2] (NOT Q(x) OR |)|(S(x) AND EVENTUALLY[1,2] |) OR (FRZ q(x) = S(x) IN EVENTUALLY[1,2] (q(x) AND NOT Q(x)))
  > FRZ q(x) = S(x) IN ONCE[0,2] (q(x) AND (FRZ q(x) = P(x) IN ONCE[0,1] (q(x) OR |)))|S(x) AND ONCE[0,2] (P(x) OR ONCE[0,1] |)
  > EOF
  === ONCE[0,3] (( alpha  AND S(x)) SINCE[1,2] NOT Q(x))
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  @11 (time point 8): (6) (9)
  === S(x) AND ONCE[1,2] (NOT Q(x) OR  alpha )
  @2 (time point 3): (7)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  @11 (time point 8): (9)
  === S(x) AND EVENTUALLY[1,2] (NOT Q(x) OR  alpha )
  @0 (time point 0): (6)
  @1 (time point 1): (1)
  @2 (time point 3): (7)
  @9 (time point 6): (8)
  === FRZ q(x) = S(x) IN ONCE[0,2] (q(x) AND (FRZ q(x) = P(x) IN ONCE[0,1] (q(x) OR  alpha )))
  @0 (time point 0): (6)
  @1 (time point 1): (1)
  @2 (time point 3): (7)
  @5 (time point 5): (6)
  @9 (time point 6): (8)
  @10 (time point 7): (6)
  @11 (time point 8): (9)

A subformula that is floated out has its free variables renumbered (y is the second variable here),
and the names of the definitions differ from all names in the formula.  With -no_rw, nothing is
floated; the verdicts are the same.

  $ while IFS= read -r phi; do
  >   printf '%s\n' "$phi" > f.mfotl
  >   echo "=== $phi"
  >   verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out 2>&1
  >   verimon -no_rw -sig cov.sig -formula f.mfotl -log cov.log > g.out 2>&1
  >   cat f.out
  >   cmp -s f.out g.out && echo "same as -no_rw"
  > done << 'EOF'
  > FRZ q(x) = P(x) IN ONCE[0,2] ((q(x) AND R(x,y)) AND ONCE[0,3] Q(y))
  > FRZ _0(x) = P(x) IN ONCE[0,2] ((_0(x) AND R(x,y)) AND ONCE[0,3] Q(y))
  > LET __0(y) = ONCE[0,3] Q(y) IN FRZ _0(x) = P(x) IN ONCE[0,2] ((_0(x) AND R(x,y)) AND ONCE[0,1] __0(y))
  > EOF
  === FRZ q(x) = P(x) IN ONCE[0,2] ((q(x) AND R(x,y)) AND ONCE[0,3] Q(y))
  @0 (time point 0): (1,1)
  same as -no_rw
  === FRZ _0(x) = P(x) IN ONCE[0,2] ((_0(x) AND R(x,y)) AND ONCE[0,3] Q(y))
  @0 (time point 0): (1,1)
  same as -no_rw
  === LET __0(y) = ONCE[0,3] Q(y) IN FRZ _0(x) = P(x) IN ONCE[0,2] ((_0(x) AND R(x,y)) AND ONCE[0,1] __0(y))
  @0 (time point 0): (1,1)
  @5 (time point 5): (6,6)
  same as -no_rw
