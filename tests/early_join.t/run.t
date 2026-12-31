In a multiway conjunction, the conjuncts that are known at the current time point are joined on their
own if one of them is a predicate of the log that has the variables of the others, so that only the
result waits for the conjuncts that refer to the future (early_opt, Early_Join.thy). Each formula gives
the same verdicts as with binary conjunctions (-no_mw), in the same order of columns.

The first ones are nested: a window and a negated window below a predicate, a since, two predicates
that each have conjuncts of their own, a predicate below a quantifier, a definition that refers to the
future (used twice, as it is inlined otherwise), and a conjunction in the operand of a window. The
others stay: no conjunct refers to the future, only one does not, only windows have the variables of
the others, the windows have a variable that the predicate lacks, and a definition names the window.

  $ while read -r f; do
  >   echo "=== $f"
  >   printf '%s\n' "$f" > f.mfotl
  >   timeout 10 verimon -sig cov.sig -formula f.mfotl -log cov.log > f.out
  >   timeout 10 verimon -no_mw -sig cov.sig -formula f.mfotl -log cov.log > g.out
  >   head -3 f.out
  >   cmp f.out g.out
  > done <<'EOF'
  > R(x,y) AND (ONCE[0,5] P(x)) AND EVENTUALLY[0,3] P(y)
  > R(x,y) AND (NOT ONCE[1,2] R(x,y)) AND NOT NEXT[0,3] P(y)
  > R(x,y) AND ((NOT S(x)) SINCE[0,5] R(x,y)) AND NOT EVENTUALLY[0,3] S(y)
  > R(x,y) AND (ONCE[0,5] P(x)) AND R(y,z) AND (ONCE[0,5] R(z,z)) AND NOT EVENTUALLY[0,1] S(z)
  > (EXISTS z. R(x,z)) AND (ONCE[0,2] P(x)) AND EVENTUALLY[0,3] P(x)
  > LET f(x) = EVENTUALLY[0,3] P(x) IN R(x,y) AND (ONCE[0,5] P(x)) AND f(x) AND f(y)
  > ONCE[0,2] (R(x,y) AND (ONCE[0,5] P(x)) AND NOT NEXT P(y))
  > R(x,y) AND (ONCE[0,5] P(x)) AND NOT S(y)
  > R(x,y) AND (NEXT P(x)) AND NOT EVENTUALLY[0,3] S(y)
  > (ONCE[0,5] R(x,y)) AND (ONCE[0,5] P(x)) AND EVENTUALLY[0,3] P(y)
  > R(x,y) AND (ONCE[0,5] R(y,z)) AND NOT EVENTUALLY[0,1] S(z)
  > LET o(x,y) = ONCE[0,5] R(x,y) IN o(x,y) AND o(y,x) AND EVENTUALLY[0,3] P(y)
  > EOF
  === R(x,y) AND (ONCE[0,5] P(x)) AND EVENTUALLY[0,3] P(y)
  @0 (time point 0): (1,1)
  @5 (time point 5): (6,6)
  @9 (time point 6): (6,6)
  === R(x,y) AND (NOT ONCE[1,2] R(x,y)) AND NOT NEXT[0,3] P(y)
  @0 (time point 0): (1,1) (2,3)
  @1 (time point 1): (3,3)
  @1 (time point 2): (5,4)
  === R(x,y) AND ((NOT S(x)) SINCE[0,5] R(x,y)) AND NOT EVENTUALLY[0,3] S(y)
  @0 (time point 0): (2,3)
  @1 (time point 1): (3,3)
  @1 (time point 2): (2,2) (5,4)
  === R(x,y) AND (ONCE[0,5] P(x)) AND R(y,z) AND (ONCE[0,5] R(z,z)) AND NOT EVENTUALLY[0,1] S(z)
  @4 (time point 4): (2,2,2)
  === (EXISTS z. R(x,z)) AND (ONCE[0,2] P(x)) AND EVENTUALLY[0,3] P(x)
  @0 (time point 0): (1)
  @5 (time point 5): (6)
  @10 (time point 7): (6)
  === LET f(x) = EVENTUALLY[0,3] P(x) IN R(x,y) AND (ONCE[0,5] P(x)) AND f(x) AND f(y)
  @0 (time point 0): (1,1)
  @5 (time point 5): (6,6)
  @9 (time point 6): (6,6)
  === ONCE[0,2] (R(x,y) AND (ONCE[0,5] P(x)) AND NOT NEXT P(y))
  @0 (time point 0): (1,1)
  @1 (time point 1): (1,1)
  @1 (time point 2): (1,1)
  === R(x,y) AND (ONCE[0,5] P(x)) AND NOT S(y)
  @0 (time point 0): (1,1)
  @4 (time point 4): (2,2)
  @9 (time point 6): (6,6)
  === R(x,y) AND (NEXT P(x)) AND NOT EVENTUALLY[0,3] S(y)
  @1 (time point 2): (2,2)
  === (ONCE[0,5] R(x,y)) AND (ONCE[0,5] P(x)) AND EVENTUALLY[0,3] P(y)
  @0 (time point 0): (1,1)
  @2 (time point 3): (2,2)
  @5 (time point 5): (6,6)
  === R(x,y) AND (ONCE[0,5] R(y,z)) AND NOT EVENTUALLY[0,1] S(z)
  @1 (time point 1): (3,3,3)
  @1 (time point 2): (2,2,2) (2,2,3)
  @2 (time point 3): (3,3,3) (4,5,4)
  === LET o(x,y) = ONCE[0,5] R(x,y) IN o(x,y) AND o(y,x) AND EVENTUALLY[0,3] P(y)
  @0 (time point 0): (1,1)
  @1 (time point 2): (2,2)
  @2 (time point 3): (2,2)
