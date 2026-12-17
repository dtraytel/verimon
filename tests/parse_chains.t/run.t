The verified parser decodes a parse tree with the decoder that the grammar command generates.
For a node with three children it tries the productions Formula BOp Formula, Formula EQUIV
Formula, Formula IMPLIES Formula, Formula OR Formula and Formula AND Formula one after the
other, and each decodes the left operand first, so a chain of n binary operators used to take
time exponential in n (about 5^n). The code preprocessor merges alternatives that start by
decoding the same child (orelse_bind_merge in MFODL_Efficient_Actions), so the left operand is
decoded once. Chains of 40 conjunctions, disjunctions, implications and SINCE operators, with
and without parentheses, must each be checked within 10 seconds (the implications are parsed
but are not monitorable).

  $ chain() { op=$1; n=$2; f="P(x)"; i=1; while [ $i -lt $n ]; do f="$f $op Q(x)"; i=$((i+1)); done; printf '%s\n' "$f"; }
  $ pchain() { op=$1; n=$2; f="P(x)"; i=1; while [ $i -lt $n ]; do f="($f) $op (Q(x))"; i=$((i+1)); done; printf '%s\n' "$f"; }
  $ for op in AND OR IMPLIES "SINCE[0,2]"; do
  >   for gen in chain pchain; do
  >     $gen "$op" 40 > f.mfotl
  >     echo "=== $gen $op"
  >     timeout 10 verimon -sig s.sig -formula f.mfotl -no_rw -check > out 2>&1
  >     echo "exit $?"
  >     tail -n 1 out
  >   done
  > done
  === chain AND
  exit 0
  The formula is monitorable.
  === pchain AND
  exit 0
  The formula is monitorable.
  === chain OR
  exit 0
  The formula is monitorable.
  === pchain OR
  exit 0
  The formula is monitorable.
  === chain IMPLIES
  exit 0
  The formula is NOT monitorable: not monitorable
  === pchain IMPLIES
  exit 0
  The formula is NOT monitorable: not monitorable
  === chain SINCE[0,2]
  exit 0
  The formula is monitorable.
  === pchain SINCE[0,2]
  exit 0
  The formula is monitorable.
  $ chain AND 40 > f.mfotl
  $ timeout 10 verimon -sig s.sig -formula f.mfotl -log l.log 2>&1
  @0 (time point 0): (1)
  @1 (time point 1): (2)
