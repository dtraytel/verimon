The preparation asks for the free variables of every subformula again and again. They are collected in
a list (fvi_code in Monitor_Instance.thy), and a freeze takes a name that is longer than the names
in its operands (fresh_name in Rewriting.thy), so that deep and wide formulas are checked fast: two
hundred nested operators, and a conjunction of two hundred since operators.

  $ phi='P(x)'
  $ for i in $(seq 200); do phi="(S(x) AND ONCE[1,2] (NOT Q(x) OR $phi))"; done
  $ printf '%s\n' "$phi" > deep.mfotl
  $ timeout 10 verimon -sig cov.sig -formula deep.mfotl -check
  The sequence of free variables is: (x)
  The analyzed formula is monitorable.

  $ phi='P(x)'
  $ for i in $(seq 200); do phi="$phi AND ONCE[0,$i] ((P(x) AND S(x)) SINCE[1,2] NOT Q(x))"; done
  $ printf '%s\n' "$phi" > wide.mfotl
  $ timeout 10 verimon -sig cov.sig -formula wide.mfotl -check
  The sequence of free variables is: (x)
  The analyzed formula is monitorable.
