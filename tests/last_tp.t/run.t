If the formula has a future operator, a last time point without events is added at the end of the
log. It takes part in the verdicts of the others and may have verdicts itself; with -nonewlastts it is
not added, and time points whose windows the log does not complete have no verdict.

  $ echo 'P(int) R()' > s.sig
  $ printf '@1 P(1) R()\n@2 P(2)\n' > log
  $ m() { echo "$1" > f.mfotl; shift; verimon -sig s.sig -formula f.mfotl -log log "$@"; }

  $ m 'NOT NEXT R()'
  @1 (time point 0): true
  @2 (time point 1): true
  $ m 'NOT NEXT R()' -nonewlastts
  @1 (time point 0): true

  $ m 'P(x) AND EVENTUALLY[0,5] R()'
  @1 (time point 0): (1)
  $ m 'P(x) AND EVENTUALLY[0,5] R()' -nonewlastts

  $ m 'LET p(x) = NEXT P(x) IN NOT R()'
  @2 (time point 1): true
  @MaxTS (time point 2): true
  $ m 'LET p(x) = NEXT P(x) IN NOT R()' -nonewlastts
  @2 (time point 1): true

Without a future operator, no time point is added.

  $ m 'NOT R()'
  @2 (time point 1): true
