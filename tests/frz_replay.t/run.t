A freeze runs copies of its body again for every frozen table. If a SINCE or ONCE is at the top of the
body, they keep the window's tables and compute a result when it is read (Replay_Window.thy). The
second formula has a conjunct around it that always holds, so its copies have the usual structures.
The verdicts are the same. In the long log, there are enough frozen tables for the freeze
to run the body with their union instead (the separable mode in Monitor.thy), where the copies go on
with the usual structures, too.

  $ gen () {
  >   awk -v n=$1 'BEGIN { srand(1); for (i = 0; i < n; i++) { printf "@%d", i + int(i / 7);
  >     for (k = i % 4; k >= 0; k--) printf " A(%d,%d)", (i * 7 + k * 5) % 11, (i * 3 + k) % 5;
  >     if (i % 3) printf " B(%d,%d)", (i * 5) % 11, i % 5;
  >     for (k = i % 9; k > 1; k--) printf " C(%d)", (i * i + k) % 11; printf "\n" } }'
  > }
  $ gen 40 > short.log; gen 400 > long.log
  $ while IFS='|' read -r d b; do
  >   echo "$d IN ($b)" > f.mfotl; echo "$d IN (($b) AND x < 100)" > g.mfotl
  >   for l in short long; do for o in "" "-nonewlastts"; do
  >     timeout 20 verimon -no_rw $o -sig r.sig -formula f.mfotl -log $l.log > f.out 2>&1
  >     timeout 20 verimon -no_rw $o -sig r.sig -formula g.mfotl -log $l.log > g.out 2>&1
  >     cmp f.out g.out; done; done
  >   echo "$(wc -l < f.out) $d IN $b"
  > done <<'EOF'
  > FRZ q(x)=C(x)|ONCE[0,20] (A(x,y) AND NOT q(x))
  > FRZ q(x)=C(x)|q(x) SINCE[0,20] A(x,y)
  > FRZ q(x)=C(x)|(NOT q(x)) SINCE[0,20] A(x,y)
  > FRZ q(x)=C(x)|(NOT q(x)) SINCE[2,9] A(x,y)
  > FRZ q(x)=C(x)|(NOT B(x,y)) SINCE[0,60] (A(x,y) AND q(x))
  > FRZ q(x)=(ONCE[0,40] C(x))|B(x,y) SINCE[0,3] (A(x,y) AND NOT q(x))
  > FRZ q(x)=(ONCE[0,40] C(x))|q(x) SINCE[1,*] A(x,y)
  > FRZ q(x)=(EVENTUALLY[0,5] C(x))|q(x) SINCE[0,20] A(x,y)
  > FRZ q(x)=(EVENTUALLY[0,5] C(x))|ONCE[3,30] (A(x,y) AND NOT q(x))
  > FRZ q(x,y)=B(x,y)|(NOT q(x,y)) SINCE[0,20] A(x,y)
  > FRZ q()=(EXISTS x. C(x))|q() SINCE[0,20] A(x,y)
  > EOF
  400 FRZ q(x)=C(x) IN ONCE[0,20] (A(x,y) AND NOT q(x))
  400 FRZ q(x)=C(x) IN q(x) SINCE[0,20] A(x,y)
  400 FRZ q(x)=C(x) IN (NOT q(x)) SINCE[0,20] A(x,y)
  398 FRZ q(x)=C(x) IN (NOT q(x)) SINCE[2,9] A(x,y)
  309 FRZ q(x)=C(x) IN (NOT B(x,y)) SINCE[0,60] (A(x,y) AND q(x))
  7 FRZ q(x)=(ONCE[0,40] C(x)) IN B(x,y) SINCE[0,3] (A(x,y) AND NOT q(x))
  397 FRZ q(x)=(ONCE[0,40] C(x)) IN q(x) SINCE[1,*] A(x,y)
  395 FRZ q(x)=(EVENTUALLY[0,5] C(x)) IN q(x) SINCE[0,20] A(x,y)
  250 FRZ q(x)=(EVENTUALLY[0,5] C(x)) IN ONCE[3,30] (A(x,y) AND NOT q(x))
  400 FRZ q(x,y)=B(x,y) IN (NOT q(x,y)) SINCE[0,20] A(x,y)
  400 FRZ q()=(EXISTS x. C(x)) IN q() SINCE[0,20] A(x,y)
