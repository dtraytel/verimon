Multi-way joins: the operands are joined in an order planned from their columns and sizes, and
those that add the same columns in one step.

  $ mon() { echo "$2" > f.mfotl; verimon -sig joins.sig -formula f.mfotl -log "$1"; }

A log of 30 time points with tables of very different sizes.  The awk script joins the same
formulas by brute force and prints the number of satisfying valuations per time point.

  $ awk 'function rnd(n) { s = (s * 1103 + 12345) % 1048576; return int(s / 7) % n }
  >   BEGIN { s = 42; m["A"] = 1; m["B"] = 1; m["C"] = 1; m["D"] = 1; m["E"] = 1;
  >     for (t = 1; t <= 30; t++) { print "@" t; d = 3 + t % 5;
  >       for (r in m) { k = (rnd(3) == 0) ? rnd(3) : rnd(60);
  >         for (i = 0; i < k; i++) {
  >           a = rnd(d); b = rnd(d); c = rnd(d);
  >           if (r == "D") print "D(" a "," b "," c ")"; else if (r == "E") print "E(" a ")";
  >           else print r "(" a "," b ")" } } } }' > small.log
  $ brute() { awk -F '[(,)]' -v cond="$1" '
  >   function flush(  x, y, z, w, n) { if (!t) return; n = 0;
  >     for (x = 0; x < 8; x++) for (y = 0; y < 8; y++) for (z = 0; z < 8; z++) for (w = 0; w < 8; w++) {
  >       if (cond == "triangle") ok = !w && (("A",x,y) in h) && (("B",y,z) in h) && (("C",z,x) in h);
  >       if (cond == "cycle") ok = (("A",x,y) in h) && (("B",y,z) in h) && (("C",z,w) in h) && (("A",w,x) in h);
  >       if (cond == "clique") ok = (("A",x,y) in h) && (("B",y,z) in h) && (("C",z,x) in h) &&
  >         (("A",x,w) in h) && (("B",y,w) in h) && (("C",w,z) in h);
  >       if (cond == "far") ok = (("A",x,y) in h) && (("B",z,w) in h) && (("D",y,z,x) in h);
  >       if (cond == "apart") ok = (("A",x,y) in h) && (("B",y,x) in h) && (("C",z,w) in h);
  >       if (cond == "parts") ok = (("A",x,y) in h) && (("B",y,x) in h) && (("C",z,w) in h) &&
  >         (("A",w,z) in h) && !(("D",x,z,w) in h);
  >       if (cond == "mixed") ok = (("A",x,y) in h) && (("B",y,z) in h) && (("D",x,z,w) in h) &&
  >         (("C",w,y) in h) && (("E",z) in h) && !(("A",z,x) in h);
  >       if (ok) n++ }
  >     if (n) print t, n }
  >   /^@/ { flush(); delete h; t++; next }
  >   { if ($1 == "D") h[$1,$2,$3,$4] = 1; else if ($1 == "E") h[$1,$2] = 1; else h[$1,$2,$3] = 1 }
  >   END { flush() }' small.log; }
  $ count() { mon small.log "$1" | sed -E 's/^@[0-9]+ \(time point ([0-9]+)\): (.*)$/\1 \2/' |
  >   awk '{ print $1 + 1, gsub(/\(/, "") }'; }
  $ check() { brute "$1" > want; shift; test -s want || echo empty;
  >   for f in "$@"; do count "$f" > got; cmp -s want got && echo ok || echo "differs: $f"; done; }

  $ check triangle 'A(x,y) AND B(y,z) AND C(z,x)' 'C(z,x) AND A(x,y) AND B(y,z)' 'B(y,z) AND C(z,x) AND A(x,y)'
  ok
  ok
  ok
  $ check cycle 'A(x,y) AND B(y,z) AND C(z,w) AND A(w,x)' 'A(x,y) AND C(z,w) AND B(y,z) AND A(w,x)'
  ok
  ok
  $ check clique 'A(x,y) AND B(y,z) AND C(z,x) AND A(x,w) AND B(y,w) AND C(w,z)' \
  >   'C(w,z) AND A(x,y) AND B(y,w) AND A(x,w) AND B(y,z) AND C(z,x)'
  ok
  ok
  $ check far 'A(x,y) AND B(z,w) AND D(y,z,x)' 'D(y,z,x) AND B(z,w) AND A(x,y)'
  ok
  ok
  $ check mixed 'A(x,y) AND B(y,z) AND D(x,z,w) AND C(w,y) AND E(z) AND NOT A(z,x)' \
  >   'E(z) AND C(w,y) AND (NOT A(z,x)) AND D(x,z,w) AND A(x,y) AND B(y,z)'
  ok
  ok

Operands without common columns are joined separately, whatever the size of their tables.

  $ check apart 'A(x,y) AND B(y,x) AND C(z,w)' 'C(z,w) AND A(x,y) AND B(y,x)' 'A(x,y) AND C(z,w) AND B(y,x)'
  ok
  ok
  ok
  $ check parts 'A(x,y) AND C(z,w) AND B(y,x) AND A(w,z) AND NOT D(x,z,w)' \
  >   'A(w,z) AND B(y,x) AND (NOT D(x,z,w)) AND A(x,y) AND C(z,w)'
  ok
  ok

The same with windows, whose tables have indices.

  $ mon small.log 'A(x,y) AND (ONCE B(y,z)) AND (ONCE C(z,x))' | sed 's/^@[^:]*: //' | tr ')' '\n' | wc -l
  1439
  $ mon small.log '(ONCE C(z,x)) AND A(x,y) AND (ONCE B(y,z))' | sed 's/^@[^:]*: //' | tr ')' '\n' | wc -l
  1439
  $ mon small.log '(EXISTS a. a = 0 AND A(x,y) AND ONCE B(y,z)) AND (EXISTS a. a = 0 AND ONCE C(z,x))' | sed 's/^@[^:]*: //' | tr ')' '\n' | wc -l
  1439

Joins with large intermediate results: 800 x 800 combinations of A and B, and a triangle whose
pairwise joins have 640000 tuples.

  $ awk 'BEGIN { print "@1"; for (i = 0; i < 800; i++) { print "A(" i "," i ")"; print "B(" i "," i ")"; print "D(" i "," i "," i ")" } }' > far.log
  $ mon far.log 'A(x,y) AND B(z,w) AND D(y,z,x)' | tr ')' '\n' | grep -c ','
  800
  $ awk 'BEGIN { print "@1"; for (i = 0; i < 800; i++) for (r = 0; r < 3; r++) { n = substr("ABC", r + 1, 1); print n "(0," i ")"; print n "(" i ",0)" } }' > skew.log
  $ mon skew.log 'A(x,y) AND B(y,z) AND C(z,x)' | tr ')' '\n' | grep -c ','
  2398

The smallest table shares no column with the others, whose join has 10 tuples; its cross product with
one of them would have 8 million.

  $ awk 'BEGIN { print "@1"; for (i = 0; i < 4000; i++) { print "A(" i "," i ")"; print "B(" i "," i + (i >= 10) ")"; if (i < 2000) print "C(" i "," i ")" } }' > apart.log
  $ (ulimit -v 1000000; mon apart.log 'A(x,y) AND B(y,x) AND C(z,w)') | tr ')' '\n' | grep -c ','
  20000

The stack does not grow with the tables.

  $ awk 'BEGIN { print "@1"; for (i = 0; i < 40000; i++) { print "A(" i "," i * 7 % 40000 ")"; print "B(" i % 30000 "," i ")"; print "E(" i * 3 ")" } }' > large.log
  $ awk 'BEGIN { for (i = 1; i <= 20000; i++) { print "@" i; print "A(" i % 7 "," i % 5 ")"; print "E(" i % 7 ")" } }' > long.log
  $ small() { (ulimit -s 256; mon "$1" "$2" > out) 2>&1; tr ')' '\n' < out | grep -c '('; }
  $ for f in 'A(x,y) AND B(x,z)' 'A(x,y) OR B(y,x)' 'A(x,y) AND NOT B(x,y)' 'EXISTS x. A(x,y)' \
  >   'A(x,y) AND x < y' 'c <- CNT y; x B(x,y)' 'c <- MED y; x B(x,y)' 'E(x) AND ONCE[0,5] A(x,y)' \
  >   'B(x,y) SINCE[0,5] A(x,y)' '(NOT E(x)) SINCE[0,5] A(x,y)' 'EVENTUALLY[0,5] A(x,y)' \
  >   'B(x,y) UNTIL[0,5] A(x,y)' 'LET P(x,y) = A(x,y) IN P(x,y) AND P(y,z)' \
  >   'MATCHP[0,5] (A(x,y)?.*)'; do small large.log "$f"; done
  40001
  79998
  39998
  40001
  20000
  30001
  30001
  13335
  40001
  40001
  40001
  40001
  40001
  40001
  $ for f in 'EVENTUALLY[0,100000] A(x,y)' 'E(x) AND ((EVENTUALLY[0,100000] A(x,x)) OR A(x,3))' \
  >   'PREVIOUS PREVIOUS EVENTUALLY[0,100000] A(x,y)'; do small long.log "$f"; done
  719405
  30846
  719403
