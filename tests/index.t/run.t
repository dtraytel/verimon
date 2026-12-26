A window keeps indices for the joins that probe it, and forgets them when its tuples leave fast.
Other operators between the window and the join keep them, or tables that they derive from the
window's.  This affects only the speed: the outputs are the same without indices.  In the log, a
window of 100 time units loses few tuples until time point 120.  Then the time runs five times as
fast, and 150 A tuples enter at some time points: it forgets its indices at time point 153, and
builds them again at 239.
  $ sh log.sh > e.log
  $ for f in *.mfotl; do
  >   verimon -sig e.sig -formula $f -log e.log > out
  >   verimon -index none -sig e.sig -formula $f -log e.log > none
  >   cmp out none
  >   echo "$(basename $f .mfotl): $(wc -l < out) time points, $(tr -cd '(' < out | wc -c) tuples"
  > done
  assign: 273 time points, 1965 tuples
  cross: 254 time points, 2882 tuples
  cycle: 280 time points, 7815 tuples
  derived: 276 time points, 2824 tuples
  eventually: 274 time points, 1998 tuples
  exists: 275 time points, 815 tuples
  exists_select: 267 time points, 679 tuples
  let: 277 time points, 3705 tuples
  let_tests: 92 time points, 248 tuples
  letpast: 274 time points, 1663 tuples
  letpast_exists: 95 time points, 213 tuples
  nested: 260 time points, 1125 tuples
  next: 273 time points, 2000 tuples
  not_derived: 275 time points, 1370 tuples
  not_exists: 15 time points, 35 tuples
  not_let: 272 time points, 1964 tuples
  not_window: 270 time points, 1514 tuples
  once: 273 time points, 2006 tuples
  or: 274 time points, 2055 tuples
  or_built: 82 time points, 258 tuples
  or_freeze: 273 time points, 1460 tuples
  or_let: 280 time points, 5037 tuples
  previous: 271 time points, 2006 tuples
  rec: 280 time points, 13525 tuples
  select: 269 time points, 1134 tuples
  select_right: 269 time points, 1134 tuples
  since: 272 time points, 1378 tuples
  since_empty: 221 time points, 1399 tuples
  since_open: 270 time points, 1582 tuples
  three: 267 time points, 7968 tuples
  triangle: 273 time points, 4993 tuples
  triangle_tail: 76 time points, 170 tuples
  two: 280 time points, 200920 tuples
  two_small: 280 time points, 35500 tuples
  until: 239 time points, 1345 tuples
  until_gen: 273 time points, 1374 tuples

Here the only B events are at time points 10, 100 to 109, and 250 to 279.  A join with B stops
asking for indices after 64 time points without B, and asks again later.
  $ awk '{ t = NR - 1; if (!(t == 10 || t >= 100 && t < 110 || t >= 250)) sub(/ B[^ ]*/, ""); print }' \
  >   e.log > idle.log
  $ for f in *.mfotl; do
  >   verimon -sig e.sig -formula $f -log idle.log > out
  >   verimon -verbose -sig e.sig -formula $f -log idle.log 2>/dev/null | grep '(time point [0-9]*): ((' > verbose
  >   verimon -index none -sig e.sig -formula $f -log idle.log > none
  >   cmp out none
  >   [ $(wc -l < verbose) = $(wc -l < out) ] || echo "$f: -verbose differs"
  >   grep -q B $f && echo "$(basename $f .mfotl): $(wc -l < out) time points, $(tr -cd '(' < out | wc -c) tuples"
  > done
  assign: 41 time points, 278 tuples
  cross: 19 time points, 145 tuples
  cycle: 63 time points, 369 tuples
  derived: 41 time points, 400 tuples
  eventually: 35 time points, 126 tuples
  exists: 41 time points, 123 tuples
  exists_select: 40 time points, 104 tuples
  let: 41 time points, 520 tuples
  let_tests: 12 time points, 26 tuples
  letpast: 41 time points, 174 tuples
  letpast_exists: 14 time points, 30 tuples
  nested: 41 time points, 160 tuples
  next: 40 time points, 276 tuples
  not_derived: 41 time points, 153 tuples
  not_exists: 0 time points, 0 tuples
  not_let: 41 time points, 277 tuples
  not_window: 41 time points, 191 tuples
  once: 41 time points, 283 tuples
  or: 41 time points, 286 tuples
  or_built: 11 time points, 35 tuples
  or_freeze: 271 time points, 1165 tuples
  or_let: 41 time points, 648 tuples
  previous: 41 time points, 282 tuples
  since: 41 time points, 174 tuples
  since_empty: 39 time points, 173 tuples
  since_open: 40 time points, 157 tuples
  three: 41 time points, 763 tuples
  triangle: 59 time points, 418 tuples
  triangle_tail: 6 time points, 12 tuples
  until: 35 time points, 117 tuples
  until_gen: 34 time points, 98 tuples

Each of 40 nested LETs uses the one before it twice, with another comparison.  The number of
clusterings that the uses ask for does not double with each of them.
  $ { printf 'LET p0(x,y) = ONCE[0,99] A(x,y) IN '
  >   for i in $(seq 40); do
  >     printf 'LET p%d(x,y) = (p%d(x,y) AND x < y + %d) OR (p%d(x,y) AND y < x + %d) IN ' $i $((i-1)) $i $((i-1)) $i
  >   done
  >   printf 'p40(x,y) AND B(x,z)'; } > lets.mfotl
  $ printf '@0 A(1,2) B(1,3)\n' > one.log
  $ verimon -sig e.sig -formula lets.mfotl -log one.log
  @0 (time point 0): (1,2,3)

On the log above, the LETs that depend on more than a few hundred selections are computed as tables,
the ones before them are only looked into.
  $ verimon -sig e.sig -formula lets.mfotl -log e.log > out
  $ verimon -index none -sig e.sig -formula lets.mfotl -log e.log > none
  $ cmp out none
  $ wc -l < out
  275
