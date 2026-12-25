A window builds indices for the joins that probe it when it changes slowly, and forgets them when it
changes much.  Other operators between the window and the join keep them, or tables that they derive
from the window's.  This affects only the speed: the outputs are the same without indices.  In the
log, three A tuples enter at most time points, so that a window of 100 time points builds its
indices at time point 95; 150 enter at each of 140 to 142 and 150 to 159, so that it forgets them at
152 and builds them again at 216.
  $ sh log.sh > e.log
  $ for f in *.mfotl; do
  >   verimon -sig e.sig -formula $f -log e.log > out
  >   verimon -index none -sig e.sig -formula $f -log e.log > none
  >   cmp out none
  >   echo "$(basename $f .mfotl): $(wc -l < out) time points, $(tr -cd '(' < out | wc -c) tuples"
  > done
  assign: 273 time points, 3821 tuples
  cross: 266 time points, 7422 tuples
  cycle: 280 time points, 78408 tuples
  derived: 276 time points, 5381 tuples
  eventually: 274 time points, 3890 tuples
  exists: 275 time points, 816 tuples
  exists_select: 270 time points, 719 tuples
  let: 277 time points, 7465 tuples
  let_tests: 156 time points, 900 tuples
  letpast: 274 time points, 1663 tuples
  letpast_exists: 95 time points, 213 tuples
  nested: 265 time points, 2122 tuples
  next: 274 time points, 3904 tuples
  not_exists: 14 time points, 33 tuples
  not_let: 273 time points, 3830 tuples
  not_window: 271 time points, 2462 tuples
  once: 274 time points, 3901 tuples
  or: 275 time points, 3948 tuples
  previous: 272 time points, 3896 tuples
  rec: 280 time points, 13899 tuples
  select: 269 time points, 2084 tuples
  select_right: 269 time points, 2084 tuples
  since: 274 time points, 1665 tuples
  since_empty: 222 time points, 1711 tuples
  since_open: 270 time points, 1551 tuples
  three: 269 time points, 37811 tuples
  triangle: 280 time points, 37894 tuples
  triangle_tail: 154 time points, 872 tuples
  two: 280 time points, 992990 tuples
  two_small: 280 time points, 132344 tuples
  until: 239 time points, 1463 tuples
  until_gen: 273 time points, 1659 tuples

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
