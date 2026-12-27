A table keeps the aggregations over it, and updates them by the tuples that enter and leave.  The
values of each operator, where two tuples have the same value, one of them leaves, all have left, and
one enters again:
  $ cat > small.log <<END
  > @0 D(1,5,1) D(1,5,2) D(1,-3,3) D(2,7,1)
  > @2 D(1,8,1)
  > @4 D(2,-7,1)
  > @5
  > @7 D(3,0,1)
  > @12
  > @13 D(1,2,1)
  > END
  $ for op in CNT SUM AVG MIN MAX MED; do
  >   echo "LET q(x,y,z) = ONCE[0,4] D(x,y,z) IN r <- $op y; x q(x,y,z)" > f.mfotl
  >   echo "$op by x"
  >   verimon -sig a.sig -formula f.mfotl -log small.log
  >   echo "LET q(x,y,z) = ONCE[0,4] D(x,y,z) IN r <- $op y q(x,y,z)" > f.mfotl
  >   echo "$op"
  >   verimon -sig a.sig -formula f.mfotl -log small.log
  > done
  CNT by x
  @0 (time point 0): (1,2) (3,1)
  @2 (time point 1): (1,2) (4,1)
  @4 (time point 2): (2,2) (4,1)
  @5 (time point 3): (1,1) (1,2)
  @7 (time point 4): (1,2) (1,3)
  @13 (time point 6): (1,1)
  CNT
  @0 (time point 0): (4)
  @2 (time point 1): (5)
  @4 (time point 2): (6)
  @5 (time point 3): (2)
  @7 (time point 4): (2)
  @12 (time point 5): (0)
  @13 (time point 6): (1)
  SUM by x
  @0 (time point 0): (7,1) (7,2)
  @2 (time point 1): (7,2) (15,1)
  @4 (time point 2): (0,2) (15,1)
  @5 (time point 3): (-7,2) (8,1)
  @7 (time point 4): (-7,2) (0,3)
  @13 (time point 6): (2,1)
  SUM
  @0 (time point 0): (14)
  @2 (time point 1): (22)
  @4 (time point 2): (15)
  @5 (time point 3): (1)
  @7 (time point 4): (-7)
  @12 (time point 5): (0)
  @13 (time point 6): (2)
  AVG by x
  @0 (time point 0): (2.33333,1) (7,2)
  @2 (time point 1): (3.75,1) (7,2)
  @4 (time point 2): (0,2) (3.75,1)
  @5 (time point 3): (-7,2) (8,1)
  @7 (time point 4): (-7,2) (0,3)
  @13 (time point 6): (2,1)
  AVG
  @0 (time point 0): (3.5)
  @2 (time point 1): (4.4)
  @4 (time point 2): (2.5)
  @5 (time point 3): (0.5)
  @7 (time point 4): (-3.5)
  @12 (time point 5): (0)
  @13 (time point 6): (2)
  MIN by x
  @0 (time point 0): (-3,1) (7,2)
  @2 (time point 1): (-3,1) (7,2)
  @4 (time point 2): (-7,2) (-3,1)
  @5 (time point 3): (-7,2) (8,1)
  @7 (time point 4): (-7,2) (0,3)
  @13 (time point 6): (2,1)
  MIN
  @0 (time point 0): (-3)
  @2 (time point 1): (-3)
  @4 (time point 2): (-7)
  @5 (time point 3): (-7)
  @7 (time point 4): (-7)
  @12 (time point 5): (0)
  @13 (time point 6): (2)
  MAX by x
  @0 (time point 0): (5,1) (7,2)
  @2 (time point 1): (7,2) (8,1)
  @4 (time point 2): (7,2) (8,1)
  @5 (time point 3): (-7,2) (8,1)
  @7 (time point 4): (-7,2) (0,3)
  @13 (time point 6): (2,1)
  MAX
  @0 (time point 0): (7)
  @2 (time point 1): (8)
  @4 (time point 2): (8)
  @5 (time point 3): (8)
  @7 (time point 4): (0)
  @12 (time point 5): (0)
  @13 (time point 6): (2)
  MED by x
  @0 (time point 0): (5,1) (7,2)
  @2 (time point 1): (5,1) (7,2)
  @4 (time point 2): (0,2) (5,1)
  @5 (time point 3): (-7,2) (8,1)
  @7 (time point 4): (-7,2) (0,3)
  @13 (time point 6): (2,1)
  MED
  @0 (time point 0): (5)
  @2 (time point 1): (5)
  @4 (time point 2): (5)
  @5 (time point 3): (0.5)
  @7 (time point 4): (-3.5)
  @12 (time point 5): (0)
  @13 (time point 6): (2)

The aggregation's result is the same without indices, where it is computed at each time point.
  $ sh log.sh > a.log
  $ compare () {
  >   for f in $1/*.mfotl; do
  >     verimon -sig a.sig -formula $f -log a.log > out
  >     verimon -index none -sig a.sig -formula $f -log a.log > none
  >     cmp out none
  >     echo "$(basename $f .mfotl): $(wc -l < out) time points, $(tr -cd '(' < out | wc -c) tuples"
  >   done
  > }

Aggregations of a window that has a name, or that reaches them through other operators.
  $ compare tables
  avg: 133 time points, 266 tuples
  avg_all: 200 time points, 400 tuples
  avg_float: 90 time points, 636 tuples
  avg_float_uses: 85 time points, 276 tuples
  by_both: 200 time points, 575 tuples
  by_value: 5 time points, 10 tuples
  cnt: 133 time points, 266 tuples
  cnt_all: 200 time points, 400 tuples
  cnt_float: 90 time points, 636 tuples
  cnt_string: 130 time points, 260 tuples
  equal_max: 71 time points, 142 tuples
  equal_med: 71 time points, 142 tuples
  equal_sum: 71 time points, 142 tuples
  eventually: 131 time points, 262 tuples
  exists: 86 time points, 172 tuples
  expression: 133 time points, 266 tuples
  fast: 133 time points, 266 tuples
  letpast: 133 time points, 266 tuples
  letrec: 133 time points, 266 tuples
  max: 133 time points, 266 tuples
  max_all: 200 time points, 400 tuples
  max_float: 90 time points, 636 tuples
  max_string: 130 time points, 260 tuples
  med: 133 time points, 266 tuples
  med_all: 200 time points, 400 tuples
  med_float: 90 time points, 636 tuples
  min: 133 time points, 266 tuples
  min_all: 200 time points, 400 tuples
  min_float: 90 time points, 636 tuples
  min_string: 130 time points, 260 tuples
  nested: 200 time points, 400 tuples
  nested_groups: 52 time points, 104 tuples
  part_group: 120 time points, 282 tuples
  previous: 131 time points, 262 tuples
  projected: 200 time points, 400 tuples
  selected: 130 time points, 260 tuples
  selection: 115 time points, 230 tuples
  since: 58 time points, 116 tuples
  sum: 133 time points, 266 tuples
  sum_all: 200 time points, 400 tuples
  sum_float: 90 time points, 636 tuples
  sum_float_uses: 90 time points, 636 tuples
  three_ops: 141 time points, 427 tuples
  two_groups: 26 time points, 53 tuples
  two_uses: 133 time points, 267 tuples

Aggregations over an OR or AND NOT, which are computed only for the groups that a join looks up, or
which are updated where an AND NOT removes few tuples.
  $ compare views
  not_all: 200 time points, 400 tuples
  not_column: 199 time points, 559 tuples
  not_columns: 133 time points, 266 tuples
  not_many: 90 time points, 180 tuples
  not_many_column: 129 time points, 258 tuples
  not_or: 130 time points, 260 tuples
  not_value: 199 time points, 596 tuples
  or_all: 200 time points, 400 tuples
  or_avg: 133 time points, 266 tuples
  or_cnt: 133 time points, 266 tuples
  or_exists: 120 time points, 240 tuples
  or_float: 133 time points, 266 tuples
  or_group_value: 200 time points, 598 tuples
  or_groups: 33 time points, 67 tuples
  or_large: 200 time points, 1593 tuples
  or_max: 133 time points, 266 tuples
  or_med: 133 time points, 266 tuples
  or_min: 133 time points, 266 tuples
  or_nested: 10 time points, 20 tuples
  or_part: 119 time points, 358 tuples
  or_previous: 131 time points, 262 tuples
  or_select: 131 time points, 262 tuples
  or_since: 133 time points, 266 tuples
  or_string: 130 time points, 260 tuples
  or_sum: 133 time points, 266 tuples
  or_tests: 198 time points, 639 tuples
  or_two: 134 time points, 268 tuples
  or_under_not: 129 time points, 469 tuples
  or_value: 8 time points, 30 tuples
  or_whole: 200 time points, 1593 tuples
  under_not: 29 time points, 82 tuples
  under_not_value: 200 time points, 598 tuples
