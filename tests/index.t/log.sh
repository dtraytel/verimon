# 280 time points: three A tuples each, but 150 at each of 140 to 142 and 150 to 159; timestamps are
# five apart from time point 120 to 180 and one apart elsewhere
awk 'BEGIN {
  ts = 0
  for (t = 0; t < 280; t++) {
    printf "@%d A", ts
    ts += (t >= 120 && t < 180) ? 5 : 1
    n = (t >= 140 && t < 143 || t >= 150 && t < 160) ? 150 : 3
    for (i = 0; i < n; i++) printf "(%d,%d)", (t * 17 + i * 37) % 53, (t * 29 + i * i * 11 + i) % 53
    printf " B"
    for (i = 0; i < 2; i++) printf "(%d,%d)", (t * 23 + i * 31) % 53, (t * 5 + i * 7) % 53
    printf " C(%d)\n", (t * 19 + 3) % 53
  } }'
