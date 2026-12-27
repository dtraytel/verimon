# 200 time points, one time unit apart but for a gap of 100 units before time point 110, which empties
# the windows: three A tuples each over 7 x 19 values, some of them negative, two B, one C (every third
# of which is far off), one S with a string, and an F with a float at time points 20 to 39 and 130 to 139
awk 'BEGIN {
  for (t = 0; t < 200; t++) {
    printf "@%d A", t + (t >= 110 ? 100 : 0)
    for (i = 0; i < 3; i++) printf "(%d,%d)", (t * 5 + i * 3) % 7, (t * 11 + i * i * 7 + i) % 19 - 6
    printf " B"
    for (i = 0; i < 2; i++) printf "(%d,%d)", (t * 3 + i * 4) % 7, (t * 13 + i * 5) % 19 - 6
    printf " C(%d)", (t % 3 == 0) ? 50 : (t * 4 + 1) % 7
    printf " S(%d,\"%s\")", t % 7, substr("banana split", 1 + t * 5 % 9, 1 + t % 4)
    if (t >= 20 && t < 40 || t >= 130 && t < 140) printf " F(%d,%d.%d)", t % 7, t % 5 - 2, 25 * (t % 4)
    printf "\n"
  } }'
