Corner cases of the terms and of the definitions.  A helper that runs a formula on a log:
  $ run() { printf '%s\n' "$1" > f.mfotl; printf '%b' "$2" > f.log; shift 2; verimon -sig s.sig -formula f.mfotl -log f.log "$@"; }
  $ cat > s.sig <<EOF
  > P(int,int)
  > Q(int)
  > R(float)
  > p(int)
  > q(int,int)
  > EOF

Division and MOD round towards zero.  A quotient by 0 is 0 and x MOD 0 is x.
  $ run 'P(x,y) AND d = x / y AND m = x MOD y' '@1 P(7,2)(-7,2)(7,-2)(-7,-2)\n@2 P(7,0)(-7,0)(0,0)\n'
  @1 (time point 0): (-7,-2,3,-1) (-7,2,-3,-1) (7,-2,-3,1) (7,2,3,1)
  @2 (time point 1): (-7,0,0,-7) (0,0,0,0) (7,0,0,7)
  $ run 'P(x,y) AND 7 MOD 0 = 7 AND 7 / 0 = 0' '@1 P(1,1)\n'
  @1 (time point 0): (1,1)
  $ run 'P(x,y) AND 7 MOD 0 = 7 AND 7 / 0 = 0' '@1 P(1,1)\n' -no_rw
  @1 (time point 0): (1,1)

i2f gives the nearest floating-point number, on a tie the one with the even mantissa: 2^53 + 1 becomes
2^53, 2^53 + 3 becomes 2^53 + 4, and 2^54 + 2 becomes 2^54.
  $ run 'Q(x) AND i2f(x) = 9007199254740992.0' '@1 Q(9007199254740992)(9007199254740993)(9007199254740994)\n'
  @1 (time point 0): (9007199254740992) (9007199254740993)
  $ run 'Q(x) AND i2f(x) = 9007199254740996.0' '@1 Q(9007199254740994)(9007199254740995)(9007199254740996)(9007199254740997)\n'
  @1 (time point 0): (9007199254740995) (9007199254740996) (9007199254740997)
  $ run 'Q(x) AND i2f(x) = 18014398509481984.0' '@1 Q(18014398509481985)(18014398509481986)(18014398509481987)\n'
  @1 (time point 0): (18014398509481985) (18014398509481986)

The integers from 2^1024 - 2^970 on become infinity, their negations minus infinity.  The one before is the
largest finite number.
  $ T=179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792
  $ L=$(printf %s "$T" | sed 's/2$/1/')
  $ run 'Q(x) AND i2f(x) < 1.0 / 0.0 AND y = 0' "@1 Q($T)\n@2 Q($L)\n" | sed "s/$L/2^1024 - 2^970 - 1/"
  @2 (time point 1): (2^1024 - 2^970 - 1,0)
  $ run 'Q(x) AND i2f(x) = - 1.0 / 0.0 AND y = 0' "@1 Q(-$T)\n@2 Q(-$L)\n" | sed "s/-$T/-(2^1024 - 2^970)/"
  @1 (time point 0): (-(2^1024 - 2^970),0)

f2i truncates.  NaN and the infinities become 0.
  $ run 'R(x) AND y = f2i(x)' '@1 R(2.9)(-2.9)(4611686018427387904.0)\n@2 R(nan)\n@3 R(inf)(-inf)\n@4 R(1.5)\n'
  @1 (time point 0): (-2.9,-2) (2.9,2) (4.61169e+18,4611686018427387904)
  @2 (time point 1): (nan,0)
  @3 (time point 2): (-inf,0) (inf,0)
  @4 (time point 3): (1.5,1)
  $ run 'Q(x) AND f2i(1.0 / 0.0) = 0' '@1 Q(1)\n'
  @1 (time point 0): (1)

Ground terms are evaluated before monitoring only if they have a type; others are type errors.
  $ run 'Q(x) AND x < 1 + 1.5' '@1 Q(1)\n'
  Fatal error: exception Failure("Error during the verified preparation of the formula: clash of types float and int")
  [2]
  $ run 'Q(x) AND x < 1 + 1.5' '@1 Q(1)\n' -no_rw
  Fatal error: exception Failure("Error during the verified preparation of the formula: clash of types float and int")
  [2]
  $ run 'Q(x) AND x < 1 + "a"' '@1 Q(1)\n'
  Fatal error: exception Failure("Error during the verified preparation of the formula: clash of types string and int")
  [2]
  $ run 'Q(x) AND x < f2i(3)' '@1 Q(1)\n'
  Fatal error: exception Failure("Error during the verified preparation of the formula: clash of types int and float")
  [2]
  $ run 'Q(x) AND x < 1 + 2 * 3' '@1 Q(6)(7)\n'
  @1 (time point 0): (6)

The parameters of a definition are distinct variables, and they are the free variables of its body.
  $ run 'LET p(x) = P(x,y) IN p(x)' '@1 P(1,2) p(42)\n'
  Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment("Unsupported definition of p/1: the variable y is free in its body but not a parameter")
  [2]
  $ run 'LET q(x,3) = P(x,y) IN q(a,b)' '@1 P(1,2)\n'
  Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment("Unsupported definition of q/2: its parameters are not distinct variables")
  [2]
  $ run 'LET p(x+1) = Q(x) IN p(y)' '@1 Q(1)\n'
  Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment("Unsupported definition of p/1: its parameters are not distinct variables")
  [2]
  $ run 'LET q(x,x) = Q(x) IN q(y,z)' '@1 Q(1)\n'
  Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment("Unsupported definition of q/2: its parameters are not distinct variables")
  [2]
  $ run 'LET q(x,y) = Q(x) IN q(x,y)' '@1 Q(1) q(3,4)\n'
  Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment("Unsupported definition of q/2: the parameter y is not free in its body")
  [2]
  $ run 'LET q(y,x) = Q(x) IN q(x,y)' '@1 Q(1)\n'
  Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment("Unsupported definition of q/2: the parameter y is not free in its body")
  [2]
  $ run 'LETPAST p(x) = P(x,y) OR PREV p(x) IN p(x)' '@1 P(1,2)\n'
  Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment("Unsupported definition of p/1: the variable y is free in its body but not a parameter")
  [2]
  $ run 'LETREC p(x) = P(x,y) OR p(x) IN p(x)' '@1 P(1,2)\n'
  Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment("Unsupported definition of p/1: the variable y is free in its body but not a parameter")
  [2]
  $ run 'FRZ p(x) = P(x,y) IN ONCE p(x)' '@1 P(1,2)\n'
  Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment("Unsupported definition of p/1: the variable y is free in its body but not a parameter")
  [2]
  $ run 'Q(x) AND (LET p(x) = P(x,y) IN p(x))' '@1 P(1,2)\n' -no_rw
  Fatal error: exception Libmonpoly.Verified_adapter.UnsupportedFragment("Unsupported definition of p/1: the variable y is free in its body but not a parameter")
  [2]

The rest of the body is bound with EXISTS or left out with _; a definition may have no parameters.
  $ run 'LET p(x) = EXISTS y. P(x,y) IN p(x)' '@1 P(1,2) p(42)\n'
  @1 (time point 0): (1)
  $ run 'LET p(x) = P(x,_) IN p(x)' '@1 P(1,2) p(42)\n'
  @1 (time point 0): (1)
  $ run 'LET q(y,x) = P(x,y) IN q(a,b)' '@1 P(1,2) q(3,4)\n'
  @1 (time point 0): (2,1)
  $ run 'LET z() = P(1,2) IN z()' '@1 P(1,2)\n@2 P(2,2)\n'
  @1 (time point 0): true

A NaN is printed without its sign, which depends on how it was computed.
  $ run 'r <- SUM x R(x)' '@1 R(inf) R(-inf)\n@2 R(nan)\n'
  @1 (time point 0): (nan)
  @2 (time point 1): (nan)
