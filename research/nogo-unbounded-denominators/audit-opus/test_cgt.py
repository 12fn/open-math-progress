from cgt import *
from fractions import Fraction as F
S = mk([ZERO],[ZERO])
assert numval(number(F(3,8)))==F(3,8)
assert eq(add(number(F(1,2)),number(F(1,2))), number(1))
assert add(S,S)==ZERO
up = canon([ZERO],[S])
assert not le(up,ZERO) and le(ZERO,up) and le(up, number(F(1,1024)))
assert eq(add(number(F(3,4)),number(F(-5,8))), number(F(1,8)))
# {0|1}=1/2 ; {1/2|1} = 3/4 ; {0| 1/2} = 1/4
assert canon([ZERO],[number(1)])==number(F(1,2))
assert numval(canon([number(-1)],[number(2)]))==0
print('cgt ok', show(up), show(canon([number(1)],[number(-1)])))
