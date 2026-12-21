"""Arithmetic audit of the hand estimates in §§3–8, using rationals only."""
from fractions import Fraction as F
from math import comb, factorial

def verify(test):
    if not test:
        raise ArithmeticError('bound failed')

r = F('.75')
def trig(z,odd):
    return sum((-1)**k*z**(2*k+odd)/factorial(2*k+odd) for k in range(5))

verify(24*F('.205')**2 > 1 and 480*F('.046')**2 > 1)
# Rows for the outer disk. Taylor polynomials of the indicated signs bound above.
verify(((1+F('1.7')**2/16)**-8+F(1,256))/2 < F('.135'))
for x,c,ep in [('.46','.897','.090'),('.59','.832','.029'),('.64','.803','.017')]:
    verify(trig(F(x),0)<F(c))
    verify((F(c)**16+F(1,256))/2 < F(ep))
for x,s,odd in [('.46','.8','.359'),('.59','.926','.402'),('.64','.96','.436')]:
    verify(trig(2*F(x),1)<F(s))
    verify((1+F(s)**16)/8 < F(odd)**2)
verify((1+1/F('1.18'))/8 < F('.481')**2)
verify(F(2*comb(16,8),2**16)<F('.393'))
verify((F('.5')-F('.017')-F('.393'))**2 > F('.09')**2/2)
# The mirrored tail and the three high terms in (6).
x=F('1.7')
verify(1/(120*(1-x**4/42))+x**6/2**17 < F('.103')**2)
v=x/4
verify(24**2>comb(16,3))
verify((24*v**13+4*v**15+v**16)/2<F('.0003'))
# Odd series starting at m=7. Use sqrt(72)>8.48, sqrt(5040)>70.99.
verify(F('8.48')**2<72 and F('70.99')**2<5040)
verify(1/(2*F('70.99')*(1-r**2/F('8.48'))) < F('.008'))
verify(F(72,42)*r**2/F('8.48') < F('.114'))
verify(42/(2*F('70.99')*(1-F('.114'))) < F('.34'))
verify(15*(r/4)**14/2 < F('.0001'))
verify(2*F('.708')**2>1 and 54*F('.273')**2>4)
rows=[('.75','.105','.482'),('.68','.124','.493'),('.61','.14','.490'),
      ('.54','.16','.494'),('.48','.18','.495'),('.42','.205','.497')]
for row in rows:
    R,d,limit = map(F,row)
    A = 2*d*R*(3-F(13,16)*R**2)
    B = F('.92')*R**3
    T = F('.34')*R**5+F('.0001')
    verify(max(A,B,F('.708')*A+F('.273')*B)+T<limit<F('.5'))
verify(F('.5')-r/2-F('.046')*r**5-F('.008')*r**7>0)
verify(F('.205')*r**3+F('.008')*r**7+(r/4)**16/2 < r**2/4)
verify(F('.92')*r**3+F('.34')*r**5+F('.0001')<F('.5'))
verify(F('.046')*r**5+F('.008')*r**7+(r/4)**16/2 < 7*r**4/128)
# Use 3 < pi < 22/7, exp(1)>2.7 and the lower Taylor sum for exp(7/2).
a=F(22,7*16)
verify(a/(1-a*a/2)<F(1,4) and F(1,4)**16<F('.01'))
verify(F('.99')*F(7,22)>F(1,4))
exp35=sum(F(7,2)**j/factorial(j) for j in range(8))
verify(1/(1-1/exp35)<F('1.04'))
verify(F('1.04')**2*16/(3*3*F('2.7'))<F('.99'))
print('PASS rational bounds')
