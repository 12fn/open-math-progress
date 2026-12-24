"""EXACT, L=3: J3 >= (3/4)*min(J2(a,b,c),J2(b,c,d)) for all positive rates; the constant 3/4 is best for this comparison (nothing is said about the gain itself).
Certificate: with I=1/J2, D=(4/3)(d*I(a,b,c)+a*I(b,c,d))/(a+d)-1/J3 has positive denominator and numerator
 = (polynomial with coefficients >=0) + six terms (m1+m2-2 sqrt(m1 m2))."""
import sys
if not __debug__:raise SystemExit('do not run with -O: it switches the checks off')
if len(sys.argv)>1 and __name__=='__main__':raise SystemExit('unknown argument')
import sympy as s
from cert_small import Qs
a,b,c,d=R=s.symbols('a b c d',positive=True)
Q=Qs(3);A=s.zeros(8)
for k in range(4):A+=R[k]*s.Matrix(Q[k])
M=A.copy();M[7,:]=s.ones(1,8);p=M.LUsolve(s.Matrix([0]*7+[1]));assert all(s.simplify(x)==0 for x in A*p)
J=s.factor(sum(a*p[i] for i in range(8) if not i&1))
Q2=Qs(2);A2=a*s.Matrix(Q2[0])+b*s.Matrix(Q2[1])+c*s.Matrix(Q2[2]);M=A2.copy();M[3,:]=s.ones(1,4);p2=M.LUsolve(s.Matrix([0,0,0,1]))
i2=lambda x,y,z:1/x+1/y+1/z-1/(x+z)
assert s.simplify(1/(a*(p2[0]+p2[2]))-i2(a,b,c))==0
n,q=s.fraction(s.factor(s.Rational(4,3)*(d*i2(a,b,c)+a*i2(b,c,d))/(a+d)-1/J))
assert all(t>0 for t in s.Poly(s.expand(q),*R).coeffs())
SQ=[((5,3,2,0),(3,3,2,2)),((5,3,2,0),(1,3,2,4)),((4,3,3,0),(2,3,3,2)),((4,2,3,1),(0,2,3,5)),((2,3,3,2),(0,3,3,4)),((2,2,3,3),(0,2,3,5))]
mon=lambda m:a**m[0]*b**m[1]*c**m[2]*d**m[3]
sq=0
for x,y in SQ:
    t=tuple((i+j)//2 for i,j in zip(x,y));assert all((i+j)%2==0 for i,j in zip(x,y));sq+=mon(x)+mon(y)-2*mon(t)
rest=s.Poly(s.expand(n-sq),*R);assert len(SQ)==6 and min(rest.coeffs())>=0,'certificate'
B=s.symbols('B',positive=True);assert s.limit(J.subs({a:1,d:1,b:B,c:B}),B,s.oo)==s.Rational(3,4) and s.limit(1/i2(1,B,B),B,s.oo)==1
assert len(s.Poly(s.expand(n),*R).terms())==67
print('terms',len(s.Poly(s.expand(n),*R).terms()),'remainder min coeff',min(rest.coeffs()));print('CHECK PASSED')
