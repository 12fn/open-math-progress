from sympy import *
z,w,r1,r2=symbols('z w r1 r2')
a1,a2,b1,b2,m1,m2=-72,-80,-18,-14,512,-1152
F=[r1**2-(z-a1)*(w-b1), r2**3-(z-a2)*(w-b2), z-m1*r1**-3*(z-a1)-m2*r2**-4*(z-a2), w-m1*r1**-3*(w-b1)-m2*r2**-4*(w-b2)]
pt={z:-64,w:-10,r1:8,r2:4}
print([simplify(f.subs(pt)) for f in F]); J=Matrix(F).jacobian([z,w,r1,r2]).subs(pt); print('det J =',J.det(), 'rank',J.rank())
