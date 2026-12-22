from sympy import *
x,p=symbols('x p',positive=True)
F=Function('F'); a,b,d,e=symbols('a b d e')
op=lambda E: diff(E,x)/F(x).diff(x)
Q=x/F(x).diff(x)
for i in range(3): Q=op(Q)
S=Q.subs(F(x).diff(x,4),e).subs(F(x).diff(x,3),d).subs(F(x).diff(x,2),b).subs(F(x).diff(x),a)
print('Qppp identity',simplify(S-(-4*d/a**5+15*b**2/a**6+x*(-e/a**5+10*b*d/a**6-15*b**3/a**7))))
print('Qppp/3 bound at P=1:',float((4*208*32+15*256*64+1.5*(2176*32+10*16*208*64+15*4096*128))/3))
import math
print('1e7 T^4 e^-2T at 15:',1e7*15**4*math.exp(-30),'z',15*math.exp(-15), 'sum e^15 to 21', sum(Rational(15)**k/factorial(k) for k in range(22))>3*10**6, 'needs only', float((15**2*sqrt(10**8))))
A,y,w=symbols('A y w',positive=True)
L=symbols('L')
# 2.3: w' and w''
W=Function('W')
print('done')
