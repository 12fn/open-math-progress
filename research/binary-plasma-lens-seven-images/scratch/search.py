import sympy as s
x,y,w,a,b,c=s.symbols('x y w a b c')
u=x*x+y*y+a*a+1
D=u**2-4*a*a*x*x
G=(y-c)*D+2*w*y*u
H=(c*x-b*y)*u-2*a*a*x*(c-y)
R, T=s.div(G,H,x,domain=s.QQ.frac_field(a,b,c,w,y))
print('rem',s.factor(T))
if __name__=='__main__':
 import numpy as np
 for A,W in [(3,39),(3,s.Rational(399,10)),(3,s.Rational(3999,100)),(4,67)]:
  pol=s.resultant(G.subs({a:A,w:W}),H.subs(a,A),x).factor()
  print(A,W,pol)
  p=max(s.factor_list(pol)[1],key=lambda f:s.degree(f[0],y))[0]
  f=s.lambdify((b,c),s.Poly(p,y).all_coeffs(),'numpy')
  for B in np.arange(.1,4.5,.2):
   vals=[]
   for C in np.arange(5*np.sqrt(A**2+1)-2,5.4*np.sqrt(A**2+1)+1,.001):
    roots=np.roots(f(B,C))
    if all(np.isreal(roots)): vals.append(C)
   if vals:print(B,min(vals),max(vals))
