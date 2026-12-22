import sympy as sp
exec(open('check_moments.py').read().split('# 1 author')[0])
# reversible family with (k,g)->(0,0), f=h=2 recovers author's; explicit formula F = poly + C/(x+x0)
a,b,f,g,h,k=sp.symbols('a b f g h k',positive=True);s=a+b
p=f*h/(f+g+h);q=k*p;qq=k*f*h/(g+h);tau=1/(p*(1+k))
m,u=moments('ABUVW',[('A','B',a),('B','A',b),('A','U',x),('U','A',q),('U','P',p),('B','V',x),('V','B',qq),('V','W',f),('W','V',g),('W','P',h)])
F=(1+x*tau)**2*(u['A']/m['A']**2-1)
C=2*a*s*(k*f*h-s*(1+k)*(g+h))/(f*h*(g+h))
rem=sp.cancel(sp.together(F-C/(x+(1+k)*s)));n,d=sp.fraction(rem);print('poly remainder?',d.has(x));P=sp.Poly(n,x)
print([sp.factor(c/d) for c in P.all_coeffs()])
for val in [{a:1,b:1,f:2,h:2,g:0,k:0}]: print(sp.simplify(F.subs(val)-(1+x**2-x**2/(2*(x+2)))))
