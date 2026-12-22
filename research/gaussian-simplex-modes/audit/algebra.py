# exact symbolic check of every displayed identity (sympy)
from sympy import *
t,y,A,R,x=symbols('t y A R x',positive=True)
ok=lambda n,e: print(n, 'OK' if simplify(e)==0 else 'FAIL')
D=t*(1+t); yd=-t**2*y/(1-y)
dot=lambda e: D*diff(e,t)+yd*diff(e,y)
z=t/(1-y); p=z-t
ok('ydot from log y-y',dot(log(y)-y)-D*(1/(1+t)-1))
ok('p',p-t*y/(1-y)); ok('zdot',dot(z)-((1+t)*z-p*z**2)); ok('pdot',dot(p)-p*(1+t-z**2))
ok('(1+t)Tdot',(1+t)*dot(p/(1+t))-p*(1-z**2))
ok('Hdot',dot(p*(1-z**2))-p*(1+t-(4+3*t)*z**2+3*z**4-2*t*z**3))
ok('S slope',1+yd/D-(1-p/(1+t)))
M=1+2*t/3; Z=M+t**3/9
N=lambda X:expand((1+t)*(X-t*diff(X,t))-X**2*(X-t))
X=Function('X')(t)
d=(1/(1+t)-1)-(1/(1-t/X)-1)*diff(1-t/X,t)
ok('comparison derivative',d-t*((1+t)*(X-t*diff(X,t))-X**2*(X-t))/((1+t)*X**2*(X-t)))
print('N(M)=',N(M)); print('-N(Z)=',expand(-N(Z)))
ok('NZ',-N(Z)-(11*t**3/27+4*t**4/9+t**6/27+t**7/81+t**9/729))
ok('M chord',(M-t)**2*(M+t)-(1+t)*(1-t**2)-Rational(32,27)*t**3)
al=(Z**2-1)/(Z**2-t**2)
m4=al*t**4+(1-al)*Z**4; m3=al*t**3+(1-al)*Z**3
ok('mean',al*t**2+(1-al)*Z**2-1)
ok('m4',m4-1-(Z**2-1)*(1-t**2)); ok('m3',m3-Z+t**2*(Z**2-1)/(Z+t))
cert=expand(simplify(-(Z+t)*(3*(m4-1)-2*t*(1+m3)))); print('cert=',cert)
ok('cert',cert-(10*t**3/3+4*t**4+44*t**5/27+13*t**6/9+41*t**7/81+t**8/9+20*t**9/243+t**11/243))
# conj branch series
c=symbols('c2:7'); Y=1-t+sum(ci*t**(i+2) for i,ci in enumerate(c))
e=series(log(Y)-Y-(log(1+t)-t-1),t,0,8).removeO().expand()
sol={}
for k in range(3,8):
    co=e.coeff(t,k).subs(sol); s=solve(co,c[k-3]); assert len(s)==1; sol[c[k-3]]=s[0]
print('tied series',[sol[k] for k in c])
b=A/(1+A); u=symbols('u2:5'); Y=b+sum(ui*t**(i+2) for i,ui in enumerate(u))
g=lambda v:log(v)-v
e=series(log(1+(Y-b)/b)-(Y-b)-(log(1+t)-t),t,0,5).removeO().expand(); sol={}
for k in range(2,5): sol[u[k-2]]=simplify(solve(e.coeff(t,k).subs(sol),u[k-2])[0])
ok('untied2',sol[u[0]]+A/2);ok('untied3',sol[u[1]]-A/3);ok('untied4',sol[u[2]]-A*(-Rational(1,4)+(1+A)**2/8))
print('quartic floor',Rational(44,135)-Rational(4,3)/8)
