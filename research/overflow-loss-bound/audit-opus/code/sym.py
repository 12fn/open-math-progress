from sympy import *
A,N,d,b,t,x,H,s=symbols('A N d b t x H s',positive=True)
# (17)
m=N-d
V=m*d*(1+d)/(N+d**2)
expr=1+d-2*V/m-(1/d+2*d/(N+d**2))*V
print('17',simplify(expr-d*(1+d)**2*(d**2-N)/(N+d**2)**2))
# D Lambda
bb=symbols('bb'); V=m-bb*d
print('DL',simplify(d-V/(1+d)-d*V/m-m/(1+d)*(bb*d*(N+d**2)/m**2-1)))
# sec 13
D=A**2+2*A+2
Lf=2*(A+2)/D-log((A**2+4*A+6)/(A+1)**2)
print('13',simplify(diff(Lf,A)-2*(4-8*A-16*A**2-8*A**3-A**4)/(D**2*(A+1)*(A**2+4*A+6))))
print('F',simplify(diff(x**3/(x**2+2*x+2),x)-x**2*(x**2+4*x+6)/(x**2+2*x+2)**2))
# sec 12 polynomial
U,W=t,Integer(1)
a=t
for _ in range(2): a=together(t+a**3/(a**2+2*a+2))
est=1-a*(1-(a**2/2)/(1+a+a**2/2))/t
tru=((3*t)**6/720)/sum((3*t)**i/factorial(i) for i in range(7))
R=together(tru/est)
def UV():
    U,V=t,Integer(1)
    for _ in range(2):
        W=U**2+2*U*V+2*V**2
        U,V=expand(t*V*W+U**3),expand(V*W)
    return U,V,expand(U**2+2*U*V+2*V**2)
U,V,W=UV(); P=expand(t*W-2*U*(U+V)); Q=sum(factorial(6)/factorial(i)*(3*t)**i for i in range(7))
print('ratio identity',simplify(R-(3*t)**6*t*W/(P*Q)))
pol=Poly(expand((3*t)**6*t*W-P*Q),t); print(pol.degree(), [c/144 for c in reversed(pol.all_coeffs())][7:], [c for c in reversed(pol.all_coeffs())][:7])
# ODE & forcing
c=symbols('c',positive=True); Dl=c+2*H/3+Rational(57,100)*s
print(Poly(expand(Dl**2-(s+H)*Dl-1-Rational(57,100)*(1+H*s)),s).all_coeffs())
# large load asymptotics: true and IESA for G, N small symbolic, eps=1/rho
e=symbols('e',positive=True)
def erl(n,a): return (a**n/factorial(n))/sum(a**i/factorial(i) for i in range(n+1))
for n in (1,2,3,4):
  for G in (2,3,4):
    lam=n/e; a=lam
    ser=lambda z,k:series(z,e,0,k).removeO()
    a=lam
    for _ in range(G-1): a=ser(simplify(lam+a*erl(n,a)),7)
    est=ser(together(1-a*(1-erl(n,a))/lam),7); 
    tr=ser(together(erl(n*G,G*lam)),7)
    print(n,G,factor(ser(tr/est-1,5)))
