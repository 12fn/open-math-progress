"""The identities of sections 4 and 5 of proof.md, by sympy.
Written by the referee session; the assertions were added for this page."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("this program takes no arguments")
import sympy as sp
m,R,H,q,p,v,y,b1,b2,h1,h2,s,x,a,t,th,r=sp.symbols('m R H q p v y b1 b2 h1 h2 s x a t theta rho',positive=True)
done=0
def ok(n,e):
    global done
    assert sp.simplify(e)==0, "identity "+n
    done+=1; print(n, True)
# mu'
w1=1/(1+y);w2=y/(1+y);d=h1-h2
Dt=lambda f: sp.diff(f,h1)*b1*h1+sp.diff(f,h2)*b2*h2+sp.diff(f,y)*y*(h1-h2)
ok("mu'",Dt(w1*h1+w2*h2)-w1*w2*(b1*h1*(1+1/y)+b2*h2*(1+y)-d**2))
d1=Dt(d);d2=Dt(d1)
for b,h in((b1,h1),(b2,h2)):
    T=b*h/d**2; e=Dt(sp.log(T))/d; ok('e_i',e-(b*d-2*d1)/d**2); ok('E_i',d**4*Dt(e)/d-(4*d1**2-2*d*d2-b*d*d1))
ok("d'^2-dd''",d1**2-d*d2-(b2-b1)**2*h1*h2)
Q=1-R;P=1-m*R
E1=2*P**2+2*(m-1)**2*R-P*Q;E2=2*P**2+2*(m-1)**2*R-m*P*Q
ok('E1 quadratic',E1-(q**2-3*(m-1)*q*R+2*(m-1)**2*R**2+2*(m-1)**2*R).subs(q,Q))
ok('E2 quadratic',E2-(q**2-(m-1)*q*(1+2*R)+(m-1)**2*R*(3+R)).subs(q,Q))
ok('disc E1',sp.discriminant(q**2-3*s*q*R+2*s**2*R**2+2*s**2*R,q)-s**2*R*(R-8))
ok('disc E2 in s',sp.discriminant(q**2-s*q*(1+2*R)+s**2*R*(3+R),s)-q**2*(1-8*R))
print('vertex at R=1/8',(Q*(1+2*R)/(2*R*(3+R))).subs(R,sp.Rational(1,8)),' E2 at m=2:',sp.expand(E2.subs(m,2)))
print('log-derivative of vertex',sp.simplify(sp.diff(sp.log(Q*(1+2*R)/(2*R*(3+R))),R)-(-1/(1-R)+2/(1+2*R)-1/R-1/(3+R))))
# Phi_LL
sub={b1:1,b2:m,h1:H,h2:R*H}
Phi=b1*h1/d**2*(1+1/y)+b2*h2/d**2*(1+y)
LL=Dt(Dt(Phi)/d)/d
A1=(Q-2*P)**2+E1;B1=(H*Q**2-(Q-2*P))**2+E1;A2=(m*Q-2*P)**2+E2;B2=(H*Q**2+m*Q-2*P)**2+E2
ok('Phi_LL',LL.subs(sub)-H**3/(H*Q)**6*(A1+B1/y+m*R*A2+m*R*y*B2))
ok('A1 factor',A1-(Q-2*P)*(Q-3*P)-2*(m-1)**2*R); ok('A2 factor',A2-(m*Q-2*P)*(m*Q-3*P)-2*(m-1)**2*R)
low=lambda M:(M-1)**2+4*(M-1)*v+2*(1-v)**2-M*(1-v)
print('B2 lower bound at m=2:',sp.expand(low(2)),' m-derivative',sp.expand(sp.diff(low(m),m)))
ok('B2 dropped term',(m-1+2*v)**2-(m-1)**2-4*(m-1)*v-4*v**2)
# section 4
Y=y; VE=Y/((1+Y)*(th*(1+Y)+1)); ok('Psi',1/VE-((th+1)/Y+2*th+1+th*Y))
ok('Var/E',(Y/(1+Y)**2)/(th+1/(1+Y))-VE)
E=sp.symbols('E',positive=True); g=E/((E-1)*(r**2-E)); ok('4.2 z',g.subs(E,r)-1/(r-1)**2); ok('4.2 z crit',sp.diff(g,E).subs(E,r))
g=E**2/((E-1)*(r-E)); ok('4.2 r',g.subs(E,2*r/(r+1))-4*r/(r-1)**2); ok('4.2 r crit',sp.diff(g,E).subs(E,2*r/(r+1)))
ok('4.3 algebra',1+x-r/(r-x)-x*(r-1-x)/(r-x))
assert (Q*(1+2*R)/(2*R*(3+R))).subs(R, sp.Rational(1, 8)) == sp.Rational(7, 5), "vertex at R = 1/8"
assert sp.expand(E2.subs(m, 2)-4*R**2) == 0, "E_2 at m = 2"
assert sp.simplify(sp.diff(sp.log(Q*(1+2*R)/(2*R*(3+R))), R)-(-1/(1-R)+2/(1+2*R)-1/R-1/(3+R))) == 0, "log-derivative"
assert sp.expand(low(2)-(2*v**2+2*v+1)) == 0 and sp.expand(sp.diff(low(m), m)-(2*m+5*v-3)) == 0, "lower bound for B_2"
assert done == 21, "not every identity was tested"
print("referee_slopes_identities: PASSED")
