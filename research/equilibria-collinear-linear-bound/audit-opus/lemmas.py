import mpmath as mp, random, sympy as sp, math
mp.mp.dps=40; random.seed(3); U=random.uniform
def data(n):
    a=[mp.mpf(U(-4,4)) for _ in range(n)]; l=[mp.mpf(U(.05,1)) for _ in range(n)]; s=sum(l); l=[x/s for x in l]
    b=mp.mpf(U(0,1)); return a,l,1-b,b
def Vf(z,w,a,l,k,b):
    x=(z+w)/2;y=(z-w)/(2j)
    return k/2*(z*w-1)+b*(y-1)+sum(L*((1+A*A)**1.5/(mp.sqrt(z-A)*mp.sqrt(w-A))-(1+A*A)-A*x) for A,L in zip(a,l))
def p(u,e): return mp.exp(e*mp.log(u))
def F1(z,w,a,l,k,b): return k*w-1j*b-sum(L*((1+A*A)**1.5*p(z-A,-1.5)*p(w-A,-.5)+A) for A,L in zip(a,l))
def F2(z,w,a,l,k,b): return k*z+1j*b-sum(L*((1+A*A)**1.5*p(z-A,-.5)*p(w-A,-1.5)+A) for A,L in zip(a,l))
def ker(z,w,a,l,e,f,c): return c*sum(L*(1+A*A)**1.5*p(z-A,e)*p(w-A,f) for A,L in zip(a,l))
err={}
def rec(n,v): err[n]=max(err.get(n,0),float(abs(v)))
for t in range(60):
    d=data(random.randint(2,7)); a,l,k,b=d
    z=mp.mpc(U(-3,3),U(.1,3)); w=mp.mpc(U(-3,3),-U(.1,3)); dz=z-w; y=dz/2j
    f1,f2=F1(z,w,*d),F2(z,w,*d); S=ker(z,w,a,l,-1.5,-1.5,1); T=k+S/2
    f1z=ker(z,w,a,l,-2.5,-.5,1.5); f2w=ker(z,w,a,l,-.5,-2.5,1.5)
    rec('F1=2V_z',f1-2*mp.diff(lambda q:Vf(q,w,*d),z)); rec('F2=2V_w',f2-2*mp.diff(lambda q:Vf(z,q,*d),w))
    rec('F1_w=T',mp.diff(lambda q:F1(z,q,*d),w)-T); rec('F1_z',mp.diff(lambda q:F1(q,w,*d),z)-f1z)
    rec('(1)',f1-f2-dz*(S-k)+2j*b); rec('(1)T',T-1.5*k-1j*b/dz-(f1-f2)/(2*dz))
    L=lambda q,r: mp.sqrt(q-r)*Vf(q,r,*d)
    Lzw=mp.diff(lambda q,r:L(q,r),(z,w),(1,1)); rec('(40)',Lzw-mp.sqrt(dz)/2*(1.5*k+1j*b/dz)-L(z,w)/(4*dz**2))
    rec('Lzz product rule',mp.diff(lambda q:L(q,w),z,2)-(mp.sqrt(dz)*f1z/2+f1/(2*mp.sqrt(dz))-Vf(z,w,*d)/(4*dz**1.5)))
    D=sum(l[i]*l[j]*(a[i]-a[j])**2*((1+a[i]**2)*(1+a[j]**2))**1.5*p(z-a[i],-2.5)*p(w-a[i],-2.5)*p(z-a[j],-2.5)*p(w-a[j],-2.5) for i in range(len(a)) for j in range(i))
    rec('(9)/(11)',T*T-f1z*f2w-(k-S)*(k+2*S)-9*y*y*D)
    B=1.5*(k*w-1j*b-sum(X*((1+A*A)**1.5*p(z-A,-2.5)*p(w-A,.5)+A) for A,X in zip(a,l))); rec('(21)',dz*f1z+1.5*f1-B)
    zz,ww=mp.conj(w),mp.conj(z); rec('reverse symmetry L=i conj L',L(zz,ww)-1j*mp.conj(L(z,w)))
    # atom background: positive real product and projection
    P=U(-3,3); A0=P+random.choice([-1,1])*U(.1,3); B0=P+(1 if A0>P else -1)*U(.1,3)
    v=p(mp.mpc(A0-P,1e-30),-2.5)*p(mp.mpc(B0-P,-1e-30),-.5); assert v.real>0 and abs(v.imag)<1e-20
    # section 2 ODEs (5),(6) in physical variables
    n=len(a);m=[mp.mpf(U(.1,2)) for _ in a];x=mp.mpf(U(-4,4));yy=mp.mpf(U(.2,3));u=yy**2
    def Q(x,u):
        r=[mp.sqrt((x-A)**2+u) for A in a];wt=[M/R**3 for M,R in zip(m,r)]
        S=sum(wt);A_=sum(c/R**2 for c,R in zip(wt,r));B1=sum(c*(x-A)/R**2 for c,A,R in zip(wt,a,r));D=A_*(S-u*A_)-B1**2
        return S,A_,B1,D,1+2*S-3*u*A_
    S,A_,B1,DD,Cx=Q(x,u); D2=sum(m[i]*m[j]*(a[i]-a[j])**2/(((x-a[i])**2+u)*((x-a[j])**2+u))**2.5 for i in range(n) for j in range(i)); rec('D pair sum',(DD-D2)/D2)
    xi=-1.5*B1/Cx; Sf=lambda X,V:Q(X,V)[0]
    Sp=mp.diff(Sf,(x,u),(1,0))*xi+mp.diff(Sf,(x,u),(0,1)); rec('(5)',Sp-1.5/Cx*((S-1)*A_-3*DD))
    dH=(S-1)+yy*Sp*2*yy; H=yy*(S-1); rec('(6)',dH-(1+2*S)/(yy*Cx)*(H-9*yy**3*DD/(1+2*S)))
for t in range(5):
    v=mp.mpc(U(-2,2),-U(.1,2)); I=mp.quad(lambda s:2*p(v-1j*s*s,-1.5),[0,1,3,10,mp.inf]); rec('(HI)',I-2*mp.exp(1j*mp.pi/4)/v)
# 3.5: density laws
mp.mp.dps=20
for t in range(3):
    b=mp.mpf(U(.1,1));k=1-b;y=mp.mpf(U(.3,2))
    S=k+2*mp.quad(lambda q:((1+q*q)/(q*q+y*y))**1.5*b*q/2/(1+q*q)**1.5,[0,1,10,mp.inf]); rec('vertical law Q=0',k*y+b-y*S)
def beta(s,v,t): return t**(s-1)*(1-t)**(v-1)/mp.beta(s,v)
for x in (.3,-.6):
    # E over U1,U2 of (1-qx)^(-3/2) even part ; second eq (28)
    f=lambda g: mp.quad(lambda th,ph: g(mp.sin(th)**2,mp.sin(ph)**2)*4*mp.sin(th)*mp.cos(th)*mp.sin(ph)*mp.cos(ph)*beta(.5,.25,mp.sin(th)**2)*beta(.5,.75,mp.sin(ph)**2),[0,mp.pi/4,mp.pi/2-1e-9],[0,mp.pi/4,mp.pi/2-1e-9])
    mp.mp.dps=15
    ev=lambda q,e:((1-q*x)**e+(1+q*x)**e)/2
    rec('(28)a (quadrature, tol 1e-3)',f(lambda s,t:ev(mp.sqrt(s*t),-1.5))-(1-x*x)**-.5)
    rec('(28)b (quadrature, tol 1e-3)',1.5*f(lambda s,t:s*ev(mp.sqrt(s*t),-2.5))-(1-x*x)**-1.5)
for j in range(12):
    rf=sp.rf;H=sp.Rational(1,2);q=sp.Rational(1,4)
    A=rf(H,j)**2/(rf(3*q,j)*rf(5*q,j)); assert A==rf(H,j)*sp.factorial(2*j)/(sp.factorial(j)*rf(3*H,2*j))
    assert sp.simplify(A*(j+H)/(j+3*q)-2*rf(3*H,j)*sp.factorial(2*j)/(3*sp.factorial(j)*rf(5*H,2*j)))==0
for n in sorted(err): print(f'{n:40s} max error {err[n]:.2e}')
# 6.3 algebra
p0,p1,q0,q1,a0,z=sp.symbols('p0 p1 q0 q1 a0 z')
Uz=1+p0*z+(p1+p0**2)*z**2/2; f=a0*(z+p0*z**2/2); V=1+q0*f+(q1+q0**2)*f**2/2
e=sp.series(sp.expand(Uz*V),z,0,3).removeO(); c1=sp.expand(e.coeff(z,1)); q=sp.solve(c1,q0)[0]
c2=sp.simplify(2*e.coeff(z,2).subs(q0,q)); print('6.3 second jet:',c2,' -> divide by p0^2:', sp.simplify((c2-(p1+a0**2*q1-p0**2))),'(0 means p1/p0^2+q1/q0^2=1)')
# 4.1 nested grids
from fractions import Fraction as Fr
for a in range(-6,6):
    for m in range(-5,6):
        v=Fr(2)**(a+1)*(m+Fr(-1 if (a+1)%2 else 1,3)); assert ((v/Fr(2)**a)-Fr(-1 if a%2 else 1,3)).denominator==1
print('nested shifted grids ok')
print('exponents: .99/.97-1 =',.99/.97-1,'; s sqrt(q)/tau power',.97+.05-1,'; s q^-5/2 power',.97-.25,'> 2/3; wall depth power in beta',1.5*.97)
# U cutoff and penalty
w1=1;pm=9
for _ in range(200000):
    r=U(1,30);th=U(-math.pi/2,math.pi/2);v=complex(r*math.cos(th),r*math.sin(th));w1=min(w1,(v/(1+v)).real)
    s=1;x=U(-1,1);yv=U(1e-6,math.sqrt(max(1e-9,1-x*x)));pm=min(pm,4/math.pi*(math.atan((2-x)/yv)+math.atan((2+x)/yv)))
print('min Re v/(d+v) for |v|>=d:',w1,' (claimed>=.5); min interval penalty on half disk:',pm,'(claimed>=2)')
