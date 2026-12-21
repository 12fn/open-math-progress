"""High-precision (python-flint arb, 320 bits) Gragg-Bulirsch-Stoer integration of base eq (5)
in balanced coordinates (lower pair divided by eps), graded mesh near the collision phi=pi/2.
Epsilon-derivatives by central differences (step eps*1e-30). Raw K_s from base (11).
Not a validated integrator: used only as a high-precision numerical cross-check."""
import sys
from flint import arb, arb_mat, ctx
ctx.prec=384
SUB=4; KK=12
PI=arb.pi()
def gen(phi,eps):
    m=phi.cos(); m2=m*m; f=m2+m2*m2
    q=1/(1+eps*eps*f).sqrt()
    a=2*eps*m2*q          # diag blocks -a*L, L=[[0,-1],[1,0]] -> [[0,a],[-a,0]]
    u=eps*q
    l0=(-1+eps*eps*(1+9*m2*m2))*q/eps; l1=(-1+eps*eps*(1-3*m2*m2))*q/eps
    z=arb(0)
    return arb_mat([[z,a,u,z],[-a,z,z,u],[l0,z,z,a],[z,l1,-a,z]])
def strip(A): return arb_mat([[arb(A[i,j].mid()) for j in range(A.ncols())] for i in range(A.nrows())])
def gbs_step(y,phi,H,eps,K=10):
    T=[]
    for k in range(1,K+1):
        n=2*k; h=H/n
        z0=y; z1=y+h*(gen(phi,eps)*y)
        for i in range(1,n):
            z0,z1=z1,strip(z0+2*h*(gen(phi+i*h,eps)*z1))
        r=(z1+z0+h*(gen(phi+H,eps)*z1))*arb(0.5)
        T.append([strip(r)])
        for j in range(1,k):
            ratio=arb(n*n)/arb((2*(k-j))**2)
            T[k-1].append(strip(T[k-1][j-1]+(T[k-1][j-1]-T[k-2][j-1])*(1/(ratio-1))))
    return T[-1][-1]
def mesh(eps):
    e=max(float(eps.mid()),1.0)
    d=[]; x=1.5707963267948966
    while x>0.2/e: d.append(x); x*=0.85
    lin=int(40)
    d+= [x*(lin-i)/lin for i in range(lin)]
    d.append(0.0)
    return d   # values of pi/2-phi, decreasing to 0
def Ftilde(eps):
    nodes=[PI/2-arb(v) for v in mesh(eps)]; nodes[0]=arb(0); nodes[-1]=PI/2
    y=arb_mat([[1 if i==j else 0 for j in range(4)] for i in range(4)])
    for a,b in zip(nodes[:-1],nodes[1:]):
        H=b-a
        # substeps so that H*frequency stays small
        for q_ in range(SUB): y=gbs_step(y,a+q_*H/SUB,H/SUB,eps,K=KK)
        y=arb_mat([[arb(y[i,j].mid()) for j in range(4)] for i in range(4)])
    return y
def F_of(eps):
    Ft=Ftilde(eps)
    S=arb_mat([[1,0,0,0],[0,1,0,0],[0,0,1/eps,0],[0,0,0,1/eps]])
    Si=arb_mat([[1,0,0,0],[0,1,0,0],[0,0,eps,0],[0,0,0,eps]])
    return Si*Ft*S
Rm=arb_mat([[1,0,0,0],[0,-1,0,0],[0,0,-1,0],[0,0,0,1]])
def blocks(eps):
    F=F_of(eps); F=arb_mat([[arb(F[i,j].mid()) for j in range(4)] for i in range(4)]); Fi=F.inv()
    M=-(Rm*Fi*Rm*F); N=F*M*Fi
    return M,N
def tests(h):
    h=arb(h); eps=arb((h**arb(1.5)/arb(2).sqrt()).mid())
    dl=arb((eps*arb(10)**-30).mid())
    out={}
    vals=[]
    for e in (eps-dl,eps,eps+dl):
        M,N=blocks(e); a1=M[0,0]+M[3,3]; a0=M[0,0]*M[3,3]-M[0,3]*M[3,0]; vals.append((a1,a0,M,N))
    (a1m,a0m,_,_),(a1,a0,M,N),(a1p_,a0p_,_,_)=vals
    a1p=(a1p_-a1m)/(2*dl); a0p=(a0p_-a0m)/(2*dl)
    a1pp=(a1p_-2*a1+a1m)/(dl*dl); a0pp=(a0p_-2*a0+a0m)/(dl*dl)
    P=lambda X: X*X-a1*X+a0
    Dl=a1p**2*a0-a1p*a0p*a1+a0p**2
    Bs=a1p**2*(a1**2-2*a0-2*a0**2)-2*a1p*a0p*(a1-a1*a0)+a0p**2*(2-a1**2+2*a0)
    Bsp=(2*a1p*a1pp*(a1**2-2*a0-2*a0**2)+a1p**2*(2*a1*a1p-2*a0p-4*a0*a0p)
         -2*(a1pp*a0p+a1p*a0pp)*(a1-a1*a0)-2*a1p*a0p*(a1p-a1p*a0-a1*a0p)
         +2*a0p*a0pp*(2-a1**2+2*a0)+a0p**2*(-2*a1*a1p+2*a0p))
    Dlp=(2*a1p*a1pp*a0+a1p**2*a0p-(a1pp*a0p+a1p*a0pp)*a1-a1p*a0p*a1p+2*a0p*a0pp)
    PP=P(1)*P(-1); PPp=(-a1p+a0p)*P(-1)+P(1)*(a1p+a0p)
    Cs=Dl**2*PP; Csp=2*Dl*Dlp*PP+Dl**2*PPp
    Ks=2*Bs*Bsp*Cs-Bs**2*Csp
    sl=[P(M[0,0]+2*eps*M[0,3]),P(M[0,0]-2*eps*M[0,3]),P(M[1,1]+2*eps*M[1,2]),P(M[1,1]-2*eps*M[1,2]),P(N[0,0]),P(N[1,1])]
    T=[a1*a1-4*a0,P(1),P(-1),M[0,3],M[1,2],N[0,3],N[1,2],*sl,Dl,Ks]
    return T,a1/2
def sg(x):
    x=float(x.mid()); return '+' if x>0 else '-'
if __name__=='__main__':
    for hs in sys.argv[1:]:
        T,b=tests(hs)
        print(hs,' '.join(sg(t) for t in T[:3]),' '.join(sg(t) for t in T[3:7]),' '.join(sg(t) for t in T[7:13]),sg(T[13]),sg(T[14]),
              'Ks=%.4e Dl=%.4e b=%.6e'%(float(T[14].mid()),float(T[13].mid()),float(b.mid())),flush=True)
