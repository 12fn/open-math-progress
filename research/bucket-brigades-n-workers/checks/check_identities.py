"""Symbolic checks of the identities used in proof.md (n = 3 energies; the all-n energy identity for n = 3..6;
the summation formula for z_i).  Everything is exact; the script asserts and refuses to run with asserts off."""
import sys
if not __debug__: sys.exit('run without -O')
import sympy as sp

def three_workers():
    a,b=sp.symbols('a b'); em,e0,e1,e2=sp.symbols('em e0 e1 e2')
    # Case A: V(k)=w^2-(d/2)(e_k^2+a e_{k-1}^2)+(d/2)(e_k-e_{k-1})^2
    d=1+a-b; V=lambda x,y:(y+a*x)**2-d/2*(y**2+a*x**2)+d/2*(y-x)**2
    s=e2+b*e1+a*e0
    assert sp.expand(V(e1,e2)-V(e0,e1)+d/2*(1-a)*(e1-e0)**2-s*(e2-(1-a)*e1-a*e0))==0
    # Case B
    q=1-b
    Phi=lambda x,y,z:-a/2*x**2+(b**2/2-1)*y**2+a/2*z**2+(a*b-b)/2*x*y+(a*b/2-a+b/2+1)*y*z+(-a*b/2+a+b/2)*x*z
    Dp,D,Dm=e2-e1,e1-e0,e0-em
    Q=a*(Dp+Dm)**2+b*(1+a)*(Dp+Dm)*D+(b**2+(1-a)*(2-b))*D**2
    lhs=(e1+b*e0+a*em)*((e2-q*e1)-(e1-q*e0))
    assert sp.expand(lhs-(Phi(e0,e1,e2)-Phi(em,e0,e1))+Q/2)==0
    # completing the square
    kap=(1-a)*(2-b)-b**2*(1-a)**2/(4*a)
    assert sp.simplify(Q-a*(Dp+Dm+b*(1+a)/(2*a)*D)**2-kap*D**2)==0
    print('three workers: energies A and B ok')

def energy(n):
    r=list(sp.symbols('r1:%d'%n,positive=True))+[sp.Integer(1)]          # r_1..r_{n-1}, r_n=1
    q=list(sp.symbols('q1:%d'%n)); q.append(1-sum(q))                     # gaps, total 1
    s=[sp.Integer(0)]+list(sp.symbols('s1:%d'%n))+[sp.Integer(0)]         # s_0=0, s_1..s_{n-1}, s_n=0
    R=lambda i:r[i-1]
    x=[sum(q[:i]) for i in range(n)]; T=q[n-1]                            # x_1=0,...,x_n
    y=[x[i]+r[i]*T-s[i+1] for i in range(n)]
    assert sp.expand(y[n-1]-1)==0
    xn=[sp.Integer(0)]+y[:-1]; qn=[xn[i+1]-xn[i] for i in range(n-1)]+[1-xn[-1]]
    E=sum(q[i]**2/r[i] for i in range(n)); En=sum(qn[i]**2/r[i] for i in range(n))
    sig=[s[i]-s[i+1] for i in range(n)]                                   # sigma_0..sigma_{n-1}
    z=[None]+[q[i-1]-R(i)*T for i in range(1,n+1)]
    rhs=E-sum((1/R(i)-1/R(i+1))*z[i]**2 for i in range(1,n))-sum(sig[i]**2/R(i+1) for i in range(n))
    # exact form, before using s_i q'_{i+1}=0:
    rhs+=2*sum(s[i]*(qn[i]/R(i+1)-qn[i-1]/R(i)) for i in range(1,n))
    assert sp.expand(sp.together(En-rhs).as_numer_denom()[0])==0
    # one-step relation z_i = z'_{i+1} + r_{i+1}(T'-T) - sigma_i
    zn=[None]+[qn[i-1]-R(i)*qn[-1] for i in range(1,n+1)]
    for i in range(1,n): assert sp.expand(z[i]-zn[i+1]-R(i+1)*(qn[-1]-T)+sig[i])==0
    print('n =',n,': energy identity and one-step relation ok')

if __name__=='__main__':
    three_workers()
    for n in (3,4,5,6): energy(n)
