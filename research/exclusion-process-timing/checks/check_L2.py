"""L=2 proof checks: (i) E>=F^2 tau for random words, E from the definition; (ii) KKT derivative formulas vs finite differences;
(iii) step-4 algebra; (iv) 1-p10 = int f K from a direct ODE run of the 4-state chain."""
import sys
if not __debug__:raise SystemExit('do not run with -O: it switches the checks off')
if len(sys.argv)>1 and __name__=='__main__':raise SystemExit('unknown argument')
import numpy as np
rng=np.random.default_rng(11)
def E(phi,u,w):
    n=len(phi);Ma,Md=u.sum(),w.sum();A=np.r_[0,np.cumsum(u)[:-1]];D=np.r_[0,np.cumsum(w)[:-1]];t=0
    m=int(45/min(Ma,Md))+2                    # gap i lies between atom i and atom i+1
    for k in range(m+1):
        a=A[None]-A[:,None]+k*Ma;d=D[None]-D[:,None]+k*Md;K=np.exp(-a)+np.exp(-d)-np.exp(-a-d)
        t+=(phi@K@phi) if k else (phi@np.triu(K,1)@phi+phi@phi/2)
    return t
tau=lambda a,d:1/a+1/d-1/(a+d)
def sums(phi,u):                              # past/future sums at atoms (midpoint) and in gaps, kernel e^{-u}
    n=len(phi);M=u.sum();A=np.r_[0,np.cumsum(u)[:-1]];z=1-np.exp(-M)
    P=np.array([sum(phi[j]*(np.exp(-((A[i]-A[j]) if j<i else M+A[i]-A[j]))) for j in range(n))/z for i in range(n)])  # strictly past incl. own lifts
    Fu=np.array([sum(phi[j]*(np.exp(-((A[j]-A[i]) if j>i else M+A[j]-A[i]))) for j in range(n))/z for i in range(n)])
    return P+phi/2,Fu+phi/2,P+phi,Fu            # midpoint past, future; gap after atom i (before its mass): past, future
mn=9;done=skip=0
for _ in range(4000):
    n=rng.integers(1,6);phi,u,w=np.exp(rng.uniform(-3,2,(3,n)));u=u*(rng.random(n)<.7);w=w*(rng.random(n)<.7)
    if u.sum()<.05 or w.sum()<.05:skip+=1;continue
    F=phi.sum();r=E(phi,u,w)/(F*F*tau(u.sum(),w.sum()));assert r>1-1e-10,'E>=F^2 tau';mn=min(mn,r);done+=1
print('min R',mn,' words',done,' left out (too little mass)',skip);assert done>2500 and done+skip==4000 and mn<1.01
kk=cc=0
for _ in range(60):
    n=4;phi,u,w=np.exp(rng.uniform(-2,1,(3,n)));e=1e-5
    (p,q,pg,qg),(P,Q,Pg,Qg),(x,y,xg,yg)=sums(phi,u),sums(phi,w),sums(phi,u+w)
    for i in range(n):
        I=np.eye(n)[i]*e;d=lambda f:(f(1)-f(-1))/2/e
        assert abs(d(lambda s:E(phi+s*I,u,w))-(p+q+P+Q-x-y)[i])<1e-6
        assert abs(d(lambda s:E(phi,u+s*I,w))+(pg*qg-xg*yg)[i])<1e-6
        assert abs(d(lambda s:E(phi,u,w+s*I))+(Pg*Qg-xg*yg)[i])<1e-6;kk+=3
for _ in range(20000):
    S,c,Ma,Md=np.exp(rng.uniform(-4,4,4));th=Ma/(Ma+Md);o=1-th
    assert np.sqrt(S*S+c*c*(1/th**2-1))+np.sqrt(S*S+c*c*(1/o**2-1))-S>=c*(1/th+1/o-1)*(1-1e-10)-1e-9*S;cc+=1
for _ in range(20):                          # (iv) midpoint-exponential run, 4 states
    n=4000;t=(np.arange(n)+.5)/n;co=np.exp(rng.uniform(-1,1.5,3));k=rng.uniform(-.9,.9,3);ph=rng.uniform(0,6.3,3)
    a,b,d=[co[i]*(1+k[i]*np.sin(2*np.pi*t*(i%2+1)+ph[i])) for i in range(3)]
    x=np.ones(4)/4;                          # order 00,10,01,11
    def rhs(x,a,b,d):return np.array([-a*x[0]+d*x[2],a*x[0]-b*x[1]+d*x[3],b*x[1]-(a+d)*x[2],a*x[2]-d*x[3]])
    for rep in range(12):
        p=np.empty(n)
        for i in range(n):
            y=x+rhs(x,a[i],b[i],d[i])/2/n;p[i]=y[1];x=x+rhs(y,a[i],b[i],d[i])/n
    f=b*p/n;Ma,Mb,Md=a.mean(),b.mean(),d.mean();i=int(rng.integers(n));T=int(60/min(Ma,Md))+2
    ka=np.cumsum(a)/n;kd=np.cumsum(d)/n;g=0
    for m in range(T):
        A=ka[i]-ka+m*Ma;D=kd[i]-kd+m*Md;K=np.exp(-A)+np.exp(-D)-np.exp(-A-D);s=f*K
        g+=s.sum() if m else s[:i].sum()+s[i]/2
    assert abs(1-p[i]-g)<2e-3,(1-p[i],g)
    assert f.sum()<=1/(1/Mb+tau(Ma,Md))+1e-9;cc+=1
assert kk==720 and cc==20020;print('derivatives',kk,' algebra and direct runs',cc);print('CHECK PASSED')
