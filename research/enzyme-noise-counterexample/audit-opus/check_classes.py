import sympy as sp, numpy as np, random
exec(open('check_moments.py').read().split('# 1 author')[0])
a,b,v,w,tA,tB,q,p=sp.symbols('a b v w tA tB q p',positive=True); s=a+b
# branch-dependent reset, one capture: q=P(J=B), p=P(start B) stationary
sol=sp.solve([q-(p*x+a)/(x+s), p-(tA*(1-q)+(1-tB)*q)],[q,p],dict=True)[0]
print('q=',sp.factor(sol[q]),' dq/dx=',sp.factor(sp.diff(sol[q],x)))
# decaying-oscillation realisation, L=1+e^{-t}cos(3t)/2, 11 conformers
N=10;th=2*np.pi/N;c=3/np.sin(th);d=1-3*np.tan(th/2);print('c,d',c,d)
G=np.zeros((N+1,N+1))
for k in range(N): G[k,(k+1)%N]+=c;G[k,N]+=d;G[k,k]-=c+d
wv=np.array([1+.5*np.cos(k*th) for k in range(N)]+[1.])
rho=np.eye(N+1)[0]
from scipy.linalg import expm
print('L err',max(abs(rho @ expm(t*G) @ wv-(1+.5*np.exp(-t)*np.cos(3*t))) for t in np.linspace(0,6,40)))
for X in (.3,1,4.):
    D=X*rho @ np.linalg.solve(X*np.eye(N+1)-G,wv); print(X,D,1+.5*X*(X+1)/((X+1)**2+9))
# simulation of neat reversible member at x=2: mean 15/8, F=727/135
rate={'A':[('B',1.),('U',2.)],'B':[('A',1.),('V',2.)],'U':[('A',.2),('P',.8)],'V':[('B',1/3),('W',2.)],'W':[('V',1.),('P',2.)]}
random.seed(5);n=1000000;S=S2=0.
for _ in range(n):
    st='A';t=0.
    while st!='P':
        e=rate[st];R0=sum(r for _,r in e);t+=random.expovariate(R0);y=random.random()*R0
        for j,r in e:
            y-=r
            if y<=0: break
        st=j
    S+=t;S2+=t*t
m=S/n;var=S2/n-m*m
print('sim mean',m,15/8,'F',9*var/m**2,727/135)
# best quadratic vs F size for author's model
f=lambda X:1+X**2-X**2/(2*(X+2))
# Fano check: stationary-reset martingale: not simulated
