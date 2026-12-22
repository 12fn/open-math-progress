"""Imaginary-pair crossings on the period-4 parent, per parity block, from numerically built blocks."""
from ref_check import *
mp.dps=30
def par(t):
    e=sqrt((t-1)**2+1);H=(t+1)/(2*(t-2));x=sqrt(H*(e*e+(t-1)*e));a,b=(t+e)/2,(t-e)/2;y=(1-t+e)*x
    return [a+x,b+y,a-x,b-y],2*t+3/(t-2)
def blocks(t):
    u,F=par(t); assert max(map(abs,f(u,F)))<1e-20*(1+abs(t))**2; return odd(u,4),F
def hur(M): # Hurwitz: c3 c2 c1 - c1^2 - c3^2 c0
    T=[None]; P=mp.eye(4)
    for k in range(4): P=P*M; T.append(sum(P[i,i] for i in range(4)))
    c3=-T[1]; c2=-(T[2]+c3*T[1])/2; c1=-(T[3]+c3*T[2]+c2*T[1])/3; c0=-(T[4]+c3*T[3]+c2*T[2]+c1*T[1])/4
    return c3*c2*c1-c1**2-c3**2*c0, c1/c3
for i,name in ((0,'even'),(1,'odd')):
    g=lambda t:hur(blocks(t)[0][i])
    t=mpf('-1.0001'); pv=g(t)[0]
    while t>-5000:
        t2=t*mpf('1.002'); v=g(t2)[0]
        if v*pv<0:
            r=mp.findroot(lambda z:g(z)[0],(t,t2),solver='anderson'); w2=g(r)[1]
            print(name,'block Hurwitz zero at F =',mp.nstr(blocks(r)[1],12),'omega^2 =',mp.nstr(w2,8),'(Hopf-type crossing)' if w2>0 else '(neutral saddle, not Hopf)')
        t,pv=t2,v
