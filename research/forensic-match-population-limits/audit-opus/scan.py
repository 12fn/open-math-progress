"""(a) estimate (1) and (4) of proof.md against exact match probabilities; (b) float scan of M/U against the conjectured bound."""
from engine import *
from enumerate_limits import eq2
from math import factorial
def run(f,p,L,Ns,us):
    ev=f(L); worst=None
    for N in Ns:
        T={m:system(ev,m,2*N,1.0) for m in 'UM'}; row=[]
        lim=float(eq2('M',p,N,L)/eq2('U',p,N,L))
        for u in us:
            q=1-u; P={m:sum(c*solve(T[m],q)[k] for k,c in ev.items()) for m in 'UM'}
            for m in 'UM':
                d=P[m]/q**(2*p*L)-float(eq2(m,p,N,L)); assert -1e-9*float(eq2(m,p,N,L))<=d<=L*p*p*q*q*(1+1e-9),(m,N,u,d)
            row.append(P['M']/P['U'])
        a=2.0**(1-L); q=.5
        P={m:sum(c*solve(T[m],q)[k] for k,c in ev.items()) for m in 'UM'}
        e4=[((2*N)**p*P[m]/q**(2*p*L)/(factorial(p)*((a*a if m=='U' else a)/(1-a*a*q**(2*L)))**p)-1)*2*N for m in 'UM']
        mx=max(row); print(f.__name__,'L',L,'N',N,'max M/U on grid',round(mx,6),'at u',us[row.index(mx)],'limit',round(lim,6),'bound',2**(p*(L-1)),'monotone in u',all(x<=y+1e-10 for x,y in zip(row,row[1:])),'| D*(rel err in (4)) U,M:',[round(z,3) for z in e4])
us=[1e-4,1e-3,3e-3,.01,.02,.05,.1,.2,.3,.4,.5,.6,.7,.8,.9,.95,.99]
run(hap,1,2,(1,2,3,5,10,100,10**4),us)
run(hap,1,3,(1,2,3,5,10,100,10**4),us)
run(geno,2,2,(2,3,5,20,1000),us)
run(hap,1,4,(1,2,5,100),us)
