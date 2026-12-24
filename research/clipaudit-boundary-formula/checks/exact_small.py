"""Exact integer path counts against the floating programs. For ties (n even) and S_n=+1, S_n=-1 (n odd) the number of arrangements of the ballots with
S_t>=(p/Q) sqrt t for some t>=1 is counted in integers; programs A (dpA, dpA9; upper and lower mode) and B (progB) must enclose the quotient, tightly.
Thresholds: just below, at and just above attainable values s/sqrt t."""
import math,random,subprocess
from fractions import Fraction as Fr
from progB import riskB
from files import exe,num
def exact(n,end,p,Q):
    A=(n+end)//2; D=n-A; v={0:1}; hit=0                    # v[a]: prefixes with a ups that have not stopped
    for t in range(1,n+1):
        w={}
        for a,c in v.items():
            if a<A: w[a+1]=w.get(a+1,0)+c
            if t-1-a<D: w[a]=w.get(a,0)+c
        v={}
        for a,c in w.items():
            s=2*a-t
            if s>=0 and s*s*Q*Q>=p*p*t: hit+=c*math.comb(n-t,A-a)
            else: v[a]=c
    return Fr(hit,math.comb(n,A))
rnd=random.Random(20261223); jobs={10**6:[],10**9:[]}
for n in list(range(1,61))+[101,150,201,300,333,350]:
    for end in ((0,) if n%2==0 else (1,-1)):
        for Q in jobs:
            for _ in range(4 if n<=60 else 3):
                while True:
                    t=rnd.randint(1,n); s=rnd.randint(1,t)
                    if (s-t)%2==0 and s*s<=40*t: break
                jobs[Q].append((n,end,max(1,math.isqrt(s*s*Q*Q//t)+rnd.choice((0,1,-1000)))))
k=0
for Q,prog in ((10**6,'dpA'),(10**9,'dpA9')):
    J=jobs[Q]; R={}
    for m in 'UL':
        o=subprocess.run([exe(prog),'4','40'],input=''.join('%d %d %d %s\n'%(j+(m,)) for j in J),capture_output=True,text=True,check=True).stdout.split('\n')
        R[m]=[num(l.split()[4]) for l in o if l]; assert len(R[m])==len(J)
    for j,u,l in zip(J,R['U'],R['L']):
        n,end,p=j; e=exact(n,end,p,Q); lo,hi=map(num,map(float.hex,riskB(n,end,p,40.,Q)))
        assert Fr(l)<=e<=Fr(u) and Fr(lo)<=e<=Fr(hi),(j,float(e),l,u,lo,hi)
        assert Fr(u)-Fr(l)<=Fr(1,10**11)*e and Fr(hi)-Fr(lo)<=Fr(1,10**10)*e+Fr(1,10**280),(j,float(e),l,u,lo,hi); k+=1
print('exact counts',k,'(n from 1 to 350): inside the bounds of A and of B'); assert k==sum(map(len,jobs.values()))==774; print('ALL OK')
