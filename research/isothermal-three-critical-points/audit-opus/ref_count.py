# Referee: exact rational Sturm counts of distinct roots r>2 over broad grids; compares with fold rule and with Z,I test.
import sympy as sp, random
from fractions import Fraction as Q
def tr(p):
    while p and p[0]==0: p=p[1:]
    return p
def rem(a,b):
    a=a[:]
    while len(a)>=len(b) and a:
        q=a[0]/b[0]
        for i in range(len(b)): a[i]-=q*b[i]
        a=a[1:]
    return tr(a)
def ev(p,x):
    v=Q(0)
    for c in p: v=v*x+c
    return v
def sturm(p,a,b):  # distinct roots in (a,b], b None=inf
    n=len(p)-1; ch=[p,tr([c*(n-i) for i,c in enumerate(p[:-1])])]
    while True:
        r=rem(ch[-2],ch[-1])
        if not r: break
        ch.append([-c for c in r])
    def V(x):
        s=[(c[0] if x is None else ev(c,x)) for c in ch]; s=[v for v in s if v!=0]
        return sum(1 for i in range(len(s)-1) if s[i]*s[i+1]<0)
    return V(a)-V(b), len(ch[-1])-1
def quart(k,s,L): return [k*s,-1-(2*k-1)*s,L*(1-k*s),L*((4*k-1)*s-4),L*(4-(4*k-2)*s)]
def Z(k,s,L):
    A,B,C,D,E=quart(k,s,L); I=12*A*E-3*B*D+C*C; J=72*A*C*E+9*B*C*D-27*A*D*D-27*B*B*E-2*C**3
    return 4*I**3-J*J
if __name__=='__main__':
    random.seed(1); from collections import Counter
    for k in (1,2):
        bad=0;cnt=Counter()
        for _ in range(12000):
            s=Q(random.randint(1,49999),10**6); L=Q(random.randint(1,26999),1000)
            c,_g=sturm(quart(k,s,L),Q(2),None); z=Z(k,s,L); e=3 if z>0 else 1
            assert z!=0; bad+=c!=e; cnt[c]+=1
        print('box k',k,cnt,'mismatch',bad)
        assert bad == 0
        cnt=Counter();ex=[]
        for _ in range(12000):
            s=Q(random.randint(50000,999999),10**6); L=Q(random.randint(1,26999),1000)
            c=sturm(quart(k,s,L),Q(2),None)[0]; cnt[c]+=1
            if c!=1: ex.append((float(s),float(L)))
        print('1/20<=s<1, L<27 k',k,cnt,ex[:6], 'min s',min(ex,default=None))
        cnt=Counter();ex=[]
        for _ in range(12000):
            s=Q(random.randint(1,999999),10**6); L=Q(random.randint(27000,2000000),1000)
            c=sturm(quart(k,s,L),Q(2),None)[0]; cnt[c]+=1
            if c==3: ex.append((float(s),float(L)))
        print('L>=27 k',k,cnt,'largest s with 3:',max(ex,default=None))
