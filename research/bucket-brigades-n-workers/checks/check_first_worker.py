"""Exact checks for Theorem 14 (only worker 1 out of order): v_2 <= ... <= v_n and v_1(v_1-v_2) < v_2(v_n-v_{n-1}).
Workers are moved event by event from the model rules (check_model.py). Everything is exact."""
import sys, random
if not __debug__: sys.exit('run without -O')
from fractions import Fraction as F
from check_model import nxt, one_item, schur
def cond(v): return v[0]*(v[0]-v[1])<v[1]*(v[-1]-v[-2])
def rand(n,want):
    while True:
        M=random.choice([12,40,200]); rest=sorted(random.randint(1,M) for _ in range(n-1))
        if n>3 and random.random()<.5: rest=sorted([rest[0]]+[random.choice([rest[0],rest[-2]]) for _ in range(n-3)]+[rest[-1]])
        v=(random.randint(1,M),)+tuple(rest)
        if v[0]>v[1] and cond(v)==want: return v
def identities(v,K=30):
    """returns True if worker 1 was blocked at least once"""
    n=len(v); r=[F(a,v[-1]) for a in v]; d=r[0]-r[1]; Ts=1/sum(r); c={i:r[i]-r[i-1] for i in range(2,n)}   # c_i = r_{i+1}-r_i
    assert all(q>=0 for q in c.values()) and sum(c.values())==1-r[1]
    x=(F(0),)+tuple(sorted(F(random.randint(0,30),30) for _ in range(n-1))); T=[]; s=[]; w=[]; e=[]; k0=K+n
    for k in range(k0):
        t=1-x[-1]; y=one_item(v,x)[1]
        assert all(y[i]==x[i]+r[i]*t for i in range(1,n))              # only worker 1 can be blocked
        T.append(t); s.append(x[0]+r[0]*t-y[0]); w.append(y[1]-y[0]); assert s[-1]>=0 and w[-1]>=0 and s[-1]*w[-1]==0
        x=nxt(v,x)[1]
    e=[t-Ts for t in T]
    for k in range(1,K+1):
        l=r[0]*T[k-1]-d*T[k]; assert w[k]==l+s[k]-s[k-1]               # (11)
        assert w[k]**2==w[k]*l-w[k]*s[k-1]<=w[k]*l                      # (13)
        assert T[k+n-1]==sum(c[i]*T[k-1+i] for i in c)+w[k]             # (12)
        W=w[k]-r[1]*Ts; E=e[k+n-1]; assert l-r[1]*Ts==r[0]*e[k-1]-d*e[k]
        assert E**2==sum(c[i]*e[k-1+i]**2 for i in c)+W**2/r[1]-sum(c[i]*(e[k-1+i]-E)**2 for i in c)-r[1]*(W/r[1]-E)**2
    return any(s)
if __name__=='__main__':
    random.seed(14); blocked=ties=0; N=1500
    for q in range(N):
        v=rand(3+q%6,True); assert schur(v); blocked+=identities(v); ties+=any(v[i]==v[i+1] for i in range(1,len(v)-1))
    assert blocked>300 and ties>300
    print('Theorem 14:',N,'random lines, n = 3..8 (',ties,'with ties,',blocked,'with worker 1 blocked): (11), (12), (13), the square identity and the root test hold exactly')
    bad=sum(not schur(rand(3+q%6,False)) for q in range(N)); assert 300<bad<N-100
    print('condition reversed:',bad,'of',N,'lines fail the root test, so the test can tell the difference; the others pass it: the condition is not necessary for the root test')
    v=(8,1,38,38,40); assert schur(v) and not cond(v) and (v[0]*(v[0]-v[1]),v[1]*(v[-1]-v[-2]))==(56,2); print(v,'passes the root test but not the condition: 56 against 2')
