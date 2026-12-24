"""Construct a periodic block. Block column 0 has an even outer label."""
from math import gcd,prod

def match(rows):
    n=len(rows)
    to=[-1]*n
    def aug(i):
        for j in rows[i]:
            if to[j]<0:
                to[j]=i
                return True
        for j in rows[i]:
            if j not in seen:
                seen.add(j)
                if aug(to[j]):
                    to[j]=i
                    return True
        return False
    for i in sorted(range(n),key=lambda i:len(rows[i])):
        seen=set()
        if not aug(i):return
    return sorted(range(n),key=to.__getitem__)

def tracks(E,i,s):
    N=len(E)
    k=1 if i%2 else s
    return [(E[j%N],j//N) for j in (i-k,i,i+k)]

def valid(o,T):
    # No conflicts for small primes. Both end cuts meet smooth prefix labels.
    if any(gcd(o,e,105)>1 for e,d in T):return False
    if any(d for e,d in T) and gcd(o,105)>1:return False
    for a in (o,o+420):
        for e,d in T:
            if d==0 and (gcd(a,e)>1 or gcd(a,e+420)>1):return False
    return True

def block(s):
    E=sorted(range(2,421,2),key=lambda x: (x%3==0,x%5==0,x%7==0))
    E=E[20:]+E[:20]
    O=list(range(1,421,2))
    rows=[[j for j,o in enumerate(O) if valid(o,tracks(E,i,s))] for i in range(210)]
    while True:
        J=match(rows)
        if not J:return
        F=[O[j] for j in J]
        errs=testsmall(E,F,s,10)
        if not errs:return E,F
        for i in sorted(set(x[0] for x in errs)):rows[i].remove(J[i])

def testsmall(E,O,s,H):
    fail=[]
    for i,o in enumerate(O):
        T=tracks(E,i,s)
        for r in sorted(set([0,o,420,420+o]+[e+z for e,d in T for z in [0,420]])):
            a=[o+420*(j+(r+420-o)//420) for j in range(H)]
            b=[prod(e+420*(j+d+(r+420-e)//420) for e,d in T if j+d>=0) for j in range(H)]
            # Omit missing neighbor at left, add ghost at right for every size
            to=[]
            for j in range(H):
                if gcd(a[j],b[j])==1:to.append(j);continue
                for k,l in enumerate(to):
                    if gcd(a[j],b[k])==gcd(a[l],b[j])==1:
                        to[k]=j;to.append(l);break
                else:
                    u=match([[v for v in range(j+1) if gcd(x,b[v])==1] for x in a[:j+1]])
                    if u is None:
                        fail.append((i,r,j+1));break
                    to=sorted(range(j+1),key=u.__getitem__)
    return fail
