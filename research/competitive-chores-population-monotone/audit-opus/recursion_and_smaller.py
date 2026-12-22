"""(a) general recursion vs exact enumeration of bins with my equilibrium solver, nonuniform p.
(b) law = birthday tail; mean = 2Q(n)-1.  (c) search for a smaller obstruction (4 agents total)."""
from solver import *
from math import comb,factorial
import random
random.seed(11)
def rec(n,p):
    D={(0,0):F(1)}
    for k in range(1,n+1):
        E={}
        for (s,j),v in D.items():
            for h in range(n-s+1):
                key=(s+h,j+(s+h==k)); E[key]=E.get(key,0)+v*comb(n-s,h)*p[k-1]**h
        D=E
    return {2*j-1:v for (s,j),v in D.items() if s==n and v}
for n in (1,2,3,4,5):
    for trial in range(3):
        w=[random.randint(0,5) for _ in range(n)]; w[0]+=1; p=[F(x,sum(w)) for x in w]
        if trial==0: p=[F(1,n)]*n
        law={}
        for bins in product(range(n),repeat=n):
            pr=F(1)
            for b in bins: pr*=p[b]
            if pr==0: continue
            # a generic representative; the count must depend only on bins, tested with 2 draws
            cs=set()
            for _ in range(2 if n<5 else 1):
                U=[(b+F(random.randint(1,10**6-1),10**6))/n for b in bins]
                cs.add(len(equilibria([(u,1-u) for u in U])))
            assert len(cs)==1; c=cs.pop(); law[c]=law.get(c,0)+pr
        assert law==rec(n,p),(n,p,law,rec(n,p))
        if trial==0: assert law=={2*j-1:F(factorial(n)*j,factorial(n-j)*n**(j+1)) for j in range(1,n+1)}
print('recursion and uniform law agree exactly with equilibrium enumeration, n=1..5')
for n in range(1,60):
    P=[F(factorial(n)*j,factorial(n-j)*n**(j+1)) for j in range(1,n+1)]
    assert sum(P)==1 and P[0]==F(1,n)
    tail=[F(factorial(n),factorial(n-j)*n**j) for j in range(1,n+1)]
    assert all(sum(P[j-1:])==tail[j-1] for j in range(1,n+1))
    assert sum((2*j-1)*P[j-1] for j in range(1,n+1))==2*sum(tail)-1
print('sums, birthday tail P(J>=j)=n!/((n-j)! n^j), E[M]=2Q(n)-1: exact, n=1..59')
# non-uniform: P(M>1) is not 1-1/n in general
print('n=2, P(U<1/2)=1/4 ->',rec(2,[F(1,4),F(3,4)]))
# (c)
def prof(rs,m):
    n=len(m); th=sorted(n*rs[i]/(1+rs[i]) for i in m)
    ps={t for t in set(th)|{F(k) for k in range(1,n)} if sum(x<t for x in th)<=t<=sum(x<=t for x in th)}
    return [{i:min(rs[i]/t,1/(n-t)) for i in m} for t in sorted(ps)]
def feasible(rs):
    N=range(len(rs)); full=tuple(N)
    # a consistent selection exists iff backtracking over subsets succeeds
    subs=[c for k in range(len(rs),0,-1) for c in combinations(N,k)]
    dom={c:prof(rs,c) for c in subs}; asg={}
    def go(i):
        if i==len(subs): return True
        c=subs[i]
        for v in dom[c]:
            if all(all(asg[d][x]<=v[x] for x in c) for d in asg if len(d)==len(c)+1 and set(c)<set(d)):
                asg[c]=v
                if go(i+1): return True
                del asg[c]
        return False
    return go(0)
R=[F(1,6),F(1,5),F(2,3),F(5,2),F(6)]
print('author matrix feasible:',feasible(R),' its 4-agent submatrices:',[feasible([R[i] for i in c]) for c in combinations(range(5),4)])
for n,T in((3,20000),(4,20000)):
    bad=None
    for _ in range(T):
        U=sorted(F(x,97) for x in random.sample(range(1,97),n))
        if not feasible([u/(1-u) for u in U]): bad=[str(u/(1-u)) for u in U];break
    print(n,'agents random obstruction:',bad)
