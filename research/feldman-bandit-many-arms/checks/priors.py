"""Which strictly positive priors keep any two arms comparable (CONJECTURES.md, "An addition").
W(S) > 0 is the weight of "S is the set of good arms". The two tests below share nothing:
  product_type(W): is W(S) = c_|S| * product of w_j over S?
  comparable(W):   for every two arms i, k and every r > 0 taken from a list that decides the question:
                   is r W(S+i) - W(S+k) of one sign for all S without i and k?
usage: python3 priors.py"""
import sys,random
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as Q
from itertools import combinations
random.seed(4)
def product_type(W,m):
    w=[W[1<<j]/W[1] for j in range(m)]; c={}
    for S in range(1<<m):
        p=Q(1)
        for j in range(m):
            if S>>j&1: p*=w[j]
        if c.setdefault(bin(S).count('1'),W[S]/p)!=W[S]/p: return False
    return True
def one_sign(W,m,i,k,r):
    d=[r*W[S|1<<i]-W[S|1<<k] for S in range(1<<m) if not S>>i&1 and not S>>k&1]
    return all(x>=0 for x in d) or all(x<=0 for x in d)
def comparable(W,m):
    for i,k in combinations(range(m),2):
        t=sorted({W[S|1<<k]/W[S|1<<i] for S in range(1<<m) if not S>>i&1 and not S>>k&1})
        # the sign pattern changes only at the values t; test them, the gaps between them, and both ends
        for r in t+[(x+y)/2 for x,y in zip(t,t[1:])]+[t[0]/2,2*t[-1]]:
            if not one_sign(W,m,i,k,r) or not one_sign(W,m,k,i,1/r): return False
    return True
num=lambda:Q(random.randint(1,5),random.randint(1,3))
count={}
for m,rounds in ((2,300),(3,600),(4,400)):
    for t in range(rounds):
        kind=('product','spoiled','any')[t%3]
        c=[num() for _ in range(m+1)]; w=[num() for _ in range(m)]; W=[]
        for S in range(1<<m):
            x=c[bin(S).count('1')]
            for j in range(m):
                if S>>j&1: x*=w[j]
            W.append(x if kind!='any' else num())
        if kind=='spoiled': W[random.randrange(1<<m)]*=2
        a,b=product_type(W,m),comparable(W,m); assert a==b,('the two tests disagree',m,W)
        if kind=='product' or m==2: assert a,'a prior of type (P) or a pair of arms was not recognised'
        count[m,a]=count.get((m,a),0)+1
assert min(count.get(z,0) for z in ((2,True),(3,True),(3,False),(4,True),(4,False)))>=100 and (2,False) not in count,count
# Positivity is needed. Two arms, W({1}) = 0, the other three weights 1: only one set S (the empty one) is compared, so the
# arms are comparable. For (P): W({1}) = c1 p1 (1-p2) = 0 while W({2}) = c1 (1-p1) p2, W({}) = c0 (1-p1)(1-p2), W({1,2}) = c2 p1 p2 are not 0.
W=[Q(1),Q(0),Q(1),Q(1)]; assert all(one_sign(W,2,0,1,r) for r in (Q(1,9),Q(1),Q(9)))
nonzero={(c1,p1,q1,p2,q2) for c1 in (0,1) for p1 in (0,1) for q1 in (0,1) for p2 in (0,1) for q2 in (0,1) if q1 and q2 and c1 and p2 and p1}
assert all(c1*p1*q2 for c1,p1,q1,p2,q2 in nonzero),'positivity remark'
print('priors ok: number of arms, of type (P) or not, cases:',', '.join(f"{m} {'yes' if a else 'no'} {v}" for (m,a),v in sorted(count.items())))
