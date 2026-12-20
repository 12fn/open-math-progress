#!/usr/bin/env python3
"""Check the rectangle proof directly from angles. Standard library only.
No calls to a search program. All inequalities use rational bounds.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

def require(test, why):
    if not test:
        raise ValueError(why)

def poly(t):
    return t**4+t**3-4*t**2-4*t+1

# Sign by interval evaluation at the unique root in (19/10,2).
lo,hi = F(19,10),F(2)
require(poly(lo)<0<poly(hi), 'bracket')
for _ in range(190):
    mid=(lo+hi)/2
    if poly(mid)<0: lo=mid
    else: hi=mid
L=1956295201467611275857133495739
require(F(L,10**30)<lo<hi<F(L+1,10**30),'narrow bracket')

class Q:
    def __init__(self,*terms):
        v=list(map(F,terms))+[F(0)]*max(0,4-len(terms))
        while len(v)>4:
            z=v.pop()
            for i,c in enumerate((-1,4,4,-1)):
                v[len(v)-4+i]+=z*c
        self.v=tuple(v)
    def __neg__(self): return Q(*[-x for x in self.v])
    def __add__(self,y): return Q(*(x+t for x,t in zip(self.v,co(y).v)))
    __radd__=__add__
    def __sub__(self,y): return self+(-y)
    def __rsub__(self,y): return -self+y
    def __mul__(self,y):
        out=[F(0)]*7
        for i,x in enumerate(self.v):
            for j,t in enumerate(co(y).v):
                out[i+j]+=x*t
        return Q(*out)
    __rmul__=__mul__
    def sign(self):
        if not any(self.v): return 0
        if sum(c*(lo if c>=0 else hi)**i for i,c in enumerate(self.v))>0: return 1
        if sum(c*(hi if c>=0 else lo)**i for i,c in enumerate(self.v))<0: return -1
        raise ValueError('undecided sign')
    def __eq__(self,y): return self.v==co(y).v
    def __lt__(self,y): return (self-y).sign()<0
    def __le__(self,y): return (self-y).sign()<=0
    def __gt__(self,y): return (self-y).sign()>0
    def __ge__(self,y): return (self-y).sign()>=0

def co(y): return y if isinstance(y,Q) else Q(y)

q=Q(0,1)
# twice the cosine, angles in 12° steps
cs=[Q(2),q]
for _ in range(30): cs.append(q*cs[-1]-cs[-2])
require(cs[30:]==cs[:2] and cs[5]==1,'cosines')
C=2*q+cs[3]
a,b,c=Q(-8,-11,2,3),Q(4,0,-1),Q(-7,-4,2,1)
T,r=Q(1,-6,-1,2),Q(-4,10,2,-3)
K=F(1,10)*Q(-4,7,3,-1)
D=Q(15,8,-4,-2)
require(0<T<1 and 0<r<1 and K>1 and C>0 and D>0, 'ranges')
require(T*(a-b)==b and r==1-a*T and 2*r*K==r*q+1-T,'parameters')
require(D*C==cs[2]-cs[8], 'side conversion')
require(D*K==F(1,10)*Q(-38,-11,11,3),'answer')
# Coordinates recomputed as support slack from five directions in each wall.
V=[]
for o in (1,3,5,7):
    cols=[]
    for w in (15,25,5):
        proj=[cs[(w-o-3-6*i)%30] for i in range(5)]
        col=[max(proj)-v for v in proj]
        cols.append(col)
    V.append(list(zip(*cols)))
expected=[
 [(a,1-a,0),(b,1-2*b,b),(0,1-a,a),(c,0,1-c),(1-c,0,c)],
 [(1-a,a,0),(0,1-c,c),(0,c,1-c),(1-a,0,a),(1-2*b,b,b)],
 [(c,1-c,0),(0,a,1-a),(b,b,1-2*b),(a,0,1-a),(1-c,c,0)],
 [(b,1-2*b,b),(0,1-a,a),(c,0,1-c),(1-c,0,c),(a,1-a,0)]]
for e,i in product(range(4),range(5)):
    require(sum(V[e][i])==C and all(x>=0 for x in V[e][i]), 'coordinate')
    require(V[e][i]==tuple(C*x for x in expected[e][i]), 'printed table')
for e,w in product(range(3),range(3)):
    require(any(V[e][i][w]==V[e+1][i][w]==0 for i in range(5)), 'common zero')

# Direct metric check of the same table in barycentric coordinates.
A6,B6=Q(-3,-9,0,3),Q(1,5,0,-1)
require(A6>0 and B6>0 and (2*A6+3)*(2*A6+3)==45 and
        A6*A6+3*B6*B6==36,'rotation constants')
def edge(e,i):
    return tuple(expected[e][(i+1)%5][k]-expected[e][i%5][k] for k in range(2))
require(expected[3]==expected[0][1:]+expected[0][:1], 'cyclic endpoint')
for e,i in product(range(4),range(5)):
    x,y=edge(e,i)
    u,v=edge(e,i+1)
    require(6*u==A6*x-B6*(x+2*y) and 6*v==A6*y+B6*(2*x+y), 'edge turn')
    require(x*x+x*y+y*y==D*D,'edge norm')
    if e<3:
        u,v=edge(e+1,i)
        require(x*v-y*u>0 and 2*(x*u+y*v)+x*v+y*u==D*D*(q*q-2),'sector')
        require(expected[e][i][::-1]==expected[3-e][(1-i)%5] and
                expected[e+1][i][::-1]==expected[2-e][(1-i)%5], 'reflection')

def levels(role,e,n,t):
    z=F(n,8)
    def score(v):
        x,y,h=v
        return h+t*y if role=='A' else x+(1-t)*y
    return [(1-z)*score(p)+z*score(v) for p,v in zip(V[e],V[e+1])]

def sq(n):
    z=F(n,8)
    return 1-(4-q*q)*z*(1-z)
def cap(n):
    h={0:Q(1),2:Q(F(9837,10000)),4:F(1,2)*q,5:Q(F(9796,10000)),
       6:Q(F(9837,10000)),7:Q(F(9905,10000)),8:Q(1)}[n]
    require(h>0 and 0<sq(n)<=h*h, 'chord endpoint')
    return h

def verify(data):
    rows=[s.split() for s in data.splitlines() if s.strip()]
    w,d=rows[-2:]
    require(w[0]=='W' and d[0]=='D', 'trailer')
    ends={'L':[(0,1),(T,r)],'H':[(T,r),(1,Q(F(55,100)))]}
    covered=set()
    count=ties=0
    for row in rows[:-2]:
        role,e,side,*args=row
        l,h,i,j,m=map(int,args)
        e=int(e)
        require(role in ('A','B') and side in ends and 0<=e<3 and
                0<=l<h<=8 and 0<=i<5 and 0<=j<5 and 0<=m<=100, 'domain')
        delta=cap(h)-cap(l)
        require(64*delta*delta<=(4-q*q)*(h-l)**2, 'chord slope')
        for k in range(l,h):
            key=(role,e,side,k)
            require(key not in covered,'duplicate cell')
            covered.add(key)
        for n,(t,R) in product((l,h),ends[side]):
            x=levels(role,e,n,t)
            val=(m*x[i]+(100-m)*x[j])*F(1,100)
            slack=val-C*(1+(cap(n)-K)*R if role=='A' else cap(n)*R)
            require(slack>=0,'failed corner '+str(row)+' at '+str(n))
            ties+=int(slack==0)
            count+=1
    require(covered==set(product('AB',range(3),'LH',range(8))), 'coverage')
    ea,na,eb,nb=map(int,w[1:])
    require(0<=ea<3 and 0<=eb<3 and 0<=na<=8 and 0<=nb<=8,'witness range')
    p=max(levels('A',ea,na,T))
    u=max(levels('B',eb,nb,T))
    require(p*2==C*(1+T) and u==C*r and 0<C-p<u,'contact')
    require(sq(na)*4==q*q and sq(nb)==1 and p<u*cap(na), 'witness sides/order')
    require((C-p)+u*cap(na)==u*K,'attainment')
    require((ea,na,eb,nb)==(2,4,1,0),'designated witness')
    require([i for i,x in enumerate(levels('A',ea,na,T)) if x==p]==[1,2] and
            [i for i,x in enumerate(levels('B',eb,nb,T)) if x==u]==[0,4], 'active vertices')
    require(360113611983<D*cap(na)*10**12<360113611984 and
            143837551161<D*(K-cap(na))*10**12<143837551162, 'individual lengths')
    digits,n=map(int,d[1:])
    require(n==20 and digits==50395116314516816939 and
            digits<D*K*10**n<digits+1, 'decimal')
    print(f'PASS: {len(rows)-2} rectangles, {count} corners ({ties} tight), witness, digits')

if __name__=='__main__':
    try: verify(Path(sys.argv[1] if len(sys.argv)>1 else 'certificate.txt').read_text())
    except (ValueError,IndexError,KeyError) as exc:
        sys.exit('REJECT: '+str(exc))
