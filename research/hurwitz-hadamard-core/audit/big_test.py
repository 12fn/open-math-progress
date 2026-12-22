"""Exact int64 tests: every stable quintic of the census box and many random ones, against all 2011 0/1 TN masks and 3000 integer TN multipliers."""
import itertools, numpy as np, random
from core_test import hurwitz,lead,stable,TN,det
rng=np.random.default_rng(17);random.seed(17)
masks=[]
for bits in range(1<<16):
    M=np.array([[bits>>(4*i+j)&1 for j in range(4)] for i in range(4)])
    m2=[M[i,j]*M[k,l]>=M[i,l]*M[k,j] for i,k in itertools.combinations(range(4),2) for j,l in itertools.combinations(range(4),2)]
    if all(m2): masks.append(M)
masks=np.array([M for M in masks if TN(M.tolist())],dtype=np.int64)
B=[]
while len(B)<3000:
    M=np.eye(4,dtype=np.int64)
    for _ in range(rng.integers(3,9)):
        E=np.eye(4,dtype=np.int64)
        for i in range(3):
            v=rng.choice([0,0,1,1,2,4]); 
            if _%2:E[i,i+1]=v
            else:E[i+1,i]=v
        if rng.random()<.2:E[rng.integers(4),:]*=0+ (rng.random()<.5)
        M=M@E
    if 0<M.max()<=60:B.append(M)
B=np.array(B);assert all(TN(M.tolist()) for M in B[:300])
def allmin(M): # M: batch,4,4 -> bool all minors >=0
    ok=(M>=0).all((1,2));m2={}
    P=list(itertools.combinations(range(4),2))
    for r in P:
        for c in P: m2[r,c]=M[:,r[0],c[0]]*M[:,r[1],c[1]]-M[:,r[0],c[1]]*M[:,r[1],c[0]];ok&=m2[r,c]>=0
    m3={}
    for r in itertools.combinations(range(4),3):
        for c in itertools.combinations(range(4),3):
            v=sum((-1)**k*M[:,r[0],c[k]]*m2[r[1:],tuple(x for x in c if x!=c[k])] for k in range(3));m3[r,c]=v;ok&=v>=0
    d=sum((-1)**k*M[:,0,k]*m3[(1,2,3),tuple(x for x in range(4) if x!=k)] for k in range(4));return ok&(d>=0)
def incore(T,rand=True): return allmin(T*masks).all() and (not rand or allmin(T*B).all())
box=[];
for co in itertools.product(range(1,9),repeat=5):
    if co[0]*co[1]>co[2] and stable([1,*co]):box.append(co)
rnd=[]
def pm(u,v): return np.convolve(u,v).astype(int).tolist()
while len(rnd)<3000:
    q=pm(pm([1,random.randint(1,12)],[1,random.randint(1,9),random.randint(1,20)]),[1,random.randint(1,9),random.randint(1,20)])
    rnd.append(tuple(q[1:]))
near=[] # integer coeffs within 3% of equality
while len(near)<1500:
    a,b,c,d=[random.randint(1,60) for _ in range(4)]
    if a*b<=c:continue
    e0=(c*d-a*a*d*d/(a*b-c))/b
    e=round(e0)+random.choice([-1,0,1])
    if e>=1 and stable([1,a,b,c,d,e]):near.append((a,b,c,d,e))
for nm,L in (("box",box),("random products",rnd),("near boundary",near)):
    t={}
    for co in L:
        a,b,c,d,e=co;T=np.array(lead(hurwitz([1,*co]),4),dtype=np.int64)
        k=((a*b-c)*(c*d-b*e)>=a*a*d*d,bool(incore(T)));t[k]=t.get(k,0)+1
    print(nm,"(predicted, tested):",t)
# order-3 criterion via leading triple
def tn3(M): return TN(M.tolist())
bad=0
for co in rnd[:400]+near[:200]:
    a,b,c,d,e=co;T=np.array(lead(hurwitz([1,*co]),3));p=(a*b-c)*c>=a*a*d
    t=all(TN((T*m[:3,:3]).tolist()) for m in list(masks[::10])+[np.array([[1,1,0,0],[1]*4,[1]*4,[1]*4])]+list(B[:40]));bad+=p!=t
print("order-3 criterion disagreements",bad)
# degree 4 full matrix; higher degree
bad=n=0
while n<500:
    q=np.convolve([1,random.randint(1,9),random.randint(1,20)],[1,random.randint(1,9),random.randint(1,20)]).tolist();n+=1
    bad+=not incore(np.array(hurwitz(q),dtype=np.int64))
print("degree-4 full matrices failing:",bad,"of",n)
from fractions import Fraction as F
q=[F(x) for x in (1,1,5,4,5,2)]
for deg in range(6,10):
    q2=q
    ep=F(1,1000)
    for _ in range(deg-5): q2=[ (q2+[0])[i]+ep*([0]+q2)[i] for i in range(len(q2)+1)]
    T=lead(hurwitz(q2),3);print("deg",deg,"stable",stable(q2),"3x3 V1 det",float(det([[T[0][0],T[0][1],0],T[1],T[2]])))
