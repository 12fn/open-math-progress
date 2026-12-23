# Two-part star: own implementation of the partner matching and exact integer check of (S) for every gap; plus facts 1-3 and the sharp family.
import itertools,random,sys
def eps(p): # p[i] new position of the item with old position i (1-based)
    n=len(p)-1;pos=[0]*(n+1)
    for i in range(1,n+1):pos[p[i]]=i
    part={};hist={}
    def link(u,d):part[u]=d;part[d]=u;hist.setdefault(u,[]).append(d);hist.setdefault(d,[]).append(u)
    last={}
    for s in range(1,n+1):
        i,j=s,pos[s]            # i has old position s, j has new position s
        if i==j:continue
        ends=[];st=[]
        (st if p[i]>i else ends).append(i);(ends if p[j]>j else st).append(j)
        lost=[part.pop(e) for e in ends]
        for e,w in zip(ends,lost):last[e]=w
        for w in lost:part.pop(w,None)
        rem=[w for w in lost if w not in ends]
        up=[v for v in rem+st if p[v]>v];dn=[v for v in rem+st if p[v]<v]
        assert len(up)==len(dn)<=1
        if up:link(up[0],dn[0])
    assert not part
    g=[1]*(n+1)
    for i in range(1,n+1):
        if p[i]>i:g[i]=int(len(set(hist[i]))>1)
        elif p[i]<i:u=hist[i];g[i]=int(len(u)==1 and i<p[u[0]])
    return g,[ (2+g[i] if p[i]>i else g[i] if p[i]<i else 1) for i in range(n+1)] # 3*eps
def check(p):
    n=len(p)-1;g,e=eps(p)
    for s in range(n+1):
        for t in range(n+1):
            A=[i for i in range(1,s+1) if p[i]>t];B=[i for i in range(s+1,n+1) if p[i]<=t];k=0 if t<=s else 3
            assert sum(e[i]-k for i in A)+sum(k-e[i] for i in B)>=len(A)+len(B),(p,s,t)
c=0
for n in range(1,8):
    for q in itertools.permutations(range(1,n+1)):check((0,)+q);c+=1
R=random.Random(1)
for _ in range(3000):
    n=R.randrange(8,40);q=list(range(1,n+1))
    if R.random()<.5:R.shuffle(q)
    else:
        for _ in range(R.randrange(1,12)):q.insert(R.randrange(n),q.pop(R.randrange(n)))
    check([0]+q);c+=1
print('(S) holds at every gap for',c,'orders')
# sharp family realised as genuine star metrics: n centre points (leg eps->0) and light far points; exact two-part value and a real metric value
from fractions import Fraction as Q
from classes import KR
for n in (3,10,30):
    N=10**7;items=[('h',i) for i in range(1,n+1)];zs=[('z',s,s) for s in range(1,n)]+[('z',n,0)]
    p=[0,n]+list(range(1,n));old=sorted(items+zs,key=lambda v:(v[1],v[0]=='z'));new=sorted(items+zs,key=lambda v:((p[v[1]],0) if v[0]=='h' else (v[2],1)))
    ix={v:k for k,v in enumerate(old)};m=[N if v[0]=='h' else 1 for v in old];leg=[1 if v[0]=='h' else N*N for v in old] # D=leg+leg
    C=[[m[i]*m[j]*(leg[i]+leg[j])*(i!=j) for j in range(len(old))] for i in range(len(old))]
    k,r=KR(C,list(range(len(old))),[ix[v] for v in new]);print('star family n',n,'metric K/R',k/r,'limit',(3*n-2)/(2*n))
