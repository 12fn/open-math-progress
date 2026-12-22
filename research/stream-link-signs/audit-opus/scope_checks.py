"""Scope checks by the referee (own code; numpy for searching, Fractions for every asserted sign)."""
import numpy as np, random
from fractions import Fraction as Q
rng=np.random.default_rng(5)
def stream(n,und,d,q,links=(),k=0,T=float):
    A=[[T(0)]*n for _ in range(n)]
    def e(i,j,w): A[j][i]+=w; A[i][i]-=w
    for i,j in und: e(i,j,T(d+q)); e(j,i,T(d))
    for i,j in links: e(i,j,T(k))
    return A
def solve(A,b):
    n=len(b); M=[list(r)+[c] for r,c in zip(A,b)]
    for c in range(n):
        p=next(i for i in range(c,n) if M[i][c]!=0); M[c],M[p]=M[p],M[c]
        M[c]=[x/M[c][c] for x in M[c]]
        for i in range(n):
            if i!=c: f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[c])]
    return [r[-1] for r in M]
def exact_dM(n,und,d,q,u,links):
    L=stream(n,und,d,q,T=Q); Lu=[sum(a*b for a,b in zip(R,u)) for R in L]
    r=[-a/(x*(1-x)) for a,x in zip(Lu,u)]
    J=[[L[i][j]+(r[i]*(1-2*u[i]) if i==j else 0) for j in range(n)] for i in range(n)]
    v=solve([list(c) for c in zip(*J)],[Q(-1)]*n)
    return r,sum(u[i]*(v[j]-v[i]) for i,j in links)
P=[(0,2),(0,3),(1,3)]
# (a) the SOURCE half of bullet 2 and the top version of bullet 3, with d>q/(sqrt2-1)
def num(n,und,d,q,r):
    L=np.array(stream(n,und,d,q)); x=np.ones(n)*((d+q)/d)**4
    for _ in range(200):
        dx=np.linalg.solve(L+np.diag(r*(1-2*x)),L@x+r*x*(1-x)); x=x-dx
        if abs(dx).max()<1e-13: break
    v=np.linalg.solve((L+np.diag(r*(1-2*x))).T,-np.ones(n)); return x,v
best={}
for _ in range(40000):
    r=10**rng.uniform(-1,1,4); x,v=num(4,P,3,1,r)
    s=(x[0]-x[1])*(v[1]-v[0]); t=(v[1]-v[0])*np.sign(r[0]-r[1])
    for nm,w in (('source two-way',s),('source fast->slow',t)):
        if w<best.get(nm,(0,))[0]: best[nm]=(w,x)
for nm,(w,x) in best.items():
    u=[Q(round(float(a)*10**4),10**4) for a in x]
    lk=[(0,1),(1,0)] if 'two' in nm else None
    r,_=exact_dM(4,P,3,1,u,[])
    if lk is None: lk=[(0,1)] if r[0]>r[1] else [(1,0)]
    r,D=exact_dM(4,P,3,1,u,lk)
    print(nm,'links',lk,'u*10^4=',[int(a*10**4) for a in u],'r=',[str(a) for a in r],'M\'(0)=',D,float(D))
    assert min(r)>0 and u[0]<1 and u[1]<1 and D<0
# (b) structure 1-2-2 as in G.3 but with the extra 3-4 edge the authors mention as another leveled graph
und=[(0,1),(0,2),(1,3),(2,4),(2,3)]
def cw(A):
    """exact Collatz-Wielandt bracket from a float Perron vector"""
    w,V=np.linalg.eig(np.array(A,dtype=float)); x=np.abs(V[:,np.argmax(w.real)].real); x=[Q(float(t)) for t in x]
    y=[sum(a*b for a,b in zip(R,x))/c for R,c in zip(A,x)]; return min(y),max(y)
cnt=tot=0; ex=None
for _ in range(4000):
    r=rng.integers(1,11,5); r[2]=r[1]; d,q=rng.integers(1,11,2)
    for lk in([(3,4)],):
        i,j=lk[0]; rr=r.copy(); 
        if rr[i]<rr[j]: rr[i],rr[j]=rr[j],rr[i]
        if rr[i]==rr[j]: continue
        B=[]
        for k in(0,1):
            A=stream(5,und,int(d),int(q),lk,k,Q)
            for a in range(5): A[a][a]+=int(rr[a])
            B.append(cw(A))
        tot+=1
        if B[1][0]>B[0][1]:
            cnt+=1; ex=ex or (int(d),int(q),rr.tolist(),lk,float(B[0][0]),float(B[1][0]))
print('1-2-2 with extra 3-4 edge, r2=r3, 4->5, r4>r5 (1-based, the entries of row G.3): growth certified to rise in',cnt,'of',tot,'integer samples; first (0-based)',ex)
# (c) how often the 2-2 path violates the predictions in the authors' own sampling box
N=20000; c=np.zeros(2,int); g=np.zeros(1,int); c2=0
for _ in range(N):
    d,q=rng.uniform(0,10,2); r=rng.uniform(0,10,4)
    x,v=num(4,P,d,q,r)
    if not (x.min()>0 and x[2]>1 and x[3]>1): c2+=1; continue
    c[0]+= (x[2]-x[3])*(v[3]-v[2])>1e-12
    c[1]+= (v[3]-v[2])*np.sign(r[2]-r[3])<-1e-12
    r[3]=r[2]; r[:2]=np.sort(r[:2])[::-1]
    lk=(0,1)
    A=np.array(stream(4,P,d,q))+np.diag(r); w,V=np.linalg.eig(A); X=np.abs(V[:,np.argmax(w.real)].real); w,V=np.linalg.eig(A.T); Y=np.abs(V[:,np.argmax(w.real)].real)
    g+= (Y[1]>Y[0]*(1+1e-9))
print("2-2 path, r,d,q uniform on [0,10], initial signs (floating point): two-way sink link raises biomass %.1f%%, fast->slow sink link lowers it %.1f%%, 0->1 with r0>r1,r2=r3 raises growth %.1f%% (skipped %d)"%(*(100*c/N),100*g[0]/N,c2))
