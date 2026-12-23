"""Local search for large E among subsets of eight fixed pools of points (floating point, lower bounds only).
Usage: python3 checks/search_pools.py SEED      needs numpy; nothing on the page is proved with it."""
import numpy as np, sys, itertools, math, random
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def rots(gens):
    G=[np.eye(3)]; i=0
    while i<len(G):
        for g in gens:
            h=G[i]@g
            if not any(np.allclose(h,x) for x in G): G.append(h)
        i+=1
    return G
def R(ax,t):
    ax=np.array(ax,float);ax/=np.linalg.norm(ax);K=np.array([[0,-ax[2],ax[1]],[ax[2],0,-ax[0]],[-ax[1],ax[0],0]])
    return np.eye(3)+math.sin(t)*K+(1-math.cos(t))*K@K
p=(1+5**.5)/2
I=rots([R((0,1,p),2*math.pi/5),R((1,1,1),2*math.pi/3)]); O=rots([R((0,0,1),math.pi/2),R((1,1,1),2*math.pi/3)])
def orb(G,v):
    v=np.array(v,float);v/=np.linalg.norm(v);S=[]
    for g in G:
        w=g@v
        if not any(np.allclose(w,x) for x in S): S.append(w)
    return S
def uniq(P):
    S=[]
    for v in P:
        if not any(np.allclose(v,x) for x in S): S.append(v)
    return np.array(S)
pools={}
i12=orb(I,(0,1,p));i20=orb(I,(1,1,1));i30=orb(I,(1,0,0))
pools['ico12+20+30']=uniq(i12+i20+i30)
o=orb(O,(1,0,0))+orb(O,(1,1,1))+orb(O,(1,1,0))
pools['oct26']=uniq(o); pools['oct+cross5']=uniq(o+i12+i20+i30)
for n in (5,6,8,10,12):
    hs=[0]
    P=[]
    for h in [0,1/5**.5,-1/5**.5,.5,-.5,1/3**.5,-1/3**.5,1/2**.5,-1/2**.5,1/3,-1/3]:
        for j in range(n): P.append([math.sqrt(1-h*h)*math.cos(2*math.pi*j/n),math.sqrt(1-h*h)*math.sin(2*math.pi*j/n),h])
    P+=[[0,0,1],[0,0,-1]]
    pools['layers%d'%n]=uniq([np.array(x) for x in P])
best={}
f=[0]+[x*math.log2(x) for x in range(1,2000)]
def E(C,X):
    c={}
    for a,b in itertools.combinations(X,2): t=C[a][b]; c[t]=c.get(t,0)+1
    return sum(f[v] for v in c.values()),sorted(c.values(),reverse=True)
for name,P in pools.items():
    G=np.round(P@P.T,7); u,inv=np.unique(G,return_inverse=True); C=inv.reshape(G.shape).tolist(); N=len(P)
    for k in range(7,min(27,N)):
        for tr in range(6 if N>k else 1):
            X=rng.sample(range(N),k)
            cur=E(C,X)[0]; imp=True; 
            T=None
            # greedy steepest swap
            while imp:
                imp=False
                for i in rng.sample(range(k),k):
                    rest=X[:i]+X[i+1:]; c={}
                    for a,b in itertools.combinations(rest,2): t=C[a][b]; c[t]=c.get(t,0)+1
                    s0=sum(f[v] for v in c.values()); bv=(cur,X[i]); rs=set(rest)
                    for y in range(N):
                        if y in rs: continue
                        d={}
                        for a in rest: t=C[a][y]; d[t]=d.get(t,0)+1
                        s=s0+sum(f[c.get(t,0)+m]-f[c.get(t,0)] for t,m in d.items())
                        if s>bv[0]+1e-9: bv=(s,y)
                    if bv[1]!=X[i]: X[i]=bv[1]; cur=bv[0]; imp=True
            v=cur/(k*(k-1)/2)
            if v>best.get(k,(0,))[0]+1e-9: best[k]=(v,name,E(C,X)[1])
for k in sorted(best): print(k,round(best[k][0],4),best[k][1:],'2^E/k=%.3f'%(2**best[k][0]/k))
