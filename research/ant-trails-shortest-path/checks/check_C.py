"""(C.1)-(C.3) of proof.md: at random states of random digraphs (cycles allowed) the exact time derivative of V along the slow equations obeys
the lower bound. usage: check_C.py seed runs   (20*runs states)"""
import sys, numpy as np, networkx as nx
if not __debug__: sys.exit("do not run with -O")
rng=np.random.default_rng(int(sys.argv[1])); runs=int(sys.argv[2]); L=np.log
def graph(cyc):
    while True:
        n=int(rng.integers(4,8)); V=range(n); G=nx.DiGraph(); G.add_nodes_from(V)
        for u in V[:-1]:
            for v in V[1:]:
                if (u<v and rng.random()<.6 and (u,v)!=(0,n-1)) or (cyc and u>v>0 and rng.random()<.3): G.add_edge(u,v)
        keep=(nx.descendants(G,0)|{0})&(nx.ancestors(G,n-1)|{n-1}) if n-1 in G else set()
        if n-1 not in keep or len(keep)<4: continue
        G=nx.convert_node_labels_to_integers(G.subgraph(sorted(keep)),ordering='sorted'); n=len(G)
        m=np.ones(n); m[1:-1]=rng.uniform(.3,.97,n-2)
        P=list(nx.all_simple_paths(G,0,n-1)); mu=np.array([np.prod(m[q]) for q in P]); o=np.argsort(-mu)
        if len(mu)>1 and mu[o[1]]<.9*mu[o[0]]: return G,n,m,P[o[0]],mu[o[0]]
class S:   # steady values and G_j for the best path
    def __init__(s,m,q,mu,f,b):
        s.k=k=len(q)-1; s.o=f+b*mu; s.i=b+f*mu; s.m=[m[x] for x in q]
        X=[f/(b*mu)]
        for j in range(1,k): X.append(X[-1]*s.m[j]**2)
        s.ph=[x/(1+x) for x in X]; s.be=[None]+[1/(1+x) for x in X]       # beta*_j=1-phi*_{j-1}
        s.r=[None]+[s.ph[j]/(s.m[j]*s.ph[j-1]) for j in range(1,k)]
    def g(s,j,r):
        m=s.m[j]
        if r>=s.r[j]: return 1/s.be[j]-(1/s.be[j]-1/s.be[j+1])/(1-m/r)
        return -1/s.ph[j]+(1/s.ph[j]-1/s.ph[j-1])/(1-m*r)
    def G(s,j,r):  # exact integral of g d log r from r*;  int dy/(1-m e^-y)=log(e^y-m), int dy/(1-m e^y)=y-log(1-m e^y)
        m=s.m[j]; A=lambda r:L(r)/s.be[j]-(1/s.be[j]-1/s.be[j+1])*L(r-m)
        B=lambda r:-L(r)/s.ph[j]+(1/s.ph[j]-1/s.ph[j-1])*(L(r)-L(1-m*r))
        return A(r)-A(s.r[j]) if r>=s.r[j] else B(r)-B(s.r[j])
def look(E,eu,ev,n,p,F,B):
    o=np.bincount(eu,p,n); i=np.bincount(ev,p,n)
    ph=F/np.where(o>0,o,1); be=B/np.where(i>0,i,1)
    Ph=np.bincount(ev,ph[eu]*p,n)/np.where(i>0,i,1); Ps=np.bincount(eu,be[ev]*p,n)/np.where(o>0,o,1)
    return o,i,ph,be,Ph,Ps
mn=1e9
for r in range(runs*20):
    G,n,m,q,mu=graph(True); f,b=10**rng.uniform(-1,1,2); st=S(m,q,mu,f,b); k=st.k
    E=list(G.edges); eu=np.array([e[0] for e in E]); ev=np.array([e[1] for e in E]); p=10**rng.uniform(-3,3,len(E))
    o=np.bincount(eu,p,n); i=np.bincount(ev,p,n); A=np.zeros((n,n)); C=np.zeros((n,n))
    for e in range(len(E)):
        if ev[e]!=n-1: A[ev[e],eu[e]]+=m[ev[e]]*p[e]/o[eu[e]]
        if eu[e]!=0: C[eu[e],ev[e]]+=m[eu[e]]*p[e]/i[ev[e]]
    F=np.linalg.solve(np.eye(n)-A,np.eye(n)[0]*f); B=np.linalg.solve(np.eye(n)-C,np.eye(n)[n-1]*b); F[n-1]=0;B[0]=0
    o,i,ph,be,Ph,Ps=look(E,eu,ev,n,p,F,B)
    dl=lambda e:ph[eu[e]]+be[ev[e]]-1
    pe=[E.index((q[j-1],q[j])) for j in range(1,k+1)]; dp=np.array([p[e]*dl(e) for e in range(len(E))])
    do=np.bincount(eu,dp,n)/np.where(o>0,o,1); di=np.bincount(ev,dp,n)/np.where(i>0,i,1)
    dV=dl(pe[0])/st.be[1]+dl(pe[-1])/st.ph[k-1]
    for j in range(1,k):
        x=q[j]; dV+=(dl(pe[j-1])-di[x])/st.ph[j-1]+(dl(pe[j])-do[x])/st.be[j+1]-st.g(j,i[x]/o[x])*(di[x]-do[x])
    dV-=do[0]*o[0]/(b*mu)+di[n-1]*i[n-1]/(f*mu)
    arrs=sum(be[v]*p[e] for e,(u,v) in enumerate(E) if u==0); arrd=sum(ph[u]*p[e] for e,(u,v) in enumerate(E) if v==n-1)
    rhs=(b*mu-arrs)/(b*mu)+(f*mu-arrd)/(f*mu); assert rhs>-1e-9; mn=min(mn,(dV-rhs)/(1+abs(dV))); assert dV>=rhs-1e-7*(1+abs(dV)),(dV,rhs)
print("C: states",runs*20,"smallest relative margin %.1e"%mn); assert mn>-1e-9; print("ALL OK")
