"""Entry-only modulation. (i) pathwise: with the other clocks fixed, F(X)=number of entries satisfies F in unit increments and
-D_xD_yF is the indicator of an equivalence relation on the x that raise F (the matroid property); F = max number of edge-disjoint paths (networkx);
(ii) same test for an INNER bond must fail somewhere (sanity: the test can fail); (iii) J_per<=J_av and midpoint concavity from the master equation."""
import sys
if not __debug__:raise SystemExit('do not run with -O: it switches the checks off')
if len(sys.argv)>1 and __name__=='__main__':raise SystemExit('unknown argument')
import numpy as np,networkx as nx
from check_ext_core import cur,av
rng=np.random.default_rng(2)
def run(L,ev,k0=0):                      # ev: sorted (time,bond); returns count on bond k0 at the end (from empty)
    n=[0]*(L+2);n[0]=1;c=0
    for _,k in ev:
        if (k==0 or n[k]) and (k==L or not n[k+1]):
            if k:n[k]=0
            if k<L:n[k+1]=1
            c+=k==k0
    return c
def flow(L,ev):
    G=nx.DiGraph();pos=[0]*(L+1);G.add_node('s');G.add_node('t')
    for e,(_,k) in enumerate(ev):
        def cutp(i):
            G.add_edge((i,pos[i]),(i,pos[i]+1),capacity=1);pos[i]+=1;return (i,pos[i])   # new vertex on site i's line
        # vertices: tail = end of segment before the event, head = start of the next segment
        if k==0:v=cutp(1);G.add_edge('s',v,capacity=1)
        elif k==L:v=cutp(L);G.add_edge(v,'t',capacity=1)
        else:u=cutp(k);v=cutp(k+1);G.add_edge(u,v,capacity=1)
    for i in range(1,L+1):G.add_edge((i,pos[i]),(i,'end'),capacity=1);G.add_edge((i,'end'),'t',capacity=1)
    return nx.maximum_flow_value(G,'s','t')
def test(L,b,trials):
    bad=0
    for _ in range(trials):
        m=rng.integers(5,40);ot=[k for k in range(L+1) if k!=b];Z=[(rng.random(),int(rng.choice(ot)) if rng.random()<.75 else b) for _ in range(m)]
        X=[(rng.random(),b) for _ in range(6)];f=lambda S:run(L,sorted(Z+S),b);z=f([]);d=[f([x])-z for x in X];ok=set(d)<={0,1}
        C=np.array([[d[i]+d[j]-(f([X[i],X[j]])-z) if i!=j else d[i] for j in range(6)] for i in range(6)])
        ok&=bool((C>=0).all() and (C<=1).all() and np.linalg.eigvalsh(C)[0]>-1e-9)
        ok&=all(C[i,k]==1 for i in range(6) for j in range(6) for k in range(6) if C[i,j]==1 and C[j,k]==1);bad+=not ok
    return bad
fl=0
for L in (1,2,3,4,5):
    assert test(L,0,1500)==0 and test(L,L,1500)==0
    for _ in range(150):
        ev=sorted((rng.random(),int(rng.integers(L+1))) for _ in range(rng.integers(3,40)));assert flow(L,ev)==run(L,ev);fl+=1
bad=[test(3,1,1500),test(4,2,1500)];print('entry/exit: matroid property and max flow OK; inner bond failures',bad);assert min(bad)>0 and fl==750
w=-1;wi=-1;ne=ni=0
for _ in range(700):
    L=int(rng.integers(2,5));r=np.exp(rng.uniform(-3,3,L+1));K=3;t=np.exp(rng.uniform(-3,2,K));b=[0,L,int(rng.integers(1,L))]
    for q in range(3):
        V=np.exp(rng.uniform(-4,4,(2,K)));ph=[]
        for u in (V[0],V[1],V.mean(0)):
            R=np.tile(r,(K,1));R[:,b[q]]=u;ph.append(list(zip(R,t)))
        c=[cur(p) for p in ph];g=c[0]/av(ph[0])-1
        if q<2:assert c[2]>=(c[0]+c[1])/2*(1-1e-9);assert g<1e-9,'entry only or exit only';w=max(w,g);ne+=1
        else:assert np.isfinite(g);wi=max(wi,g);ni+=1
assert ne==1400 and ni==700 and wi<1e-9;print('max gain entry/exit only',w,' inner only (evidence)',wi);print('CHECK PASSED')
