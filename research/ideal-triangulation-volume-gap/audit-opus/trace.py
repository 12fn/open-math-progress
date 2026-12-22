"""Coverage test of the authors' generators.  For each closed gluing M with
degrees 5,7,6..6 whose 5-edge has a repeated tetrahedron, follow the branch of
local.py / gapcheck.py that describes M through every stage, demanding that a
child describing M is always emitted and never rejected (support tests are
ignored, i.e. treated as failed).  Also: if a support WOULD close a node on the
branch, the true minimum deficit of M must exceed 0.078."""
import sys, pickle, math
sys.path.insert(0,'..')
import local as A
from topology import require
import numpy as np
from collections import Counter
def par(p): return sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))&1
def embed(m,U,M,t,q):
    """map tet i -> (tet of M, tuple q: vertex v of i -> q[v]); None if U does not describe M"""
    phi={0:(t,q)}; todo=list(U)
    while todo:
        rest=[]; prog=False
        for pr in todo:
            (i,p),(j,r)=pr
            if i not in phi: (i,p),(j,r)=(j,r),(i,p)
            if i not in phi: rest.append(pr); continue
            prog=True
            ti,qi=phi[i]; x=M[ti][qi[p[3]]]
            tj,g=x
            im={r[k]:g[qi[p[k]]] for k in range(4)}
            im=tuple(im[v] for v in range(4))
            if j in phi:
                if phi[j]!=(tj,im): return None
            else:
                if tj in [z[0] for z in phi.values()]: return None
                phi[j]=(tj,im)
        if not prog and rest: raise RuntimeError('disconnected')
        todo=rest
    return phi
STARS=list(A.stars())
cnt=Counter()
def follow(M,base,five,seven):
    t,q=base
    S=[(n,T) for n,T in STARS if embed(n,T,M,t,q)]
    assert len(S)==1,('star',len(S))
    n,T=S[0]; phi=embed(n,T,M,t,q)
    if n==5: cnt['five distinct']+=1; return
    pull=lambda phi,cls:{(i,tuple(sorted(v for v in range(4) if x[1][v] in e))) for i,x in phi.items() for (s,e) in cls if s==x[0]}
    L=pull(phi,seven); assert pull(phi,five)==next(A.pieces(n,T))[0]
    As=[l for _,l in A.assignments(n,T,True) if l==L]; assert len(As)==1,('marks',len(As))
    # internal facet pairs of M among initial tetrahedra
    back={x[0]:i for i,x in phi.items()}
    def internal(P):
        fr=A.free(n,P)
        return all(M[phi[i][0]][phi[i][1][f]][0] not in back for i,f in fr)
    B=[P for P in A.boundary(n,T,L) if embed(n,P,M,t,q) and internal(P)]
    assert len(B)==1,('boundary',len(B))
    if len(L)<2: cnt['few marks']+=1; return
    P=B[0]
    # does complete() reach a closed 7-circuit describing M?  replicate loop, following M only
    m,U=n,P; orig=A.attach
    def filt(n_,m_,U_,S_):
        got=0
        for a,b in orig(n_,m_,U_,S_):
            if embed(a,b,M,t,q): got+=1; yield a,b
        assert got>=1,'attach'
        cnt['attach']+=1
    A.attach=filt
    try:
        R=list(A.complete(n,P,L)); assert len(R)>=1,'complete'
        for m,U,mk in R:
            assert mk==pull(embed(m,U,M,t,q),seven)
        m,U,mk=R[0]
        while True:
            ch=[]
            for x,c in A.pieces(m,U):
                if c: assert len(x)==6 or (0,(0,1)) in x or x&L,'closed reject'
                else: assert len(x)<=6,'open reject'; ch.append(x)
            if not ch: break
            K=list(filt(n,m,U,max(ch,key=len))); m,U=K[0]
        assert m==len(M),(m,len(M))
        cnt['full trace']+=1
    finally: A.attach=orig
def classes(M):
    import starsearch as S
    E=S.edges(M); f=[o for o,_,_ in E if len(o)==5]; s=[o for o,_,_ in E if len(o)==7]
    assert len(f)==1 and len(s)==1; return f[0],s[0],[o for o,_,_ in E if len(o)==6]
def mindef(M):
    import starsearch as S
    f,s,six=classes(M)
    # raise precision of 'attained': maximise dual with all closed edges
    v,y=S.dual([f,s]+six,[5,7]+[6]*len(six),len(M),0)
    return v
if __name__=='__main__':
    import starsearch as SS
    best=9; few=[]
    for fn in sys.argv[1:]:
        for M in pickle.load(open(fn,'rb')):
            f,s,_=classes(M); cnt['M']+=1
            for (t,e) in f:
                for a,b in (tuple(e),tuple(e)[::-1]):
                    c,d=[x for x in range(4) if x not in e]
                    q=(a,b,c,d) if not par((a,b,c,d)) else (a,b,d,c)
                    follow(M,(t,q),f,s)
            v=mindef(M); few.append((v,len(M),len({t for t,_ in f})))
    few.sort(); print(dict(cnt)); print('smallest minimum deficits (deficit,n,distinct tets at 5-edge):',few[:8])
