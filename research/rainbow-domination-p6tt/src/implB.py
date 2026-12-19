#!/usr/bin/env python3
"""Implementation B (independent of tm.cpp): sparse min-plus row-vector DP in numpy.
Row state: ('C',c) coloured c, or ('U',m) uncoloured having seen colour mask m from left+inner
(kept only if at most one colour is still missing). Index = big-endian base-Q over rows 0..5.
Usage: implB.py K TMAX [mutation]
gamma(t) = min over states s of T^t[s][rho(s)], computed for orbit representatives under
(row rotation) x (colour permutations), which commute with T and rho.
Prints gamma(t) and whether the rep rows of T^t equal rep rows of T^(t-p) + const for p<=PMAX.
mutation: 0 none; 1 drop inner-vertex check; 2 drop twist (rho = id); 3 uncoloured outer may ignore right neighbour
"""
import sys, itertools, numpy as np
K=int(sys.argv[1]); TMAX=int(sys.argv[2]); MUT=int(sys.argv[3]) if len(sys.argv)>3 else 0
FULL=(1<<K)-1
rowstates=[('C',c) for c in range(1,K+1)]+[('U',m) for m in range(FULL+1) if K-1<=bin(m).count('1')<=2]
Q=len(rowstates); N=Q**6; ridx={rs:i for i,rs in enumerate(rowstates)}
def bit(c): return 0 if c==0 else 1<<(c-1)
digits=np.array(list(itertools.product(range(Q),repeat=6)),dtype=np.int16)  # N x 6, big-endian
pw=np.array([Q**(5-r) for r in range(6)],dtype=np.int64)
col_of_row=np.array([rs[1] if rs[0]=='C' else 0 for rs in rowstates])
need_of_row=np.array([ -1 if rs[0]=='C' or rs[1]==FULL else [c for c in range(1,K+1) if not rs[1]&bit(c)][0] for rs in rowstates])
if MUT==3: need_of_row[:]=-1
cols=col_of_row[digits]            # N x 6 colours
needs=need_of_row[digits]          # N x 6 needed colour or -1
C3=list(itertools.product(range(K+1),repeat=6)); NC=len(C3)
C3a=np.array(C3); cpw=np.array([(K+1)**(5-r) for r in range(6)])
colidx=cols@cpw
# G[alpha, s'] = min cost of new column (sigma', tau) producing state s' given previous colours alpha
INF=30000
G=np.full((NC,N),INF,dtype=np.int16)
# table: (alpha_r, tau_r) -> U row state index or -1
utab=np.full((K+1,K+1),-1,dtype=np.int64)
for a in range(K+1):
    for b in range(K+1):
        m=bit(a)|bit(b)
        if ('U',m) in ridx: utab[a,b]=ridx[('U',m)]
for sg in C3:
    for tau in C3:
        ok=True
        if MUT!=1:
            for r in range(6):
                if tau[r]==0 and (bit(tau[r-1])|bit(tau[(r+1)%6])|bit(sg[r]))!=FULL: ok=False;break
        if not ok: continue
        cost=sum(1 for x in sg if x)+sum(1 for x in tau if x)
        # vectorised over alpha
        sp=np.zeros(NC,dtype=np.int64); valid=np.ones(NC,dtype=bool)
        for r in range(6):
            if sg[r]: d=np.full(NC,ridx[('C',sg[r])])
            else:
                d=utab[C3a[:,r],tau[r]]; valid&=d>=0
            sp+=d*pw[r]
        a=np.nonzero(valid)[0]
        G[a,sp[a]]=np.minimum(G[a,sp[a]],cost)
# sparse T by destination: for each s', sources s with G[col(s),s']<INF and needs(s) compatible with cols(s')
src_list=[];cost_list=[];starts=[0]
bycol=[np.nonzero(colidx==a)[0] for a in range(NC)]
for sp in range(N):
    fa=np.nonzero(G[:,sp]<INF)[0]
    cand=np.concatenate([bycol[a] for a in fa]) if len(fa) else np.zeros(0,dtype=np.int64)
    nd=needs[cand]; okm=np.all((nd==-1)|(nd==cols[sp][None,:]),axis=1)
    cand=cand[okm]
    src_list.append(cand); cost_list.append(G[colidx[cand],sp]); starts.append(starts[-1]+len(cand))
    assert len(cand)>0
SRC=np.concatenate(src_list); COST=np.concatenate(cost_list).astype(np.int16); STARTS=np.array(starts[:-1])
print(f"# K={K} N={N} nnz(T)={len(SRC)} mutation={MUT}",flush=True)
# symmetries
def perm_states(rowperm=None,colperm=None):
    d=digits.copy()
    if colperm is not None:
        m=np.zeros(Q,dtype=np.int16)
        for i,rs in enumerate(rowstates):
            if rs[0]=='C': m[i]=ridx[('C',colperm[rs[1]-1])]
            else:
                mm=0
                for c in range(1,K+1):
                    if rs[1]&bit(c): mm|=bit(colperm[c-1])
                m[i]=ridx[('U',mm)]
        d=m[d]
    if rowperm is not None: d=d[:,rowperm]
    return d.astype(np.int64)@pw
rot=perm_states(rowperm=[(r+1)%6 for r in range(6)])   # rot[s] = index of state s' with s'[r]=s[r+1]
RHO=rot if MUT!=2 else np.arange(N)
gens=[rot]+[perm_states(colperm=p) for p in itertools.permutations(range(1,K+1)) if p!=tuple(range(1,K+1))]
seen=np.zeros(N,dtype=bool); reps=[]
for s in range(N):
    if seen[s]: continue
    reps.append(s); st=[s]; seen[s]=True
    while st:
        x=st.pop()
        for g in gens:
            y=g[x]
            if not seen[y]: seen[y]=True; st.append(y)
reps=np.array(reps); R=len(reps)
print(f"# orbit reps: {R}",flush=True)
# V[state, rep] = T^t[rep][state]  (transposed layout so that gathers copy whole rows)
V=np.full((N,R),INF,dtype=np.int16); V[reps,np.arange(R)]=0
base=0; hist=[]; PMAX=int(sys.argv[4]) if len(sys.argv)>4 else 24
STARTS_E=np.array(starts)
NCH=max(1,int(len(SRC)*R*2/1.5e9))
bounds=[N*i//NCH for i in range(NCH+1)]
import time; t0=time.time()
for t in range(1,TMAX+1):
    W=np.empty_like(V)
    for i in range(NCH):
        d0,d1=bounds[i],bounds[i+1]
        if d0==d1: continue
        e0,e1=STARTS_E[d0],STARTS_E[d1]
        X=V[SRC[e0:e1]]; X+=COST[e0:e1,None]
        W[d0:d1]=np.minimum.reduceat(X,STARTS_E[d0:d1]-e0,axis=0)
    W[W>=INF//2]=INF
    mn=int(W.min()); fin=W<INF; W[fin]-=mn; base+=mn; V=W
    assert int(V[fin].max())<10000
    g=int(V[RHO[reps],np.arange(R)].min())
    gam=base+g if g<INF else -1
    per=[]
    for p in range(1,min(PMAX,len(hist))+1):
        Vo,bo=hist[-p]
        if np.array_equal(Vo,V): per.append((p,base-bo))
    hist.append((V.copy(),base)); hist=hist[-PMAX:]
    print(f"t={t} gamma={gam} ninf={int((~fin).sum())} periodic={per} [{time.time()-t0:.0f}s]",flush=True)
