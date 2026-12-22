"""Referee's independent enumeration for the 0.078 theorem. No import from the
authors' code.  Differences: (a) facets of the initial tetrahedra are never
matched up front, every gluing is decided lazily when an edge path needs it;
(b) states are de-duplicated by a canonical form anchored at the 5-edge;
(c) bounds come from my own dual optimiser (any multiplier gives a valid bound),
final multipliers are rounded and logged for a separate interval check."""
import sys, math, json, time
from itertools import permutations, combinations, product
import numpy as np
from scipy.optimize import minimize
THR=float(sys.argv[1]) if len(sys.argv)>1 and __name__=="__main__" else 0.078
MARGIN=1e-7
par=lambda p: sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))&1
P4=list(permutations(range(4))); EVEN=[p for p in P4 if not par(p)]; ODD=[p for p in P4 if par(p)]
inv=lambda p: tuple(p.index(i) for i in range(4))
OPP=[(0,1),(0,2),(0,3)]
slot={frozenset(e):k for k,e in enumerate(OPP)}
slot.update({frozenset({0,1,2,3}-set(e)):k for k,e in enumerate(OPP)})
EDG=[frozenset(e) for e in combinations(range(4),2)]
ODDTO={(f,g):[p for p in ODD if p[f]==g] for f in range(4) for g in range(4)}
# ---------- complexes: tuple of tuples G[t][f]=None or (t',p)
def glue(G,t,f,u,p):
    H=[list(r) for r in G]
    while len(H)<=u: H.append([None]*4)
    g=p[f]
    assert (t,f)!=(u,g) and H[t][f] is None and H[u][g] is None
    H[t][f]=(u,p); H[u][g]=(t,inv(p)); return tuple(map(tuple,H))
def walk(G,t,a,b,c):
    """from occurrence (t,ab) leave through facet opposite c; return list of
    further occurrences, and the free facet reached or None if closed."""
    out=[]; t0,a0,b0,c0=t,a,b,c
    while True:
        x=G[t][c]
        if x is None: return out,(t,c)
        u,p=x; a,b,arr=p[a],p[b],p[c]; t=u; c=6-a-b-arr
        if (t,a,b,c)==(t0,a0,b0,c0): return out,None
        if t==t0 and {a,b}=={a0,b0}: return None,None      # edge reversed
        out.append((t,frozenset((a,b))))
def edges(G):
    """list of (occurrence list, open?, end facets); None if a reversed edge"""
    seen=set(); res=[]
    for t in range(len(G)):
        for e in EDG:
            if (t,e) in seen: continue
            a,b=sorted(e); c,d=[x for x in range(4) if x not in e]
            o,end=walk(G,t,a,b,c)
            if o is None: return None
            occ=[(t,e)]+o
            ends=[]
            if end is not None:
                o2,end2=walk(G,t,a,b,d); assert end2 is not None
                occ+=o2; ends=[end,end2]
            assert len(set(occ))==len(occ)
            seen.update(occ); res.append((occ,bool(ends),ends))
    return res
def canon(G,five,marks):
    best=None
    for (t,e) in five:
        for a,b in (tuple(e),tuple(e)[::-1]):
            c,d=[x for x in range(4) if x not in e]
            q=(a,b,c,d)
            if par(q): q=(a,b,d,c)
            # label new vertex i of new tet 0 = old vertex q[i]
            lab=[(t,q)]; idx={t:0}; code=[]
            i=0
            while i<len(lab):
                s,q=lab[i]
                code.append(tuple(slot_e for slot_e in range(6) if (s,frozenset((q[EL[slot_e][0]],q[EL[slot_e][1]]))) in marks))
                for f in range(4):
                    x=G[s][q[f]]
                    if x is None: code.append(-1); continue
                    u,p=x
                    if u not in idx:
                        idx[u]=len(lab); r=[p[v] for v in q]; r[2],r[3]=r[3],r[2]; lab.append((u,tuple(r)))
                    r=lab[idx[u]][1]
                    code.append((idx[u],)+tuple(r.index(p[v]) for v in q))
                i+=1
            code=tuple(map(lambda z: z if isinstance(z,tuple) else (z,),code))
            if best is None or code<best: best=code
    return best
EL=list(combinations(range(4),2))
# ---------- volume side
from scipy.special import zeta
BERN=[zeta(2*k)/(k*(2*k+1)) for k in range(1,60)]
def Lob(t):
    t=t%math.pi
    if t>math.pi/2: return -Lob(math.pi-t)
    if t<=1e-300: return 0.
    x=t/math.pi; s=0; y=1
    for b in BERN:
        y*=x*x; z=b*y; s+=z
        if z<1e-18: break
    return t*(1-math.log(2*t)+s)
V3=3*Lob(math.pi/3)
def Kval(w):
    """sup over ideal shapes of vol + <w, angle-pi/3> - v3, and its angles"""
    m=max(w); s=[math.exp(x-m) for x in w]
    i=s.index(max(s)); j,k=(i+1)%3,(i+2)%3
    if s[i]>=s[j]+s[k]:
        a=[0.]*3; a[i]=math.pi
    else:
        a=[0.]*3
        for i in range(3):
            y,z=s[i-1],s[i-2]; a[i]=math.acos(max(-1,min(1,(y*y+z*z-s[i]**2)/(2*y*z))))
    return sum(map(Lob,a))+sum(x*(y-math.pi/3) for x,y in zip(w,a))-V3, a
def capout(q):
    if q<=0: return 0.
    return max(Kval([-q*x for x in r])[0]/sum(r) for r in product(range(3),repeat=3) if sum(r))
def dual(cols,degs,n,remain):
    """cols: list of edge occurrence lists (closed ones; col 0 = 5-edge; col 1 = marks of 7-edge)."""
    A=np.zeros((n*3,len(cols)))
    for k,o in enumerate(cols):
        for t,e in o: A[3*t+slot[e],k]+=1
    rhs=np.array([(6-d)*math.pi/3 for d in degs])
    A=A.reshape(n,3,len(cols))
    act=[i for i in range(n) if A[i].any()]
    def f(y):
        val=float(rhs@y); g=rhs.copy()
        for i in act:
            k,a=Kval(list(A[i]@y)); val-=k; g-=A[i].T@(np.array(a)-math.pi/3)
        if remain:
            q=-y[1]
            if q>0:
                k,a=Kval([-2*q,0,0]); val-=remain*k/2; g[1]-=remain*(-1)*-1*(a[0]-math.pi/3)*1.0
        return -val,-g
    best=None
    y0=np.zeros(len(cols)); y0[0]=.12; y0[1]=-.06
    r=minimize(f,y0,jac=True,method='BFGS',options={'maxiter':200,'gtol':1e-6})
    y=np.round(r.x,5)
    if remain and y[1]>0: y[1]=0
    val=-f(y)[0]
    if remain and y[1]<0:
        # rigorous-in-exact-arithmetic outside charge
        val+=remain*(Kval([2*y[1],0,0])[0]/2-capout(-y[1]))
    return val,y
# ---------- search
def stars():
    """all closed 5-circuits, one representative per isomorphism class"""
    out={}; raw=0
    def rec(seq,G):
        nonlocal raw
        t,(a,b,l,r)=seq[-1]            # leave through facet opposite l
        opts=[seq[0]] if len(seq)==5 else [(u,q) for u in range(len(G)) for q in EVEN if (u,frozenset(q[:2])) not in {(s,frozenset(z[:2])) for s,z in seq}]+[(len(G),(0,1,2,3))]
        for u,q in opts:
            # a->q0,b->q1,r->q2,l->q3
            p=[0]*4
            for x,y in zip((a,b,r,l),q): p[x]=y
            p=tuple(p); assert par(p)
            if u<len(G):
                if G[t][l] is not None:
                    if G[t][l]!=(u,p): continue
                    H=G
                else:
                    if (t,l)==(u,q[3]) or G[u][q[3]] is not None: continue
                    H=glue(G,t,l,u,p)
            else:
                if G[t][l] is not None: continue
                H=glue(G,t,l,u,p)
            if len(seq)==5:
                raw+=1
                out.setdefault(canon(H,[(s,frozenset(z[:2])) for s,z in seq],frozenset()),(H,[(s,frozenset(z[:2])) for s,z in seq]))
            else: rec(seq+[(u,q)],H)
    rec([(0,(0,1,2,3))],((None,)*4,))
    return raw,out
def attachments(G,t,f):
    n=len(G)
    p0=ODDTO[f,0][0]
    yield glue(G,t,f,n,p0)
    for u in range(n):
        for g in range(4):
            if G[u][g] is None and (u,g)!=(t,f):
                for p in ODDTO[f,g]: yield glue(G,t,f,u,p)
stats=dict(raw=0,iso=0,seeds=0,markcases=0,A=0,B=0,seven=0,C=0,leaf=0,maxt=0,full=0)
cert=[]; weakest=[9.]
def bound(cols,degs,n,remain,kind):
    v,y=dual(cols,degs,n,remain)
    ok=v>THR+MARGIN
    if ok:
        weakest[0]=min(weakest[0],v)
        cert.append((n,remain,[[ [t,sorted(e)] for t,e in o] for o in cols],[int(round(z*1e5)) for z in y]))
    return ok
def main():
    raw,S=stars(); stats['raw']=raw; stats['iso']=len(S)
    print('raw stars',raw,'iso classes',len(S),{n:sum(len(H)==n for H,_ in S.values()) for n in range(1,6)},flush=True)
    seen7=set(); level=[]
    for H,five in S.values():
        n0=len(H)
        if n0==5: continue
        E=edges(H)
        if E is None: continue
        F=set(five); rest=[x for x in E if set(x[0])!=F]; assert len(rest)==len(E)-1
        opt=[]; good=True
        for occ,op,_ in rest:
            c=[]
            if (op and len(occ)<=6) or (not op and len(occ)==6): c.append(False)
            if (op and len(occ)<=7) or (not op and len(occ)==7): c.append(True)
            opt.append(c)
        stats['seeds']+=1
        for ch in product(*opt):
            L=[x for (o,_,_),m in zip(rest,ch) if m for x in o]
            if len(L)>7: continue
            closed6=[o for (o,op,_),m in zip(rest,ch) if not op and not m]
            stats['markcases']+=1
            if bound([five,L]+closed6,[5,7]+[6]*len(closed6),n0,7-len(L),'A'): continue
            stats['A']+=1
            assert L
            level.append((H,five,frozenset(L),n0))
    print(stats,flush=True)
    # complete the 7-edge
    seen=set(); done={}
    while level:
        G,five,L,n0=level.pop()
        E=edges(G)
        if E is None: continue
        F=set(five); marked=set(); openm=[]; bad=False
        for occ,op,ends in E:
            s=set(occ)
            if s==F: continue
            if s&L:
                marked|=s
                if any(t<n0 and (t,e) not in L for t,e in occ): bad=True;break
                if op: openm.append((occ,ends))
                elif len(occ)!=7: bad=True;break
            elif len(occ)>(6 if op else 6) or (not op and len(occ)!=6): bad=True;break
        if bad or len(marked)>7 or (openm and len(marked)==7 and False): continue
        key=canon(G,five,L)
        if key in seen: continue
        seen.add(key); stats['B']+=1
        if not openm:
            assert len(marked)==7
            k2=canon(G,five,frozenset())
            done.setdefault(k2,(G,five,frozenset(marked)))
            continue
        # glue at an open end of the longest marked piece
        occ,ends=max(openm,key=lambda z:len(z[0]))
        for H in attachments(G,*ends[0]): level.append((H,five,L,n0))
    stats['seven']=len(done); print(stats,flush=True)
    seen=set(); stack=list(done.items()); t0=time.time()
    while stack:
        key,(G,five,sev)=stack.pop()
        if key in seen: continue
        seen.add(key); stats['C']+=1
        E=edges(G); F=set(five)
        if E is None: continue
        c6=[]; op=[]; bad=False
        for occ,o,ends in E:
            s=set(occ)
            if s==F or s==sev: continue
            if o:
                if len(occ)>6: bad=True;break
                op.append((occ,ends))
            elif len(occ)!=6: bad=True;break
            else: c6.append(occ)
        if bad: continue
        stats['maxt']=max(stats['maxt'],len(G))
        if bound([five,sorted(sev,key=lambda z:(z[0],sorted(z[1])))]+c6,[5,7]+[6]*len(c6),len(G),0,'C'):
            stats['leaf']+=1; continue
        if not op:
            stats['full']+=1; print('UNPROVED CLOSED',G,flush=True); continue
        if stats['C']%2000==0: print(stats,len(stack),round(time.time()-t0),flush=True)
        occ,ends=max(op,key=lambda z:len(z[0]))
        for H in attachments(G,*ends[0]):
            k=canon(H,five,frozenset())
            if k not in seen: stack.append((k,(H,five,sev)))
    print('FINISHED',stats,'weakest accepted bound',weakest[0],flush=True)
    json.dump(cert,open(f'enum-cert-{THR}.json','w'))
if __name__=='__main__': main()
