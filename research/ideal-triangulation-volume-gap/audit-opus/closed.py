"""All connected closed oriented gluings of n<=N tetrahedra with edge degrees
5,7,6,...,6 (no manifold or hyperbolicity condition), generated WITHOUT
reference to the 5-edge; then (1) minimum possible deficit over all angle
assignments with every edge sum 2*pi, (2) trace test: each one must be reached
by the authors' generators in local.py."""
import sys; N=int(sys.argv[1]); sys.argv=sys.argv[:1]
from starsearch import *
import pickle
def canon_all(G):
    best=None
    n=len(G)
    for t in range(n):
        for q in EVEN:
            lab=[(t,q)]; idx={t:0}; code=[]; i=0
            while i<len(lab):
                s,q0=lab[i]
                for f in range(4):
                    x=G[s][q0[f]]
                    if x is None: code.append((-1,)); continue
                    u,p=x
                    if u not in idx:
                        idx[u]=len(lab); r=[p[v] for v in q0]; r[2],r[3]=r[3],r[2]; lab.append((u,tuple(r)))
                    r=lab[idx[u]][1]
                    code.append((idx[u],)+tuple(r.index(p[v]) for v in q0))
                i+=1
            code=tuple(code)
            if best is None or code<best: best=code
    return best
def ok(E,final=False):
    if E is None: return False
    five=seven=0
    for occ,o,_ in E:
        d=len(occ)
        if o:
            if d>7: return False
            seven+= d==7
        elif d==5: five+=1
        elif d==7: seven+=1
        elif d!=6: return False
    return five<=1 and seven<=1 and (not final or five==seven==1)
def closed(N):
    stack=[((None,)*4,)]; seen=set(); out=[]
    while stack:
        G=stack.pop(); E=edges(G)
        if not ok(E): continue
        k=canon_all(G)
        if k in seen: continue
        seen.add(k)
        op=[z for z in E if z[1]]
        if not op:
            if ok(E,True): out.append(G)
            continue
        occ,_,ends=max(op,key=lambda z:len(z[0])); t,f=ends[0]
        for H in attachments(G,t,f):
            if len(H)<=N: stack.append(H)
    return out,len(seen)
if __name__=='__main__':
    t0=time.time(); out,k=closed(N)
    from collections import Counter
    print('N',N,'states',k,'closed',Counter(map(len,out)),round(time.time()-t0),flush=True)
    pickle.dump(out,open(f'closed{N}.pkl','wb'))
