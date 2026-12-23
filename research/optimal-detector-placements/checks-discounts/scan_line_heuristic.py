"""Heuristic evidence only: local search for optimal placements on lines P_D=const (or P_F=const), floats.
usage: scan_line_heuristic.py PD|PF value M..."""
import sys
from collections import Counter
from math import sqrt
from test_bounds import V
def nb(c):
    ks=sorted(c)
    for a in ks:
        for b in ks+[0]:
            if a==b and c[a]<2: continue
            for m in range(1,min(a,3)+1):
                if a-m==b: continue
                e=Counter(c); e[a]-=1
                if b: e[b]-=1
                e[a-m]+=1; e[b+m]+=1; e.pop(0,None); yield Counter({s:k for s,k in e.items() if k>0})
def climb(c,f,d):
    v=V(c,f,d)
    while True:
        w,e=max(((V(e,f,d),tuple(sorted(e.items()))) for e in nb(c)),key=lambda t:t[0])
        if w<=v+1e-12: return v,tuple(sorted(c.items()))
        v,c=w,Counter(dict(e))
def opt(M,f,d,warm):
    st=[Counter({s:M//s})+(Counter({M%s:1}) if M%s else Counter()) for s in (1,2,3,5,8) if s<=M]+[Counter(dict(w)) for w in warm]
    r=sorted({climb(c,f,d) for c in st},reverse=True); return r[0]
def lst(c): return [s for s,k in sorted(c,reverse=True) for _ in range(k)]
def inc(a,b):
    a,b=lst(a),lst(b); n=max(len(a),len(b)); a+=[0]*(n-len(a)); b+=[0]*(n-len(b)); s=0;P=N=False
    for x,y in zip(a,b): s+=x-y; P|=s>0; N|=s<0
    return P and N
if __name__=="__main__":
    kind,x=sys.argv[1],float(sys.argv[2])
    for M in map(int,sys.argv[3:]):
        seen={}; warm=[]
        grid=[x*i/48 for i in range(1,48)] if kind=="PD" else [x+(1-x)*i/40 for i in range(1,41)]
        for g in grid:
            f,d=(g,x) if kind=="PD" else (x,g)
            v,c=opt(M,f,d,warm[-1:]); warm.append(c); seen.setdefault(c,round(g,4))
        L=list(seen); p=[(seen[a],a,seen[b],b) for i,a in enumerate(L) for b in L[:i] if inc(a,b)]
        print(M,kind,x,len(L),"optima,",len(p),"incomparable pairs",p[:1],flush=True)
