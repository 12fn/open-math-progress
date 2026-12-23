# core families on {0,1,2,3} that satisfy RI-worst + swap constraints, then test each witness pattern (excursions = single extra agents)
import sys,time,itertools
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
from ri import RI
from loc import st,norm
core=[(a,b) for a in range(4) for b in range(4) if a!=b]
def fams(sw,ban):
    f=RI(4,core)
    for c in sw: f.add([f.L(*c)])
    for c in ban: f.add([-f.L(*c)])
    out=[]
    while True:
        r=f.ok()
        if r is None: return out
        out.append(frozenset(r)); F=set(r); f.add([-(i+1) if f.cy[i] in F else i+1 for i in range(len(f.cy))])
def patterns(e):
    a,b=e; rest=[x for x in range(4) if x not in e]; P=[]
    for k in range(3):
        for o in itertools.permutations(rest,k):
            seq=[a,b,*o]
            for fl in itertools.product((0,1),repeat=len(seq)-1):
                c=[a]; nn=4
                for i,x in enumerate(seq[1:]):
                    c.append(x)
                    if fl[i]: c.append(nn); nn+=1
                P.append(tuple(c))
    return P
class Pat:
    def __init__(s,c):
        s.c=c; n=max(3,max(c))+1; s.f=RI(n,core+[(c[i-1],c[i]) for i in range(len(c))]); s.f.add([s.f.L(*c)])
        s.k=[(i+1,q) for i,q in enumerate(s.f.cy) if max(q)<4]
    def ok(s,F): return s.f.ok([v if q in F else -v for v,q in s.k]) is not None
if __name__=="__main__":
    S=eval(sys.argv[1]); B=eval(sys.argv[2]); t=time.time(); fs=fams(S,B); print('core fams',len(fs),round(time.time()-t,1),flush=True)
    es=[e for e in core if e not in S and e[::-1] not in S]
    for e in es:
        g=[]
        for F in fs:
            if any(any(q[i-1]==e[0] and q[i]==e[1] for i in range(len(q))) for q in F): g.append(F); continue
        P=[Pat(c) for c in patterns(e) if max(c)>3]; h=set(g)
        for F in fs:
            if F in h: continue
            if any(p.ok(F) for p in P): g.append(F)
        fs=g; print(e,'left',len(fs),round(time.time()-t,1),flush=True)
    for F in fs[:20]: print(st(F),'usable outside:',[e for e in es if not any(any(q[i-1]==e[0] and q[i]==e[1] for i in range(len(q))) for q in F)])
