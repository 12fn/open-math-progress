# Referee's exact 0/1 programs (HiGHS); every returned colouring is re-checked from the definition.
import json,numpy as np
from collections import Counter
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import lil_matrix
def edges(F):
    E={};inc=Counter()
    for f in F:
        for a,b in zip(f,f[1:]+f[:1]):
            e=(min(a,b),max(a,b)); E.setdefault(e,len(E)); inc[e]+=1
    assert all(v==2 for v in inc.values()); return E
def pos(f,E): return [E[min(a,b),max(a,b)] for a,b in zip(f,f[1:]+f[:1])]
def cyc(i,j,n): d=abs(i-j)%n; return min(d,n-d)
def run(F,mode,minv=False):
    """mode: 'orig','repl','blank'(all-blue triangle allowed),'swap'(patterns may be colour-swapped per face)
       'any2': minimise faces with two nonadjacent reds (1..2 reds each); 'free': minimise faces violating the rule with any red count>=1 ; 'free0' any count"""
    E=edges(F); ne=len(E); nf=len(F); rows=[];lo=[];hi=[]; nv=ne+nf
    def add(c,l,h): rows.append(c);lo.append(l);hi.append(h)
    for i,f in enumerate(F):
        p=pos(f,E); n=len(f); v=ne+i; one=[(e,1) for e in p]
        if mode=='swap':
            # v=1: complement pattern; use reds or blues
            # v=0: 1<=sum<=2 & pairs; v=1: 1<=n-sum<=2 & pairs of blues
            add(one+[(v,-(n))],1-n,2); add(one,1,n-1); add(one+[(v,-n)],-2,2) 
            # v=1 -> sum>=n-2 : sum - n v >= -2
            for a in range(n):
                for b in range(a):
                    if cyc(a,b,n)>1:
                        add([(p[a],1),(p[b],1),(v,-1)],-9,1); add([(p[a],-1),(p[b],-1),(v,1)],-9,0) # v=1: not both blue: xa+xb>=1 => -xa-xb+v<=0
            continue
        free=mode.startswith('free')
        l=0 if (mode=='blank' and n==3) or mode=='free0' else 1
        if free: add(one+[(v,-n)],-n,2)
        else: add(one,l,2)
        if free: add(one,l,n) if mode=='free0' else add(one,1,n)
        if mode=='free0': add(one+[(v,1)],1,n+1)
        for a in range(n):
            for b in range(a):
                d=cyc(a,b,n)
                want=2 if (mode=='repl' and n in(8,10)) else 1
                if d!=want: add([(p[a],1),(p[b],1),(v,-1)],-9,1)
    A=lil_matrix((len(rows),nv))
    for r,c in enumerate(rows):
        for k,x in c: A[r,k]+=x
    ub=np.ones(nv); c=np.zeros(nv)
    if minv: c[ne:]=1
    elif mode!='swap': ub[ne:]=0
    r=milp(c,constraints=LinearConstraint(A.tocsr(),lo,hi),integrality=np.ones(nv),bounds=Bounds(np.zeros(nv),ub))
    if r.status==2: return None
    assert r.status==0,r.message
    x=np.round(r.x).astype(int); assert abs(x-r.x).max()<1e-5
    bad=0
    for f in F:
        p=[k for k,e in enumerate(pos(f,E)) if x[e]]; n=len(f)
        def good(p,w=1): return len(p)==1 or (len(p)==2 and cyc(p[0],p[1],n)==w)
        w=2 if mode=='repl' and n in(8,10) else 1
        g=good(p,w) or (mode=='blank' and n==3 and not p) or (mode=='swap' and good([k for k in range(n) if k not in p]))
        bad+=not g
    if minv: assert bad==round(r.fun),(bad,r.fun)
    else: assert bad==0
    return bad if minv else True
if __name__=='__main__':
    S=json.load(open('mysolids.json')); T=Counter(); exc=[]
    for s in S:
        F=s['faces']; o=run(F,'orig'); r=run(F,'repl'); b=run(F,'blank'); w=run(F,'swap')
        T[s['kind'],'n']+=1; T[s['kind'],'orig']+=bool(o); T[s['kind'],'repl']+=bool(r); T[s['kind'],'blank']+=bool(b); T[s['kind'],'swap']+=bool(w)
        if not o: exc.append(s); print('EXCEPTION',s['kind'],s['name'],dict(Counter(map(len,F))),'min faces with nonadjacent pair (1-2 reds):',run(F,'any2',True),'min violators, >=1 red any number:',run(F,'free',True),'any number incl 0:',run(F,'free0',True),'blank',b,'swap',w)
        elif not(r and b and w): print('note',s['kind'],s['name'],r,b,w)
    print(dict(T))
    fam=[]
    def prismF(n): return [list(range(n)),list(range(n,2*n))]+[[k,(k+1)%n,n+(k+1)%n,n+k] for k in range(n)]
    def antiF(n): return [list(range(n)),list(range(n,2*n))]+[[k,(k+1)%n,n+k] for k in range(n)]+[[n+k,n+(k+1)%n,(k+1)%n] for k in range(n)]
    print('families n=3..40 orig',all(run(prismF(n),'orig') and run(antiF(n),'orig') for n in range(3,41)),'repl',all(run(prismF(n),'repl') and run(antiF(n),'repl') for n in range(3,41)))
    # the hand rule for the families, checked directly
    def rule(F,red,w=1):
        for f in F:
            n=len(f); p=[i for i,(a,b) in enumerate(zip(f,f[1:]+f[:1])) if frozenset((a,b)) in red]
            if not(len(p)==1 or len(p)==2 and cyc(*p,n)==w): return False
        return True
    for n in range(3,200):
        top=lambda k:frozenset((k,(k+1)%n)); bot=lambda k:frozenset((n+k,n+(k+1)%n)); post=lambda k:frozenset((k%n,n+k%n))
        red={top(0),bot(1)} if n%2==0 else {top(0),top(1),bot(2)}
        st=2 if n%2==0 else 3
        red|={post(k+1) for k in range(st,n,2)}; assert rule(prismF(n),red)
        # belt triangles T_{2k}=(k,k+1,n+k), T_{2k+1}=(n+k,n+k+1,k+1)
        red={top(0),bot(0)}|{frozenset((k,n+k)) if 0 else frozenset((n+k,(k+1)%n)) for k in range(1,n)}; assert rule(antiF(n),red)
    print('hand family rules ok to n=199')
