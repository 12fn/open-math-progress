"""Rules X, T', R, N+, SC, P*, Lambda, E, Prop 10: own encoding. Local test: hypothesis true + conclusion false + any status of the
other cycles in the union => a failing pair of markets inside the union (checked from the definitions)."""
import random,sys,time,collections
from eng import *
def nx(c): return {c[i-1]:c[i] for i in range(len(c))}
def segs(C,D):
    c,d=nx(C),nx(D); com=[v for v in C if v in d]; pc={b:a for a,b in c.items()}; pd={b:a for a,b in d.items()}
    S=[]
    for v in com:
        if pc[v]!=pd[v]:
            s=[v]
            while c[s[-1]]==d[s[-1]]: s.append(c[s[-1]])
            S.append(tuple(s))
    o=lambda X:[s for v in X for s in S if s[0]==v]
    return o(C),o(D)
def hyb(C,D,s,t):
    c,d=nx(C),nx(D); p=[s[-1]]; u=c[s[-1]]
    while u!=t[-1]: p.append(u); u=c[u]
    p.append(u); u=d[u]
    while u!=s[-1]: p.append(u); u=d[u]
    assert len(set(p))==len(p); return norm(tuple(p))
def rules(C,D):
    a,b=segs(C,D); k=len(a); out=[]
    if k==2 and min(len(s) for s in a)==1: out+= [('X',[hyb(C,D,a[0],a[1])]),('X',[hyb(C,D,a[1],a[0])])]
    if k in(3,4):
        i=b.index(a[0]); rb=b[i:]+b[:i]
        if [a[0]]+a[:0:-1]==rb:
            for r in range(k):
                s=a[r:]+a[:r]
                if k==3 and (len(s[0])==1 or len(s[2])==1): out.append(("T'",[hyb(C,D,s[0],s[1]),hyb(C,D,s[1],s[2])]))
                if k==4 and min(map(len,s))==1: out.append(('R',[hyb(C,D,s[0],s[1]),hyb(C,D,s[2],s[3])]))
    c,d=nx(C),nx(D); al=None
    com=[v for v in C if v in d]; pc={y:x for x,y in c.items()}; pd={y:x for x,y in d.items()}
    U=ca(C)|ca(D)
    for i in com:
        if c[i]!=d[i] and pc[i]!=pd[i]:
            for p in com:
                if p!=i and c[p]!=d[p]:
                    al=al or cyc(8,U); out.append(('N+',[K for K in al if K!=D and nx(K).get(p)!=c[p]]))
    for x,y in c.items():
        if d.get(y)==x and len(C)>2 and len(D)>2:
            out.append(('SC',cyc(8,(ca(C)-{(x,y)})|(ca(D)-{(y,x)}))))
    return out
def fill(al,P,ban,m):
    fr=[c for c in al if c not in P and c not in ban]
    if 2**len(fr)<=m: return [set(P)|{c for c,s in zip(fr,z) if s} for z in itertools.product((0,1),repeat=len(fr))]
    return [set(P),set(P)|set(fr)]+[set(P)|{c for c in fr if random.random()<q} for q in [random.choice((.2,.5,.8)) for _ in range(m-2)]]
if __name__=='__main__':
    random.seed(int(sys.argv[2])); mode=sys.argv[1]; T=float(sys.argv[3]); t0=time.time(); cnt=collections.Counter(); badc=collections.Counter()
    def run(name,n,F,arcs):
        r=refute(n,F,arcs); cnt[name,n]+=1
        if r is None or r==-1: badc[name,n,'NO FAILURE' if r is None else 'undecided']+=1; print(name,n,sorted(F),'arcs',sorted(arcs),r,flush=True) if badc[name,n,'NO FAILURE' if r is None else 'undecided']<4 else None
    def pairs(ns):
        if ns<=5:
            L=[(tuple(range(k)),B) for k in range(2,ns+1) for B in cyc(ns,itertools.permutations(range(ns),2)) if set(B)&set(range(k)) and B!=tuple(range(k))]; random.shuffle(L); yield from L
        while ns>5 or mode=='loop':
            k=random.randint(2,ns); m=random.randint(2,ns); B=norm(tuple(random.sample(range(ns),m)))
            if B!=tuple(range(k)) and set(B)&set(range(k)): yield tuple(range(k)),B
    ns=int(sys.argv[4])
    if mode=='two':
        for C,Dd in pairs(ns):
            if time.time()-t0>T: break
            arcs=ca(C)|ca(Dd); al=cyc(ns,arcs)
            for C1,D1 in ((C,Dd),(Dd,C)):
                R=rules(C1,D1)
                if ns>5: R=random.sample(R,min(len(R),4))
                for nm,co in R:
                    if C1 in co or D1 in co: cnt['trivial '+nm,ns]+=1; continue
                    for F in fill(al,{C,Dd},co,8 if ns<=5 else 3): run(nm,ns,F,arcs)
        else: print('all pairs done')
    if mode=='p':   # ns = |W|, p = ns
        p=ns
        for A0,B0 in pairs(ns):
            if time.time()-t0>T: break
            U=ca(A0)|ca(B0); al=cyc(ns,U)
            for A,B in ((A0,B0),(B0,A0)):
                a,b=nx(A),nx(B)
                xy=[(x,y) for x in A if x not in B for y in B if y not in A]
                for x,y in (xy if ns<5 else random.sample(xy,min(2,len(xy)))):   # P*
                    arcs=U|{(p,x),(x,p),(p,y),(y,p)}; alp=cyc(ns+1,arcs); ban={c for c in al if x not in c and y not in c}|{c for c in alp if len(c)>2 and nx(c).get(p)==x and nx(c).get(y)==p}
                    for F in fill(alp,{A,B,norm((x,p)),norm((y,p))},ban,4): run('P*',ns+1,F,arcs)
                full=U|{(p,w) for w in range(ns)}|{(w,p) for w in range(ns)}
                full={e for e in full if p not in e or (set(e)-{p})<=set(A)|set(B)}; alp=cyc(ns+1,full); sw={norm((w,p)) for w in set(A)|set(B)}; xi={c for c in alp if p in c and len(c)>2}
                if set(A)-set(B) and set(A)&set(B):   # Lambda: H=A, F=B
                    ban={c for c in al if set(c)<set(A)}
                    if B not in ban:
                        for F in fill(alp,{A,B}|sw,xi|ban,3): run('Lambda',ns+1,F,full)
                if set(B)<set(A):  # Lemma E: E=A, H=B
                    dv=[z for z in B if a[z]!=b[z]]
                    if len(dv)!=1:
                        for f in [z for z in A if z not in B]:
                            ban={c for c in al if set(c)<set(B) or (f in c and c!=A)}
                            for F in fill(alp,{A,B}|sw,xi|ban,3): run('E',ns+1,F,full)
                for v in set(A)&set(B):  # Prop 10
                    if a[b_ if False else next(q for q in A if a[q]==v)]==v:
                        x=next(q for q in A if a[q]==v); y=a[v]; z=next(q for q in B if b[q]==v)
                        if b[v]==x and y!=x and z!=x:
                            ban={c for c in al if nx(c).get(v)==y and nx(c).get(z)==v}
                            for F in fill(alp,{A,B}|sw,xi|ban,4): run('Prop10',ns+1,F,full)
        else: print('all pairs done')
    print(mode,ns,dict(cnt),'BAD',dict(badc),round(time.time()-t0))
