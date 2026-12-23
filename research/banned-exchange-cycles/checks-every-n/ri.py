# exact RI-worst on a digraph: CEGAR over legal families on the cycles of G. violation = (profile, k raises i, worst core allotment of i falls, both cores nonempty)
import itertools,random,sys,time
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
from pysat.solvers import Glucose3, Minisat22
from loc import norm,cycles,st
class RI:
    def __init__(s,n,arcs,mode='worst'):
        s.n=n; arcs=sorted(set(arcs)); s.out=[[b for a,b in arcs if a==v] for v in range(n)]; s.inn=[[a for a,b in arcs if b==v] for v in range(n)]
        s.cy=cycles(s.out,n); s.ix={c:k+1 for k,c in enumerate(s.cy)}; s.nx=[{c[k-1]:c[k] for k in range(len(c))} for c in s.cy]
        s.sets=[frozenset(c) for c in s.cy]; s.arcs=[frozenset(x.items()) for x in s.nx]
        s.S=Glucose3(); s.S.add_clause([len(s.cy),-len(s.cy)]); s.nadd=0; s.mode=mode
    def L(s,*c): return s.ix[norm(tuple(c))]
    def add(s,cl): s.S.add_clause(cl)
    def allocs(s,F):
        F=sorted(F); out=[()]
        def go(j,cur,used):
            for q in range(j,len(F)):
                if not s.sets[F[q]]&used: out.append(cur+(F[q],)); go(q+1,cur+(F[q],),used|s.sets[F[q]])
        go(0,(),frozenset()); return out
    def viol(s,F,ik=None):
        F=sorted(F); fs=set(F); AL=s.allocs(F); n=s.n
        pairs=[(i,k) for i in range(n) for k in s.inn[i] if len(s.out[i])>=1]
        random.shuffle(pairs)
        for i,k in pairs:
            r=s.v1(i,k,F,AL)
            if r: return r
        return None
    def v1(s,i,k,F,AL):
        n=s.n; S=Minisat22(); cnt=[0]
        def new(): cnt[0]+=1; return cnt[0]
        # pref vars p[m][v][(a,b)] : a better than b ; option v = self
        P=[{},{}]
        for v in range(n):
            op=s.out[v]+[v]; d={}
            for a,b in itertools.combinations(op,2): x=new(); d[a,b]=x; d[b,a]=-x
            for a,b,c in itertools.permutations(op,3): S.add_clause([-d[a,b],-d[b,c],d[a,c]])
            P[0][v]=P[1][v]=d
        op=s.out[k]+[k]; d=P[1][k]; e={}
        for a,b in itertools.combinations(op,2):
            if i in (a,b): x=new(); e[a,b]=x; e[b,a]=-x
            else: e[a,b]=d[a,b]; e[b,a]=d[b,a]
        for a,b,c in itertools.permutations(op,3): S.add_clause([-e[a,b],-e[b,c],e[a,c]])
        for b in op:
            if b!=i: S.add_clause([-e[i,b],d[i,b]])
        P[0]=dict(P[0]); P[0][k]=e   # market 0 before, market 1 after
        al=[]
        for X in AL:
            m={v:v for v in range(n)}
            for c in X: m.update(s.nx[c])
            al.append(m)
        Ks=[(c,s.nx[c]) for c in F]+[(None,{v:v}) for v in range(n)]
        nb={}
        def better(m,v,a,b):  # literal a better than b
            return P[m][v][a,b]
        def core(m,j):
            t=new()
            for c,K in Ks:
                if all(al[j][v]==K[v] for v in K): continue
                S.add_clause([-t]+[better(m,v,al[j][v],K[v]) for v in K if al[j][v]!=K[v]])
            return t
        sel=[core(1,j) for j in range(len(AL))]; S.add_clause(sel)
        wit=[core(0,j) for j in range(len(AL))]; S.add_clause(wit)
        bl=[]
        for j in range(len(AL)):
            t=new(); ls=[]
            for c,K in Ks:
                df=[v for v in K if al[j][v]!=K[v]]
                if not df: continue
                u=new(); ls.append(u)
                for v in df: S.add_clause([-u,better(0,v,K[v],al[j][v])])
            S.add_clause([-t]+ls); bl.append((t,ls))
        for x in range(len(AL)):
            for z in range(len(AL)):
                a,b=al[z][i],al[x][i]
                S.add_clause([-sel[x],bl[z][0]]+([better(0,i,a,b)] if a!=b else []))
        # exactly: sel chosen among true cores ok
        if not S.solve(): S.delete(); return None
        M=set(l for l in S.get_model() if l>0); T=lambda l:(l in M) if l>0 else (-l not in M)
        S.delete()
        pr=lambda m,v,a,b: a!=b and T(P[m][v][a,b])
        x=next(j for j in range(len(AL)) if T(sel[j])); w=next(j for j in range(len(AL)) if T(wit[j]))
        def blocks(m,K,al): return any(K[v]!=al[v] for v in K) and all(K[v]==al[v] or pr(m,v,K[v],al[v]) for v in K)
        neg=set(AL[x])|set(AL[w]); pos=set()
        def rank(m,v):
            op=s.out[v]+[v]; op=sorted(op,key=lambda a:sum(pr(m,v,b,a) for b in op)); return ''.join(map(str,op[:op.index(v)]))
        s.last=(k,i,{v:rank(0,v) for v in range(n)},k,rank(1,k),'core before',[st([s.cy[c] for c in AL[j]]) for j in range(len(AL)) if T(wit[j])],'after has',st([s.cy[c] for c in AL[x]]))
        for c in range(len(s.cy)):
            if blocks(1,s.nx[c],al[x]) or blocks(0,s.nx[c],al[w]): pos.add(c); assert c not in F
        # blockers needed
        used=set(neg)
        F0=[c for c in range(len(s.cy)) if c not in pos]
        # all allocations of cycles not in pos with Z(i)<=X(i) need a blocker or an illegal cycle
        good=[c for c in F0 if all(pr(0,v,s.nx[c][v],v) for v in s.cy[c])]  # IR in market 0
        wv=al[x][i]
        while True:
            goodl=[c for c in good if c not in pos]
            bad=None
            for Z in s.allocs(goodl):
                m={v:v for v in range(n)}
                for c in Z: m.update(s.nx[c])
                if pr(0,i,m[i],wv): continue
                if any(blocks(0,s.nx[c],m) for c in used): continue
                bad=Z;bm=m;break
            if bad is None: break
            cand=[c for c in F if blocks(0,s.nx[c],bm)]
            ill=[c for c in bad if c not in F]
            if ill: pos.add(ill[0]); continue
            assert cand; used.add(cand[0])
        return [-(c+1) for c in used]+[c+1 for c in pos]
    def ok(s,a=[],lim=None):
        while True:
            if not s.S.solve(assumptions=a): return None
            m=s.S.get_model(); F=[k for k in range(len(s.cy)) if k<len(m) and m[k]>0]
            cl=s.viol(F)
            if cl is None: return [s.cy[k] for k in F]
            assert all(-l in m for l in cl),cl
            s.S.add_clause(cl); s.nadd+=1
if __name__=="__main__":
    for n in (3,4):
        arcs=[(a,b) for a in range(n) for b in range(n) if a!=b]
        f=RI(n,arcs); t=time.time()
        if n==3:
            c=0
            while True:
                r=f.ok()
                if r is None: break
                c+=1; F={f.ix[z] for z in r}; f.S.add_clause([-(q) if q in F else q for q in range(1,len(f.cy)+1)])
            print("n=3 RI-worst families",c,"of",2**len(f.cy),time.time()-t)
        else:
            H=[c for c in f.cy if 0 not in c]
            fam={"full":range(len(f.cy)),"hub":[i for i,c in enumerate(f.cy) if 0 in c],"only swaps":[i for i,c in enumerate(f.cy) if len(c)==2],"no arc 01":[i for i,c in enumerate(f.cy) if f.nx[i].get(0)!=1],"TTC-ban(0123)":[i for i,c in enumerate(f.cy) if c!=(0,1,2,3)]}
            for k,F in fam.items(): print(k,f.viol(list(F)),time.time()-t)
            # every arc usable + something banned + not hub: must be UNSAT
            for a in arcs: f.add([i+1 for i in range(len(f.cy)) if f.nx[i].get(a[0])==a[1]])
            f.add([-(i+1) for i in range(len(f.cy))])
            for h in range(4): f.add([-(i+1) for i,c in enumerate(f.cy) if h in c]+[i+1 for i,c in enumerate(f.cy) if h not in c])
            print("n=4 conj:",f.ok(),"clauses",f.nadd,time.time()-t,flush=True)
