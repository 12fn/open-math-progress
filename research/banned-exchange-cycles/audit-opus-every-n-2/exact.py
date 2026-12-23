"""Exact test of one family: can RI-worst fail? Improvement = object i moves up in ANY set of other agents' lists (full definition).
One SAT call per object i. Also: can a core be empty. usage: exact.py z7 | star | ins N | ins2 .."""
import sys,itertools,re
from pysat.solvers import Cadical153
canon=lambda c:min(tuple(c[k:]+c[:k]) for k in range(len(c)))
def fam_rot(n,m,cs): return sorted({canon(tuple((x+r)%m if x<m else x for x in c)) for c in cs for r in range(m)})
class Fam:
    def __init__(s,n,F):
        s.n=n;s.F=[canon(tuple(c)) for c in F]; s.nx=[{c[k]:c[(k+1)%len(c)] for k in range(len(c))} for c in s.F]
        s.O=[sorted({m[v] for m in s.nx if v in m})+[v] for v in range(n)]
        s.al=[]
        def go(j,z):
            if j==len(s.F): s.al.append(tuple(z));return
            go(j+1,z)
            if all(z[v]==v for v in s.F[j]):
                y=list(z)
                for v,w in s.nx[j].items(): y[v]=w
                go(j+1,y)
        go(0,list(range(n))); s.K=s.nx+[{v:v} for v in range(n)]
    def fail(s,i,emptyonly=False):
        S=Cadical153();c=[0]
        def new(): c[0]+=1;return c[0]
        def order(v):
            d={}
            for a,b in itertools.combinations(s.O[v],2): x=new();d[a,b]=x;d[b,a]=-x
            for a,b,e in itertools.permutations(s.O[v],3): S.add_clause([-d[a,b],-d[b,e],d[a,e]])
            return d
        d0=[order(v) for v in range(s.n)]; d1=[d0[v] if v==i or i not in s.O[v] else order(v) for v in range(s.n)]
        for v in range(s.n):
            if d1[v] is d0[v]: continue
            for a,b in itertools.permutations(s.O[v],2):
                if i not in(a,b): S.add_clause([-d0[v][a,b],d1[v][a,b]])
                elif a==i: S.add_clause([-d0[v][a,b],d1[v][a,b]])
        def df(z,K): return [v for v in K if K[v]!=z[v]]
        def core(d,z):       # literal => z in core
            t=new()
            for K in s.K:
                D=df(z,K)
                if D: S.add_clause([-t]+[d[v][z[v],K[v]] for v in D])
            return t
        def blocked(d,z):    # literal => some K blocks z
            t=new();L=[]
            for K in s.K:
                D=df(z,K)
                if D:
                    u=new();L.append(u)
                    for v in D: S.add_clause([-u,d[v][K[v],z[v]]])
            S.add_clause([-t]+L); return t
        B0=[blocked(d0,z) for z in s.al]
        if emptyonly:
            for t in B0: S.add_clause([t])
            r=S.solve();S.delete();return r
        S.add_clause([core(d0,z) for z in s.al])
        val={o:new() for o in s.O[i]}; sel=[core(d1,z) for z in s.al]; S.add_clause(sel)
        for t,z in zip(sel,s.al): S.add_clause([-t,val[z[i]]])
        for a,b in itertools.combinations(val,2): S.add_clause([-val[a],-val[b]])
        for t,z in zip(B0,s.al):
            for o in val: S.add_clause([-val[o],t]+([d0[i][z[i],o]] if z[i]!=o else []))
        r=S.solve(); m=None
        if r:
            M=S.get_model();T=lambda x:M[abs(x)-1]==x
            f=lambda d,v:(lambda q:q[:q.index(v)])(sorted(s.O[v],key=lambda a:sum(T(d[v][b,a]) for b in s.O[v] if b!=a)))
            m=([f(d0,v) for v in range(s.n)],[f(d1,v) for v in range(s.n)])
        S.delete();return m
    def report(s,name):
        us={(a,b) for m in s.nx for a,b in m.items()}; tw=[p for p in us if p[0]<p[1] and p[::-1] in us]
        print(name,'n',s.n,'legal',len(s.F),'swaps',sum(len(c)==2 for c in s.F),'unusable arcs',s.n*(s.n-1)-len(us),'two-way pairs',len(tw),
          'agents without two-way partner',[v for v in range(s.n) if not any(v in p for p in tw)],'agents with all arcs usable',[v for v in range(s.n) if sum(v in p for p in us)==2*(s.n-1)],'allocations',len(s.al),flush=True)
        bad={i:r for i in range(s.n) if (r:=s.fail(i))}
        print('   RI-worst fails for objects',list(bad),'| a core can be empty:',bool(s.fail(0,True)),flush=True); return bad
D=lambda t:[tuple(map(int,w)) for w in t.split()]
Z7='012 05312 0123456 0531642 0164532'
if __name__=='__main__':
    a=sys.argv[1]
    if a=='z7': Fam(7,fam_rot(7,7,D(Z7))).report('Z7')
    if a=='star':
        w=open(sys.argv[2]).read().splitlines()[1].split('] ')[1].split()[:-1]; Fam(7,D(' '.join(w))).report('star family')
    if a=='ins2':   # as in the author's program: path inserted into the arc 3->2
        n=int(sys.argv[2]); X=tuple(range(7,n)); base=fam_rot(7,7,D(Z7)); F=set(base)
        for k in range(1,n-6):
            for P in itertools.permutations(X,k):
                for r in range(7): F.add(canon(tuple((x+r)%7 if x<7 else x for x in (0,1,6,4,5,3)+P+(2,))))
        Fam(n,sorted(F)).report('insertion into 3->2, n=%d'%n)
    if a=='ins':    # as in the text: arc 2->0
        n=int(sys.argv[2]); X=tuple(range(7,n)); base=fam_rot(7,7,D(Z7)); F=set(base)
        for k in range(1,n-6):
            for P in itertools.permutations(X,k):
                for r in range(7): F.add(canon(tuple((x+r)%7 for x in (0,1,6,4,5,3,2))+P))
        Fam(n,sorted(F)).report('insertion %d'%n)
    if a=='contr':
        print(Fam(6,[(0,1,3,4,5,2),(0,1,4,5)]).report('F')); print(Fam(5,[(0,1,3,4,2),(0,1,4)]).report('F/(4->5)'))
