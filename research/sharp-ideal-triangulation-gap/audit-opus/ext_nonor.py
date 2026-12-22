"""Second search for the all-face-map class at 0.0869, using a different engine.
Roots: own brute generator of five-sector neighbourhoods with any face maps.
Engine: the authors' Proof class (exact interval bounds, their facet rule) with all 24 face maps allowed.
Run inside a scratch copy of the author folder; surv17.json holds the referee's survivor."""
import io, json, sys
from itertools import permutations, combinations, product
sys.path.insert(0,'.'); sys.setrecursionlimit(20000)
import bounds, check, propose
S4=list(permutations(range(4)))
def stars():
    """Frames (tet; A,B,L,R). Frame i leaves by face ABR (opposite L), frame i+1 enters by ABL (opposite R)."""
    def glue(G,x,y):                      # x=(t,p), y=(u,q): A->A, B->B, R->L, L->R
        (t,p),(u,q)=x,y; m=dict(zip((p[0],p[1],p[3],p[2]),(q[0],q[1],q[2],q[3]))); f,g=(t,p[2]),(u,q[3])
        if f==g: return None
        m=tuple(m[i] for i in range(4)); inv=tuple(m.index(i) for i in range(4))
        if G.get(f,(u,m))!=(u,m) or G.get(g,(t,inv))!=(t,inv): return None
        H=dict(G); H[f]=(u,m); H[g]=(t,inv); return H
    def go(fr,G,n):
        if len(fr)==5:
            H=glue(G,fr[-1],fr[0])
            if H is not None: yield n,H
            return
        used={(t,frozenset(p[:2])) for t,p in fr}
        for y in [(n,(0,1,2,3))]+[(t,p) for t in range(n) for p in S4 if (t,frozenset(p[:2])) not in used]:
            H=glue(G,fr[-1],y)
            if H is not None: yield from go(fr+[y],H,max(n,y[0]+1))
    yield from go([(0,(0,1,2,3))],{},1)
check.ODD=list(S4)
check.PAIRS={(p,f):[(e,check.image(p,e)) for e,ab in enumerate(check.EDGES) if f not in ab] for p in S4 for f in range(4)}
t=int(sys.argv[1]); bounds.TARGET=check.TARGET=propose.TARGET=bounds.U*t//10**6
ex=set()
for g in json.load(open('surv17.json')):
    T=[(u,tuple(p)) for u,p in g]; ex.add(check.normal(T,[e for a,b in check.parts(T) if len(a)==5 for e in a]))
def reverses(G):
    """True if some closed edge circuit returns with its ends exchanged (not a legal ideal triangulation)."""
    for t in range(len(G)//4):
        for a,b in check.EDGES:
            f=min(set(range(4))-{a,b}); u,x,y=t,a,b
            while True:
                z=G[4*u+f]
                if z is None: break
                g=z[1][f]; u,x,y=z[0],z[1][x],z[1][y]; f=6-x-y-g
                if u==t and {x,y}=={a,b}:
                    if x!=a: return True
                    break
    return False
class M(propose.Make):
    hit=set()
    def start(self):
        for n,H in stars():
            self.stats['raw']+=1; G=[H.get((i//4,i%4)) for i in range(4*n)]
            (A,b),*other=check.parts(G)
            if len(A)!=5 or b: raise SystemExit('central')
            key=check.normal(G,A)
            if key in self.stars: continue
            self.stars.add(key); self.stats['stars']+=1
            for deg in product(*[[d for d in (6,7) if (len(a)<=d if b else len(a)==d)] for a,b in other]):
                L=[i for (a,b),d in zip(other,deg) if d==7 for i in a]
                if len(L)>7: continue
                self.stats['mark']+=1
                C=[A,L]+[a for (a,b),d in zip(other,deg) if d==6 and not b]
                if self.ask(n,C) is None: self.stats['early']+=1
                elif L: self.seven(G,6*n,set(L))
                else:
                    self.stats['empty']+=1
                    if not any(f==g for f,g in [b for a,b in other if b and len(a)==6]): raise SystemExit('unmarked case')
    def finish(self,G):
        if reverses(G):
            self.stats['reversed edge']+=1
            if None not in G: json.dump(G,open('reversed.json','w'))
            return
        if all(z is not None for z in G):
            k=check.normal(G,[a for a,b in check.parts(G) if 0 in a][0])
            if k in ex: self.hit.add(k); self.stats['known']+=1; return
        return super().finish(G)
if __name__=='__main__':
    p=M(io.StringIO()); p.start(); print(t,dict(p.stats),'known survivors hit',len(p.hit),'weakest',p.weak/bounds.U)
