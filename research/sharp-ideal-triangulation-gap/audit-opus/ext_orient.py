# author's verifier logic at a higher target, with my survivors allowed as closed leaves
import io,sys,json; sys.path.insert(0,'.'); sys.setrecursionlimit(10000)
import bounds,check,propose; import topology as top
from bounds import U
bounds.TARGET=check.TARGET=propose.TARGET=U*int(sys.argv[1])//10**6
G=json.load(open('surv.json')); ex=set()
for g in G:
    T=[(u,tuple(p)) for u,p in g]; fv=[e for a,b in check.parts(T) if len(a)==5 and not b for e in a]; ex.add(check.normal(T,fv))
class M(propose.Make):
    def finish(self,G):
        if all(z is not None for z in G):
            A=[a for a,b in check.parts(G) if 0 in a][0]
            k=check.normal(G,A)
            if k in ex: self.hit=getattr(self,'hit',set())|{k}; self.stats['known']+=1; return
        return super().finish(G)
p=M(io.StringIO()); p.start(); print(sys.argv[1],p.stats,'distinct known survivors hit',len(p.hit),'weakest',p.weak/U)
