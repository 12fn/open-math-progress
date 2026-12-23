"""Counterexample search by SAT (own code): variables = status of every cycle on n agents. The solver proposes a family with the wanted
properties; the engine looks for a failing pair in it, the pair is re-checked from the definitions, minimised to the statuses that matter,
and all its relabellings are added as clauses. UNSAT = no family with those properties keeps RI-worst. No rule of every-n.md is used."""
import sys,time,random
from pysat.solvers import Cadical153, Glucose4
from eng import *
class S:
    def __init__(s,n):
        s.n=n; s.AR=[(a,b) for a in range(n) for b in range(n) if a!=b]; s.cy=cyc(n,s.AR); s.ix={c:i+1 for i,c in enumerate(s.cy)}; s.G=list(itertools.permutations(range(n))); s.cl=set(); s.pairs=[]
        s.ar=[ca(c) for c in s.cy]
    def v(s,*c): return s.ix[norm(tuple(c))]
    def solver(s,extra):
        q=Glucose4(); 
        for c in s.cl: q.add_clause(c)
        for c in extra: q.add_clause(c)
        q.add_clause([1,-1]); q.add_clause([len(s.cy),-len(s.cy)]); return q
    def usable(s,arcs=None): return [[i+1 for i,a in enumerate(s.ar) if e in a] for e in (arcs or s.AR)]
    def notfull(s): return [[-(i+1) for i in range(len(s.cy))]]
    def nothub(s): return [[(-(i+1) if h in c else i+1) for i,c in enumerate(s.cy)] for h in range(s.n)]
    def learn(s,F,r):
        i,b,a=r; n=s.n; fs=set(F); U={(x,y) for x in range(n) for y in a[x]}|{(x,y) for x in range(n) for y in b[x]}; al=cyc(n,U)
        X=[c for c in al if c in fs]; Y=[c for c in al if c not in fs]; pr=[i]
        for m in (b,a):
            for l in m: pr+=[len(l),*l]
        k1=(I*max(1,len(X)))(); k2=(I*max(1,len(Y)))(); assert L.minimise(n,(I*len(pr))(*pr),flat(X),len(X),flat(Y),len(Y),k1,k2)
        X=[c for c,k in zip(X,k1) if k]; Y=[c for c,k in zip(Y,k2) if k]; s.pairs.append((r,X,Y)); new=set()
        for g in s.G: new.add(tuple(sorted([-s.v(*[g[u] for u in c]) for c in X]+[s.v(*[g[u] for u in c]) for c in Y])))
        new-=s.cl; s.cl|=new; return new
    def search(s,extra,lim=600,verb=False):
        q=s.solver(extra); t=time.time(); it=0
        while True:
            if not q.solve(): q.delete(); return 'none exists',it
            if time.time()-t>lim: q.delete(); return 'time out',it
            m=q.get_model(); F=[c for c,x in zip(s.cy,m) if x>0]; it+=1
            r=None
            for k in (200,3000,60000):
                r=rnd(s.n,F,k)
                if r: break
            if not r: q.delete(); return F,it
            check(s.n,F,r); new=s.learn(F,r)
            for c in new: q.add_clause(c)
            if verb and it%50==0: print(it,len(s.cl),round(time.time()-t),flush=True)
def connected(s): return [[s.v(a,b) for a in X for b in range(s.n) if b not in X] for r in range(1,s.n//2+1) for X in itertools.combinations(range(s.n),r)]
if __name__=='__main__':
    n=int(sys.argv[1]); lim=float(sys.argv[2]); s=S(n); base=s.usable()+s.notfull()+s.nothub(); t=time.time()
    sw=lambda a,b:[s.v(a,b)]
    tests=[('Theorem 20: connected, square 0123, usable, not full',s.usable()+s.notfull()+connected(s)+[sw(0,1),sw(1,2),sw(2,3),sw(3,0)]),
      ('Theorem 9: agent 0 has all swaps',base+[sw(0,x) for x in range(1,n)]),
      ('Theorem 5: every arc in a legal cycle of length <=4',s.notfull()+s.nothub()+[[i for i in c if len(s.cy[i-1])<=4] for c in s.usable()]),
      ('Theorem 7: all legal cycles pass 0, usable, not hub',s.usable()+s.nothub()+[[-(i+1)] for i,c in enumerate(s.cy) if 0 not in c]),
      ('Prop 16: usable, connected, 012 full, not full',s.usable()+s.notfull()+connected(s)+[sw(0,1),sw(1,2),sw(0,2),[s.v(0,1,2)],[s.v(0,2,1)]]),
      ('Conjecture 1',base)]
    for nm,ex in tests:
        r=s.search(ex,lim); print('n=%d'%n,nm,'->',r,'pairs',len(s.pairs),'clauses',len(s.cl),round(time.time()-t),flush=True)
    import pickle; pickle.dump(s.cl,open(D+'/cl%d.pkl'%n,'wb'))
