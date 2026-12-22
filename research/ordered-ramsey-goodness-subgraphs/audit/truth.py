# all connected ordered graphs: goodness at n by z3, against the claimed characterisation
import itertools,sys,time
from z3 import *
def conn(k,E):
    seen={0};st=[0];ad=[[] for _ in range(k)]
    for a,b in E: ad[a].append(b);ad[b].append(a)
    while st:
        x=st.pop()
        for y in ad[x]:
            if y not in seen: seen.add(y);st.append(y)
    return len(seen)==k
def pieces(k,E):
    cuts=[0]+[v for v in range(1,k-1) if not any(a<v<b for a,b in E)]+[k-1]
    return [(b-a+1,frozenset((x-a,y-a) for x,y in E if a<=x and y<=b)) for a,b in zip(cuts,cuts[1:])]
def star(k,E): return E==frozenset((0,i) for i in range(1,k)) or E==frozenset((i,k-1) for i in range(k-1))
def ds(k,E):
    for a in range(1,k-2):
        l=a;r=a+1
        if E==frozenset([(l,r)]+[(i,r) for i in range(a)]+[(l,j) for j in range(r+1,k)]): return True
    return False
def predict(k,E,n):
    if k==1 or n<=2: return True
    return all(star(p,e) or (n==3 and ds(p,e)) for p,e in pieces(k,E))
ctx_cache={}
def avoid(k,E,n,N):
    key=(N,n)
    if key not in ctx_cache:
        s=SolverFor("QF_FD"); v={(i,j):Bool(f"e{i}_{j}") for i in range(N) for j in range(i+1,N)} # True = red
        for c in itertools.combinations(range(N),n): s.add(Or([v[p] for p in itertools.combinations(c,2)]))
        ctx_cache[key]=(s,v)
    s,v=ctx_cache[key]; s.push()
    nv={p:Not(v[p]) for p in v}
    for c in itertools.combinations(range(N),k): s.add(Or([nv[c[a],c[b]] for a,b in E]))
    r=s.check(); out=None
    if r==sat:
        m=s.model(); out={p:is_true(m.eval(v[p],model_completion=True)) for p in v}
    s.pop(); assert r!=unknown
    return out
def recheck(k,E,n,N,h):
    for c in itertools.combinations(range(N),n): assert any(h[p] for p in itertools.combinations(c,2))
    assert not embeds(k,E,N,h)
def embeds(k,E,N,h):
    back=[[a for a,b in E if b==v] for v in range(k)]
    def rec(v,im):
        if v==k: return True
        for x in range(im[-1]+1 if im else 0,N-(k-v)+1):
            if all(h[im[a],x] for a in back[v]) and rec(v+1,im+[x]): return True
        return False
    return rec(0,[])
def connected(k):
    P=list(itertools.combinations(range(k),2))
    for m in range(1<<len(P)):
        if bin(m).count('1')<k-1: continue
        E=frozenset(P[i] for i in range(len(P)) if m>>i&1)
        if conn(k,E): yield E
if __name__=="__main__":
    k=int(sys.argv[1]);n=int(sys.argv[2]);N=(k-1)*(n-1)+1
    pool=[];tot=good=mis=solves=0;t=time.time()
    for E in connected(k):
        tot+=1;hit=False
        for i,h in enumerate(pool):
            if not embeds(k,E,N,h): hit=True; pool.insert(0,pool.pop(i)); break
        if not hit:
            solves+=1; h=avoid(k,E,n,N)
            if h: recheck(k,E,n,N,h); pool.append(h); hit=True
        g=not hit; good+=g
        if g!=predict(k,E,n): mis+=1; print("MISMATCH",k,n,sorted(E),"good" if g else "bad")
    print(f"k={k} n={n} connected={tot} good={good} mismatches={mis} solver calls={solves} hosts={len(pool)} {time.time()-t:.0f}s",flush=True)
