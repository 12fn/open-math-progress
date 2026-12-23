# usage: python3 witness_check.py path/to/cadical [folder with the witness files, default ../checks]
# referee: tests witnesses{4,5,6}.json with my own evaluator, random status for the cycles a witness does not mention;
# rebuild the clauses myself and ask the solver.
import json,random,itertools,subprocess,sys,os,tempfile
random.seed(5)
CAD=sys.argv[1]
D=os.path.join(sys.argv[2] if len(sys.argv)>2 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','checks'),'')
TMP=tempfile.TemporaryDirectory();Q=os.path.join(TMP.name,'q.cnf')
nm=lambda c:tuple(c[c.index(min(c)):])+tuple(c[:c.index(min(c))])
def cyc(z):
    s=set();o=[]
    for a in range(len(z)):
        if a in s: continue
        c=[];u=a
        while u not in s: s.add(u);c.append(u);u=z[u]
        if len(c)>1:o.append(nm(c))
    return o
def graphcycles(L):
    n=len(L);o=[]
    def go(p):
        for w in L[p[-1]]:
            if w==p[0]:o.append(tuple(p))
            elif w>p[0] and w not in p: go(p+[w])
    for s in range(n):go([s])
    return o
rk=lambda L,a,o:(L[a]+[a]).index(o)
def core(L,legal):
    n=len(L);cs=[c for c in graphcycles(L) if legal(c)];out=[]
    def alloc(k,z,used):
        if k==n: yield tuple(z);return
        for o in L[k]+[k]:
            if o not in used: yield from alloc(k+1,z+[o],used|{o})
    for z in alloc(0,[],frozenset()):
        if not all(legal(c) for c in cyc(z)): continue
        if any(all(rk(L,c[j],c[(j+1)%len(c)])<=rk(L,c[j],z[c[j]]) for j in range(len(c))) and any(c[(j+1)%len(c)]!=z[c[j]] for j in range(len(c))) for c in cs): continue
        out.append(z)
    return out
for n in(4,5,6):
    W=json.load(open(D+f'witnesses{n}.json'));cl=set();t=0
    C=[(s[0],)+p for k in range(2,n+1) for s in itertools.combinations(range(n),k) for p in itertools.permutations(s[1:])];ix={c:k+1 for k,c in enumerate(C)}
    for x,y,P,i in W:
        A=[]
        for a in range(n):
            q=[y[a],x[a]] if a in P else [x[a],y[a]]
            l=[]
            for o in q:
                if o==a: break
                if o not in l:l.append(o)
            A.append(l)
        j=y.index(i);B=[list(l) for l in A];assert j!=i and i in B[j];B[j].remove(i)
        pos=set(cyc(x))|set(cyc(y));G=graphcycles(A)
        # a cycle must be banned exactly if, taken as the only extra legal one, x or y leaves the core of A
        neg=set()
        for c in G:
            if c in pos: continue
            cc=core(A,lambda d:d in pos or d==c)
            if tuple(x) not in cc or tuple(y) not in cc: neg.add(c)
        free=[c for c in G if c not in pos and c not in neg]
        for r in range(12):
            S=pos|({c for c in free if random.random()<random.random()} if r>1 else set(free) if r else set())
            f=lambda c:c in S
            a,b=core(B,f),core(A,f);assert a and b;assert max(rk(A,i,z[i]) for z in b)>max(rk(A,i,z[i]) for z in a);t+=1
        for g in itertools.permutations(range(n)):
            f=lambda c:ix[nm(tuple(g[v] for v in c))]
            cl.add(tuple(sorted([-f(c) for c in pos]+[f(c) for c in neg])))
    cl=list(cl)
    for a,b in itertools.permutations(range(n),2): cl.append([ix[c] for c in C if (a,b) in zip(c,c[1:]+c[:1])])
    def solve(cs):
        with open(Q,'w') as h: h.write(f'p cnf {len(C)} {len(cs)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cs))
        return subprocess.run([CAD,'-q',Q],capture_output=True).returncode
    ex=[[-ix[c] for c in C]]+[[-ix[c] if h in c else ix[c] for c in C] for h in range(n)]
    print(n,'witnesses',len(W),'tests',t,'solver with exceptions excluded',solve(cl+ex),'without',solve(cl),flush=True)
