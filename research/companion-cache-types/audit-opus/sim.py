# independent referee simulation. physical slots; exact offline OPT by DP
import random,itertools,sys
class M:
    def __init__(s,n,ks):
        s.n=n; s.ks=ks; s.m=len(ks)
        s.slots=[t for t in range(s.m) for _ in range(ks[t])]+[-1]*n
        s.K=len(s.slots)
        s.S=n+sum(sorted(ks)[::-1][:n+1])
def canon(M,c):
    # slots of same class interchangeable for offline
    out=[];a=0
    for k in M.ks: out+=sorted(c[a:a+k]);a+=k
    return tuple(out+sorted(c[a:]))
E0=(-1,-1)
def opt(M,seq,bypass=False,reorg=False):
    cur={canon(M,(E0,)*M.K):0}
    for p in seq:
        nx={}
        def add(c,v):
            if nx.get(c,1e9)>v:nx[c]=v
        for c,v in cur.items():
            if p in c: add(c,v);continue
            if bypass:add(c,v+1)
            seen=set()
            for i,t in enumerate(M.slots):
                if t in(-1,p[0]) and (t,c[i]) not in seen:
                    seen.add((t,c[i]))
                    d=list(c);d[i]=p;add(canon(M,tuple(d)),v+1)
        lo=min(nx.values())
        cur={c:v for c,v in nx.items() if v<=lo+M.K}
    return min(cur.values())
# ---- lower bound adversary, literal proof with explicit paths
def lower(n,ks,pol,T,rng):
    MM=M(n,ks); t=n+1
    assert len(ks)==t
    L=MM.K
    pages=[(i,x) for i in range(t) for x in range(ks[i]+1)]
    on=[None]*L
    lab=[(s,rng.randrange(ks[s])) if s>=0 else rng.randrange(t) for s in MM.slots]
    def full(hole):
        v=[];ex=[]
        ded={}
        for i in range(t):
            P=[q for q in pages if q[0]==i and q!=hole]; rng.shuffle(P)
            ded[i]=P[:ks[i]];ex+=P[ks[i]:]
        rng.shuffle(ex)
        for i in range(t): v+=ded[i]
        v+=ex; assert len(v)==L; return v
    V=[];R=[]
    for j,s in enumerate(MM.slots):
        h=lab[j] if s>=0 else (lab[j],rng.randrange(ks[lab[j]]+1))
        V.append(full(h));R.append([None]*L)
    writes=[0]*L;cost=[0]*L;seq=[]
    for step in range(T):
        sh={lab[j] for j in range(L) if MM.slots[j]<0}
        i=rng.choice([i for i in range(t) if i not in sh])
        dl={lab[j] for j in range(L) if MM.slots[j]==i}
        p=rng.choice([q for q in pages if q[0]==i and q not in dl])
        assert p not in on
        seq.append(p)
        for j in range(L):
            assert p in V[j]
            if p not in R[j]:
                z=V[j].index(p); assert MM.slots[z] in(-1,i); R[j][z]=p; cost[j]+=1
        s=pol(MM,on,p,rng); assert MM.slots[s] in(-1,i)
        hole=[q for q in pages if q not in V[s]];assert len(hole)==1;q=hole[0]
        if MM.slots[s]>=0:
            assert q==lab[s]; z=V[s].index(p);assert MM.slots[z]==i; V[s][z]=q;lab[s]=p
        else:
            assert q[0]==lab[s]!=i
            z=[z for z in range(L) if MM.slots[z]<0 and V[s][z][0]==i];assert len(z)==1
            V[s][z[0]]=q;lab[s]=i
        writes[s]+=1; on[s]=p
        for j in range(L):
            assert cost[j]<=writes[j]+L
            assert len(set(V[j]))==L
            assert all(MM.slots[z] in(-1,V[j][z][0]) for z in range(L))
    assert sum(writes)==T
    assert L*min(cost)<=T+L*L
    return seq,min(cost),L
def pr(M,on,p,rng): return rng.choice([j for j in range(M.K) if M.slots[j] in(-1,p[0])])
def pmain(M,on,p,rng): return [j for j in range(M.K) if M.slots[j]==p[0]][0]   # moves nothing else
def pshare(M,on,p,rng): return M.K-1
def pempty(M,on,p,rng):
    c=[j for j in range(M.K) if M.slots[j] in(-1,p[0])]
    e=[j for j in c if on[j] is None]; return rng.choice(e or c)
# ---- upper: selective marking, full marking, and bypass marking
def mark(M,seq,mode):
    on=[None]*M.K;mk=set();cost=0;res=0
    for p in seq:
        if p in on: continue
        cost+=1
        ch=[j for j in range(M.K) if M.slots[j]==p[0] and j not in mk] or [j for j in range(M.K) if M.slots[j]<0 and j not in mk]
        if not ch:
            res+=1
            S={on[j][0] for j in range(M.K) if M.slots[j]<0}|{p[0]}
            mk={j for j in mk if on[j][0] not in S} if mode!='all' else set()
            if mode=='bypass': continue
            ch=[j for j in range(M.K) if M.slots[j]==p[0]]
        on[ch[0]]=p;mk.add(ch[0])
    return cost,res
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    for n,ks in [(1,(1,1)),(2,(1,1,1)),(3,(1,)*4),(5,(1,)*6),(1,(2,1)),(2,(3,1,2)),(1,(2,2))]:
        for pol in (pr,pmain,pshare,pempty):
            for r in range(6):
                seq,c,L=lower(n,ks,pol,400,rng)
        if n<=2 and sum(ks)<=4:
            s=seq[:90]; o=opt(M(n,ks),s); print(n,ks,'opt',o,'bound',90/L+L)
            assert o<=90/L+L
    print("lower ok")
    cnt=0
    worst={}
    for it in range(4000):
        n,ks=rng.choice([(1,(1,1)),(1,(1,1,1)),(2,(1,1,1)),(1,(2,1)),(1,(2,1,1)),(1,(1,1,2,1)),(2,(1,1)),(2,(1,)),(2,(1,1,1,1)),(1,(3,))])
        MM=M(n,ks); pg=[(i,x) for i in range(len(ks)) for x in range(rng.randint(1,ks[i]+2))]
        w=[rng.random()**2 for _ in pg]
        seq=rng.choices(pg,w,k=rng.randint(5,60))
        L=MM.S
        for mode,by in(('sel',0),('all',0),('bypass',1)):
            c,res=mark(MM,seq,mode); o=opt(MM,seq,bool(by))
            if mode=='all' and len(ks)>n+1: continue
            assert res<=o,(n,ks,mode,seq)
            assert c<=(L+by)*o+MM.K
            cnt+=1
    print("upper ok",cnt)
