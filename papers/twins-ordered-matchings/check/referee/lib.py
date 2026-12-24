"""The AI referee's own implementation of the proof. Lemma numbers were adapted to the paper, and lemma2 was rewritten without a package."""
import itertools, math, random
from collections import defaultdict

# ---------- twin checker: only looks at the word ----------
def word_of(pos):
    a=sorted((p,e) for e,ps in enumerate(pos) for p in ps); return [e for _,e in a]
def canon(w):
    d={}; return [d.setdefault(x,len(d)) for x in w]
def is_twins(word,pairs):
    A={a for a,_ in pairs}; B={b for _,b in pairs}
    if len(A)!=len(pairs) or len(B)!=len(pairs) or A&B: return False
    f=dict(pairs)
    wa=[f[x] for x in word if x in A]; wb=[x for x in word if x in B]
    return wa==wb and canon([x for x in word if x in A])==canon(wb)

# ---------- common orders (Lemmas 4 and 9), here lemma2 ----------
FANO=[c for c in itertools.combinations(range(1,8),3) if c[0]^c[1]==c[2]]
def fam51():
    L=[tuple(x-1 for x in l) for l in FANO]
    pr=[(7+2*i,8+2*i) for i in range(5)]
    F=[l+p for l in L for p in pr]
    F+=[tuple(pr[i][c[i]] for i in range(5)) for c in itertools.product((0,1),repeat=5) if sum(c)%2==0]
    return F
def propB(F,u):
    ms=[sum(1<<i for i in s) for s in F]; full=(1<<u)-1
    return all(any(m&c==m or m&~c&full==m for m in ms) for c in range(1<<u))
def lemma2(keys,F):
    """keys: one row per object with one sort key per order. Returns (chain of object numbers, member of F)"""
    k=keys; s=len(k); best=([],None)
    for S in F:
        o=sorted(range(s),key=lambda x:k[x][S[0]]); kk=[[k[x][i] for i in S] for x in o]
        rk=[1]*s; pv=[-1]*s
        for x in range(1,s):
            top=0; at=-1; row=kk[x]
            for y in range(x):
                if rk[y]>top and all(p<q for p,q in zip(kk[y],row)): top=rk[y]; at=y
            rk[x]=top+1; pv[x]=at
        j=rk.index(max(rk)) if s else 0
        if s and rk[j]>len(best[0]):
            ch=[]
            while j>=0: ch.append(o[j]); j=pv[j]
            best=(ch[::-1],S)
    assert len(best[0])**len(F)>=s, "common order too short"
    return best
F3=list(itertools.combinations(range(3),2)); F53=list(itertools.combinations(range(5),3)); F51=fam51()

# ---------- selection (Lemma 5 basic, Lemma 11 strong), here lemma3.  occ: dict tail-signature -> list of edges (>=m), pos: edge -> positions
def lemma3_basic(occ,pos,K,b):
    used=set(); fam=[]
    for s in occ:
        bl=[(i,x) for i,x in enumerate(s)]
        if not any(z in used for z in bl): used.update(bl); fam.append(s)
    assert len(fam)*b*K**(b-1)>=len(occ)
    if not fam: return []
    keys=[[pos[e][0] for e in occ[s][:3]] for s in fam]
    ch,(i,j)=lemma2(keys,F3)
    out=[(occ[fam[x]][i],occ[fam[x]][j]) for x in ch]
    assert len(out)**3*b*K**(b-1)>=len(occ)
    return out
def lemma3_strong(occ,pos,K,b,plan,stats=None):
    """plan: list of (u_i, family on u_{i-1} indices), i=1..b"""
    m=max(max(S) for S in plan[0][1])+1
    cur={s:list(occ[s][:m]) for s in occ}; f=len(cur)
    if not f: return []
    D=float(K**(b-1)); C=(4*b)**b; 
    for i in range(1,b+1):
        u,F=plan[i-1]; q=len(F); Di=2*D**(1/q); N=len(cur)
        for c in range(i-1,b):
            dg=defaultdict(int)
            for s in cur: dg[s[c]]+=1
            assert max(dg.values())<=D+1e-9
        by=defaultdict(list)
        for s in cur: by[s[i-1]].append(s)
        deg=defaultdict(int); lab=defaultdict(list); S=0; disc=0
        for blk in by:
            rem=[s for s in by[blk] if all(deg[(c,s[c])]<Di/2 for c in range(i,b))]
            disc+=len(by[blk])-len(rem); d=len(rem)
            if not d: continue
            ch,mem=lemma2([[pos[e][i] for e in cur[s]] for s in rem],F)
            t=int(math.floor(d**(1/q)+1e-12)); assert t>=d*Di/(4*D)-1e-9 and t<=Di/2+1e-9
            for x in ch[:t]:
                s=rem[x]; lab[mem].append(s); S+=1
                for c in range(i,b): deg[(c,s[c])]+=1
        assert not deg or max(deg.values())<=Di+1e-9
        assert N<=4*b*D*S/Di+1e-9, "step count"
        mem=max(lab,key=lambda z:len(lab[z])); assert len(lab[mem])*q>=S
        cur={s:[cur[s][j] for j in mem] for s in lab[mem]}
        if stats is not None: stats.append((N,S,disc,len(cur)))
        # agreement in all classes <= i, all remaining indices
        for c in range(i):
            g=defaultdict(list)
            for s in cur: g[s[c]].append(s)
            for v in g.values():
                o=[sorted(range(len(v)),key=lambda x:pos[cur[v[x]][j]][c+1]) for j in range(u)]
                assert all(z==o[0] for z in o)
        D=Di; C*=q
    P=math.prod(len(F) for _,F in plan)
    assert len(cur)>=f/(C*K**(b-1-(b-1)/P))-1e-9
    ss=list(cur); ch,(i,j)=lemma2([[pos[e][0] for e in cur[s]] for s in ss],F3)
    out=[(cur[ss[x]][i],cur[ss[x]][j]) for x in ch]
    assert len(out)**3*C*K**(b-1-(b-1)/P)>=f-1e-9
    return out

# ---------- partition ----------
def blocks(N,K): return [p*K//N for p in range(N)]     # sizes differ by <=1
def greedy(pos,bl,B):
    r=len(pos[0]); sig=[tuple(bl[p] for p in ps) for ps in pos]
    inb=defaultdict(set)
    for e,s in enumerate(sig):
        for x in s: inb[x].add(e)
    alive=set(range(len(pos))); seen={}; pairs=[]
    for e in range(len(pos)):
        if e not in alive: continue
        s=sig[e]
        if s in seen and seen[s] in alive:
            pairs.append((seen[s],e)); kill=set().union(*(inb[x] for x in s))&alive
            assert len(kill)<=r*B; alive-=kill
        else: seen[s]=e
    assert len({sig[e] for e in alive})==len(alive)
    return pairs,alive,sig

def full_proof(pos,K,Q,m,rng,strong_plan=None,tries=30,thr=1):
    n=len(pos); r=len(pos[0]); b=r-1; N=r*n; bl=blocks(N,K); B=-(-N//K)
    info={}
    gp,alive,sig=greedy(pos,bl,B); info['greedy']=len(gp); info['left']=len(alive)
    iv=[x*Q//K for x in range(K)]; H=max(iv.count(q) for q in range(Q)); assert H<=-(-K//Q)
    A=[e for e in alive if len({iv[x] for x in sig[e]})==r]
    assert len(alive)-len(A)<=math.comb(r,2)*K**(r-1)*H
    cnt=defaultdict(list)
    for e in A: cnt[tuple(iv[x] for x in sig[e])].append(e)
    best=[]; full=r**Q<=20000; tot=0
    for col in (itertools.product(range(r),repeat=Q) if full else ([rng.randrange(r) for _ in range(Q)] for _ in range(tries))):
        E=[e for e in cnt if all(col[x]==j for j,x in enumerate(e))]; E=[z for e in E for z in cnt[e]]; tot+=len(E)
        if len(E)>len(best): best=E
    E0=best; info['kept']=len(E0); assert not full or (tot*r**r==len(A)*r**Q and len(E0)*r**r>=len(A))  # exact averaging
    byiv=defaultdict(list)
    for e in E0: byiv[iv[sig[e][0]]].append(e)
    forb=set(); M=[]
    for q in sorted(byiv):
        L=sorted((e for e in byiv[q] if not any(x in forb for x in sig[e][1:])),key=lambda e:pos[e][0])
        E=len(L)
        if E<thr: continue
        # tree levels
        lev=[L and [L]]
        while any(len(x)>1 for x in lev[-1]):
            nx=[]
            for x in lev[-1]:
                if len(x)>1: h=(len(x)+1)//2; nx+= [x[:h],x[h:]]
            lev.append(nx)
        assert len(lev)<=1+math.ceil(math.log2(E)) if E>1 else True
        ntail=len({sig[e][1:] for e in L}); tot=0; bt=[]; loss=0; T=0; reserved_all=[]
        for d,nodes in enumerate(lev):
            res=set(); tr=[]; ls=0
            for x in nodes:
                assert len(x)<=-(-E//2**d)
                g=defaultdict(list)
                for e in x: g[sig[e][1:]].append(e)
                Fv={s:v for s,v in g.items() if len(v)>=m}; tot+=len(Fv)
                fv={s:v for s,v in Fv.items() if not any(y in res for y in s)}; ls+=len(Fv)-len(fv)
                if not fv: continue
                p=lemma3_basic(fv,pos,K,b) if strong_plan is None else lemma3_strong(fv,pos,K,b,strong_plan)
                tr+=p
                for a,_ in p: res.update(sig[a][1:])
            assert len(res)<=b*len(tr); assert ls<=len(res)*H*K**(r-2)
            if len(tr)>len(bt): bt=tr
        assert tot>=E/(m-1)-ntail-1e-9,"(9)"
        M+=bt
        for a,_ in bt: forb.update(sig[a][1:])
    info['M']=len(M); return gp,M,info
