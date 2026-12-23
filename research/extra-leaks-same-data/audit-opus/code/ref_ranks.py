"""Referee's own check, written from Bortner-Meshkat Theorem 2.9 / Definition 2.11 (journal numbering), nothing imported from the claim folder.
Coefficients of eq. (5) are built as explicit integer polynomials in the a_ij by Leibniz expansion (permutations), then differentiated term by term.
Parameters of (G,In,Out,L) are the edge rates and the leaks a_0l, l in L; A_jj = -a_0j - sum_i a_ij is substituted by the chain rule.
usage: ref_ranks.py n (all|COUNT) seed"""
import sys, itertools, random, collections
n=int(sys.argv[1]); mode=sys.argv[2]; rnd=random.Random(int(sys.argv[3])); p=2**31-1
PAIRS=[(j,i) for j in range(n) for i in range(n) if i!=j]      # (tail, head)
def sgn(q):
    s=1
    for a in range(len(q)):
        for b in range(a): s=-s if q[b]>q[a] else s
    return s
def det_polys(rows,cols,E):
    """coefficients in s of det(sI-A)[rows,cols], as {power: {monomial: coeff}}; monomial = tuple of (i,j)."""
    m=len(rows); out=collections.defaultdict(lambda: collections.defaultdict(int)); Es=set(E)
    for q in itertools.permutations(range(m)):
        terms=[((),0,sgn(q))]
        for a in range(m):
            i,j=rows[a],cols[q[a]]
            if i==j: terms=[(mo+((i,i),),k,-c) for mo,k,c in terms]+[(mo,k+1,c) for mo,k,c in terms]
            elif (j,i) in Es: terms=[(mo+((i,j),),k,-c) for mo,k,c in terms]
            else: terms=[]; break
        for mo,k,c in terms: out[k][tuple(sorted(mo))]+=c
    return out
def reach_to(E,tg):
    S=set(tg)
    while True:
        N={j for j,i in E if i in S}-S
        if not N: return S
        S|=N
def coeffs(E,In,Out,drop):
    res=[]
    for j in Out:
        H=sorted(reach_to(E,[j]))
        if drop and not set(In)&set(H): continue        # Theorem 2.9 assumes some input reaches the output
        for k,P in det_polys(H,H,E).items(): res.append(P)
        for i in In:
            if i in H:
                for k,P in det_polys([v for v in H if v!=i],[v for v in H if v!=j],E).items(): res.append(P)
    res=[{m:c for m,c in P.items() if c} for P in res]
    return [P for P in res if P and set(P)!={()}]
def rank(M):
    M=[r[:] for r in M]; r=0
    if not M: return 0
    for c in range(len(M[0])):
        pv=next((k for k in range(r,len(M)) if M[k][c]),None)
        if pv is None: continue
        M[r],M[pv]=M[pv],M[r]; iv=pow(M[r][c],-1,p); M[r]=[x*iv%p for x in M[r]]
        for k in range(r+1,len(M)):
            f=M[k][c]
            if f: M[k]=[(x-f*y)%p for x,y in zip(M[k],M[r])]
        r+=1
        if r==len(M): break
    return r
def jac(Cs,E,L):
    """rows = coefficients; columns = parameters a_ij (edges), a_0l. Also returns the values and dc in free coordinates."""
    v={(i,j):rnd.randrange(1,p) for j,i in E}
    for j in range(n): v[j,j]=(-(rnd.randrange(1,p) if j in L else 0)-sum(v[i,t] for t,i in E if t==j))%p
    full=[]; 
    for P in Cs:
        g=collections.defaultdict(int)
        for mo,c in P.items():
            for a in range(len(mo)):
                w=c
                for b in range(len(mo)):
                    if b!=a: w=w*v[mo[b]]%p
                g[mo[a]]=(g[mo[a]]+w)%p
        full.append(g)
    return v,full,[[(g[i,j]-g[j,j])%p for j,i in E]+[-g[l,l]%p for l in L] for g in full]
def H_cond(E,T,L):
    st=lambda v: -1 if v in T else v
    W=[v for v in range(n) if v not in L]
    for r in range(1,len(W)+1):
        for X in itertools.combinations(W,r):
            if len({st(v) for v in X}|{st(i) for j,i in E if j in X})<r+1: return False
    return True
def monos(E,In,Out):
    adj=collections.defaultdict(list)
    for j,i in E: adj[j].append(i)
    S=set()
    def go(s,t,v,vis,es):
        for w in adj[v]:
            if w==t: S.add(tuple(sorted(es+[(w,v)])))
            if w not in vis and w!=t: go(s,t,w,vis|{w},es+[(w,v)])
    for v in range(n): go(v,v,v,{v},[])
    for i in In:
        for o in Out:
            if i!=o: go(i,o,i,{i},[])
    return sorted(S)+[((v,v),) for v in range(n)]
subs=[c for r in range(n+1) for c in itertools.combinations(range(n),r)]
def models():
    if mode=='all':
        for m in range(2**len(PAIRS)):
            E=[PAIRS[k] for k in range(len(PAIRS)) if m>>k&1]
            for In in subs[1:]:
                for Out in subs[1:]: yield E,In,Out
    else:
        for _ in range(int(mode)):
            E=rnd.sample(PAIRS,rnd.randint(1,min(len(PAIRS),2*n+3)))
            yield E,tuple(sorted(rnd.sample(range(n),rnd.choice([1,1,2])))),tuple(sorted(rnd.sample(range(n),rnd.choice([1,1,1,2]))))
C=collections.Counter(); bad=[]; small=[]
for E,In,Out in models():
    T=tuple(sorted(set(In)|set(Out)))
    for drop in ((False,True) if mode=='all' else (False,)):
        Cs=coeffs(E,In,Out,drop)
        if not Cs: continue
        v,full,Jf=jac(Cs,E,range(n)); r0=rank(Jf); D=len(E)+len(T); toT=len(reach_to(E,T))==n; oc=len(reach_to(E,Out))==n
        conj=len(Out)==1 and oc; mx=r0==D; C['models']+=1; C['conjecture hypotheses met']+=conj; C['  and not maximal']+=conj and not mx
        if toT and r0>D: bad.append(('bound',E,In,Out))
        for L in (subs if n<=4 else [T,tuple(range(n))[:0]+tuple(sorted(set(T)|{rnd.randrange(n)}))]+[rnd.choice(subs) for _ in range(5)]):
            r=rank(jac(Cs,E,L)[2]); h=H_cond(E,T,L); sup=set(T)<=set(L)
            if sup:
                C['A tested']+=1; C['A tested, conj 5.7 non-maximal']+=conj and not mx
                if r!=r0: bad.append(('A',E,In,Out,L,r0,r))
            if h:
                C['B1 tested']+=1; C['B1 tested, T not in L']+=not sup
                if r!=r0: bad.append(('B1',E,In,Out,L,r0,r))
            if toT and mx:
                C['B2 tested']+=1; C['B2 tested, H false']+=not h
                if (r==D)!=h: bad.append(('B2',E,In,Out,L,r0,r))
            if toT and len(L)==len(T):
                C['B3 tested']+=1
                if (r==len(E)+len(L))!=(mx and h): bad.append(('B3',E,In,Out,L,r0,r))
            if toT and not mx and not h:
                C['non-maximal, H false']+=1; C['   dimension kept anyway']+=r==r0
                if r==r0 and len(E)<=2 and n==2: small.append((E,In,Out,L,r0))
        # Theorem C.  dc in free coordinates (edges, diagonal)
        if toT:
            var=[(i,j) for j,i in E]+[(u,u) for u in range(n)]; J=[[g[x] for x in var] for g in full]
            # monomial scaling along first edges of paths to T
            f={t:collections.Counter() for t in T}
            while len(f)<n:
                j,i=next(e for e in E if e[0] not in f and e[1] in f); f[j]=f[i].copy(); f[j][i,j]+=1
            ent=[]
            for (i,j) in var:
                w=collections.Counter({(i,j):1})
                if i!=j: w.update(f[i]); w.subtract(f[j])
                ent.append(w)
            dl=lambda w:[w.get(x,0)*pow(v[x],-1,p)%p for x in var]
            id_b=rank(J+[dl(w) for w in ent])==r0
            C['C: b<->c tested']+=1; C['C: maximal']+=mx
            if id_b!=mx: bad.append(('C b<->c',E,In,Out))
            Gp=E+[(o,i) for o in Out for i in In if o!=i]
            onE=set().union(*[set(m) for m in monos(E,In,Out)]) if E else set()
            und=len(reach_to(E+[(i,j) for j,i in E],[0]))==n
            sio=und and all((i,j) in onE for j,i in E); sc=all(len(reach_to(E,[u]))==n for u in range(n))
            if (sio and len(Out)==1) or (sc and len(In)==1):
                ms=[dl(collections.Counter(m)) for m in monos(E,In,Out)]
                if rank(ms)!=D: bad.append(('span',E,In,Out))
                d=rank(J+ms)==r0; C['C: c<->d tested']+=1; C['C: d true']+=d
                if d!=mx: bad.append(('C c<->d',E,In,Out))
            elif mx: C['C: maximal, outside 10.1 hypotheses']+=1
print('n',n,sys.argv[2:]); [print('  ',k,C[k]) for k in C]; print('   VIOLATIONS',len(bad),bad[:5]); print('   small kept',small[:6],flush=True)
