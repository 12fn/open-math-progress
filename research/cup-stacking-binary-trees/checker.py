#!/usr/bin/env python3
"""Independent checker (pure Python, no solver).
  checker.py direct  certs/direct_h{h}.json   -> replays an explicit root solution of T_h move by move
  checker.py shave   certs/shave_h{h}.json    -> verifies a shave certificate (block replays + exact multiset arithmetic)
  checker.py expand  certs/shave_h{h}.json    -> additionally expands the certificate into explicit moves on T_h and replays
                                                  them under the game rules (only sensible for small h)
  checker.py all                               -> checks everything in certs/ and the reduction chain, prints the theorem range
Vertices are heap indices: root 1, children 2v, 2v+1; T_h = indices 1..2^(h+1)-1; height(v) = h - depth(v).
Rule: a stack of k>=1 cups at u may move onto v iff v is non-empty and dist(u,v) == k.
"""
import sys, json, os, glob
def depth(v): return v.bit_length()-1
def dist(a,b):
    d=0
    while a!=b:
        if a>b: a>>=1
        else: b>>=1
        d+=1
    return d
def replay(C, moves):
    """C: dict vertex->cups (mutated). Each move (u,v) is checked against the rule."""
    for u,v in moves:
        k=C.get(u,0)
        if k<=0: raise AssertionError(f"move {u}->{v}: source empty")
        if C.get(v,0)<=0: raise AssertionError(f"move {u}->{v}: target empty")
        if u==v or dist(u,v)!=k: raise AssertionError(f"move {u}->{v}: stack {k} but distance {dist(u,v)}")
        C[v]+=k; C[u]=0
    return C
def check_direct(cert):
    h=cert['h']; n=2**(h+1)-1
    C={v:1 for v in range(1,n+1)}
    replay(C,[tuple(m) for m in cert['moves']])
    assert C[1]==n and all(C[v]==0 for v in range(2,n+1)), "not all cups at root"
    return True
def emb(x,v):
    """vertex x of a tree rooted at 1 -> corresponding vertex of the subtree rooted at v"""
    d=depth(x); return (v<<d)+(x-(1<<d))
def block_population(K,moves,root=1,C=None):
    """replay moves inside the block T_K rooted at `root`; return sorted population [(size,height)]"""
    verts=[emb(x,root) for x in range(1,2**(K+1))]
    own={v:1 for v in verts}
    mv=[(emb(a,root),emb(b,root)) for a,b in moves]
    for a,b in mv: assert a in own and b in own
    replay(own,mv)
    if C is not None:
        for a,b in mv: pass
    d0=depth(root)
    return sorted((c,K-(depth(v)-d0)) for v,c in own.items() if c), mv, {v:c for v,c in own.items() if c}
def check_shave(cert, verbose=False, want_state=False):
    h,K,L0,L1,Lmax=cert['h'],cert['K'],cert['L0'],cert['L1'],cert['Lmax']
    assert 0<=K and h-K-1>=0 and K<L0<=Lmax<=h
    nb=2**(L0-K); cur={}; tot=0
    for pop,cnt,moves in cert['base']:
        got,_,_=block_population(K,[tuple(m) for m in moves])
        assert got==sorted(tuple(t) for t in pop), "block replay does not give the claimed population"
        assert cnt>=1; tot+=cnt
        for t in got: cur[t]=cur.get(t,0)+cnt
    assert tot==nb, "base options must fill the 2^(L0-K) blocks of T_L0"
    cups=lambda L: 2**(L-K)*(2**(K+1)-1)
    assert sum(a*c for (a,j),c in cur.items())==cups(L0)
    steps={}
    for L,t,i,k,u in cert['steps']: steps.setdefault(L,[]).append((tuple(t),i,k,u))
    assert all(L0<L<=Lmax for L in steps)
    for L in range(L0+1,Lmax+1):
        unit=2**max(0,L-1-L1)
        used={}; cre={}
        for (b,j),i,k,u in steps.get(L,[]):
            a=2*L-j-i
            assert 0<=i<=K and 0<=j<=K and a>=1 and k>=1 and u>=1
            # mover (a,i) in one half of T_L, receiver (b,j) in the other half: distance (L-i)+(L-j) = a.  OK by a=2L-i-j.
            n=u*unit
            used[(b,j)]=used.get((b,j),0)+n
            used[(a,i)]=used.get((a,i),0)+k*n
            cre[(b+k*a,j)]=cre.get((b+k*a,j),0)+n
        new={}
        for t in set(cur)|set(cre):
            c=cur.get(t,0)-used.get(t,0)
            assert c>=0, f"level {L}: type {t} over-used"
            c+=cre.get(t,0)
            if c: new[t]=2*c
        for t in used: assert t in cur
        cur=new
        assert sum(a*c for (a,j),c in cur.items())==cups(L)
    for (a,j),c in cur.items(): assert a+j==h, f"incomplete object {(a,j)} x{c} at level {Lmax}"
    if want_state:
        vec=[0]*(K+1)
        for (a,j),c in cur.items(): vec[j]=c
        return (h,Lmax,tuple(vec))
    return True
def expand_shave(cert):
    """Explicit moves on T_h realising the certificate: returns move list that brings every cup of height<=K to the root."""
    h,K,L0,L1,Lmax=cert['h'],cert['K'],cert['L0'],cert['L1'],cert['Lmax']
    opts=[]
    for pop,cnt,moves in cert['base']: opts+= [[tuple(m) for m in moves]]*cnt
    steps={}
    for L,t,i,k,u in cert['steps']: steps.setdefault(L,[]).append((tuple(t),i,k,u))
    out=[]
    def build(v,L,blk):
        # returns dict type -> list of vertices holding such a stack, for the subtree of height L rooted at v
        if L==K:
            pop,mv,own=block_population(K,opts[blk[0]%len(opts)],root=v); blk[0]+=1
            out.extend(mv); D={}
            d0=depth(v)
            for x,c in own.items(): D.setdefault((c,K-(depth(x)-d0)),[]).append(x)
            return D
        A=build(2*v,L-1,blk); B=build(2*v+1,L-1,blk)
        if L>L0:
            unit=2**max(0,L-1-L1)
            recA=[];recB=[]
            plan=[]
            for (b,j),i,k,u in steps.get(L,[]):
                a=2*L-j-i; n=u*unit
                for (S,R) in ((A,B),(B,A)):
                    for _ in range(n):
                        r=R[(b,j)].pop()
                        for _ in range(k):
                            s=S[(a,i)].pop(); out.append((s,r))
                        plan.append((R,(b+k*a,j),r))
            for R,t,r in plan: R.setdefault(t,[]).append(r)
        for t,l in B.items(): A.setdefault(t,[]).extend(l)
        return {t:l for t,l in A.items() if l}
    for v in range(2**(h-Lmax),2**(h-Lmax+1)):
        blk=[0]
        D=build(v,Lmax,blk)
        for (a,j),l in D.items():
            for x in l: out.append((x,1))
    return out
def check_expand(cert):
    h,K=cert['h'],cert['K']; n=2**(h+1)-1
    mv=expand_shave(cert)
    C={v:1 for v in range(1,n+1)}
    replay(C,mv)
    top=2**(h-K)   # vertices of depth <= h-K-1 are 1..top-1
    low=sum(1 for v in range(top,n+1))
    assert all(C[v]==0 for v in range(top,n+1)) and all(C[v]==1 for v in range(2,top)) and C[1]==1+low
    return len(mv)
def check_mix(cert, states):
    """Verifies the hypotheses of the Mix Lemma (proof.md, Lemma M) with exact integers.
    states: set of verified K=3 states (v, lev, vec). Returns the new state (h, top, vec)."""
    h,v0,d,l,N,top=cert['h'],cert['v0'],cert['d'],cert['lev'],cert['N'],cert['top']
    assert h==2*v0+d and v0>=4 and N>=0 and l>=3
    L0=l+N
    cls=[(int(s),int(lc),tuple(int(z) for z in vec),int(t)) for s,lc,vec,t in cert['classes']]
    Y=[]; tt=0
    for s,lc,vec,t in cls:
        assert s>=0 and t>=1 and lc<=l and len(vec)==4
        assert (v0+s,lc,vec) in states, f"class state {(v0+s,lc)} not verified"
        Y.append([t*x*2**(l-lc) for x in vec]); tt+=t
    assert tt==2**N
    use=[[0]*4 for _ in cls]; out=[0]*4
    for c,i,c2,j,x in cert['pairs']:
        x=int(x); assert x>=1 and 0<=c<len(cls) and 0<=c2<len(cls)
        s=cls[c][0]; s2=cls[c2][0]
        assert 0<=i<=3 and 0<=j<=3 and i==s+s2-d and (v0+s+j)%2==0 and v0+s-i>=1
        lam=(v0+s+j)//2
        assert L0+1<=lam<=top
        use[c][i]+=x; use[c2][j]+=x; out[j]+=x
    assert use==Y, "pairing does not use every object exactly once"
    assert top<=h
    vec=tuple(o*2**(top-L0) for o in out)
    assert vec==tuple(int(z) for z in cert['vec'])
    assert sum(vec[j]*(h-j) for j in range(4))==15*2**(top-3)
    return (h,top,vec)
def expand_shave_sub(cert, root, out):
    """explicit moves (appended to out) realising a K=3 shave-type state in the subtree below `root` (height cert['Lmax']);
    returns dict kind -> list of vertices carrying the complete objects"""
    h,K,L0,L1,Lmax=cert['h'],cert['K'],cert['L0'],cert['L1'],cert['Lmax']
    opts=[]
    for pop,cnt,moves in cert['base']: opts+= [[tuple(m) for m in moves]]*cnt
    steps={}
    for L,t,i,k,u in cert['steps']: steps.setdefault(L,[]).append((tuple(t),i,k,u))
    blk=[0]
    def build(v,L):
        if L==K:
            pop,mv,own=block_population(K,opts[blk[0]%len(opts)],root=v); blk[0]+=1
            out.extend(mv); D={}; d0=depth(v)
            for x,c in own.items(): D.setdefault((c,K-(depth(x)-d0)),[]).append(x)
            return D
        A=build(2*v,L-1); B=build(2*v+1,L-1)
        if L>L0:
            unit=2**max(0,L-1-L1); plan=[]
            for (b,j),i,k,u in steps.get(L,[]):
                a=2*L-j-i; n=u*unit
                for (S_,R_) in ((A,B),(B,A)):
                    for _ in range(n):
                        r=R_[(b,j)].pop()
                        for _ in range(k):
                            s_=S_[(a,i)].pop(); out.append((s_,r))
                        plan.append((R_,(b+k*a,j),r))
            for R_,t,r in plan: R_.setdefault(t,[]).append(r)
        for t,l in B.items(): A.setdefault(t,[]).extend(l)
        return {t:l for t,l in A.items() if l}
    D=build(root,Lmax)
    res={}
    for (a,j),l in D.items():
        assert a+j==h; res[j]=l
    return res
def expand_state(key, src, root, out):
    """src: dict state key (v,lev,vec) -> ('shave',cert) or ('mix',cert). Explicit moves for the subtree below root (height lev)."""
    kind,cert=src[key]
    if kind=='shave': return expand_shave_sub(cert,root,out)
    h,v0,d,l,N,top=cert['h'],cert['v0'],cert['d'],cert['lev'],cert['N'],cert['top']; L0=l+N
    cls=[(int(s),int(lc),tuple(int(z) for z in vec),int(t)) for s,lc,vec,t in cert['classes']]
    pairs=[(c,i,c2,j,int(x),(v0+cls[c][0]+j)//2) for c,i,c2,j,x in cert['pairs']]
    def base(q):
        # q has height L0: tile its 2^N descendants of height l by the classes
        pool={}; idx=0
        first=q<<N
        for ci,(s,lc,vec,t) in enumerate(cls):
            for _ in range(t):
                sub=first+idx; idx+=1
                for r in range(sub<<(l-lc),(sub+1)<<(l-lc)):
                    objs=expand_state((v0+s,lc,vec),src,r,out)
                    for j,lst in objs.items(): pool.setdefault((ci,j),[]).extend(lst)
        assert idx==2**N
        roles=[]
        for (c,i,c2,j,x,lam) in pairs:
            mv=[pool[(c,i)].pop() for _ in range(x)]; rc=[pool[(c2,j)].pop() for _ in range(x)]
            roles.append([mv,rc])
        assert all(not v for v in pool.values())
        return roles
    fin={}
    def up(q,L):
        if L==L0: return base(q)
        A=up(2*q,L-1); B=up(2*q+1,L-1)
        for e,(c,i,c2,j,x,lam) in enumerate(pairs):
            if lam==L:
                for (S_,R_) in ((A,B),(B,A)):
                    assert len(S_[e][0])==len(R_[e][1])
                    for m_,r_ in zip(S_[e][0],R_[e][1]): out.append((m_,r_)); fin.setdefault(j,[]).append(r_)
                A[e]=[[],[]]
            elif lam>L:
                A[e][0].extend(B[e][0]); A[e][1].extend(B[e][1])
        return A
    R=up(root,top)
    assert all(not a and not b for a,b in R)
    return fin
def check_expand_mix(fn):
    """cross-check of the Mix Lemma and of check_mix: expand a mix certificate (recursively) into explicit moves on the
    tree T_top, replay them under the rules, and confirm that the bottom 4 layers end up exactly in the claimed population."""
    src={}
    for f in sorted(glob.glob('certs_state/*.json')):
        c=json.load(open(f)); src[check_shave(c,want_state=True)]=('shave',c)
    states=set(src)
    mix=sorted([json.load(open(f)) for f in glob.glob('mixc/mix_h*.json')],key=lambda c:c['h'])
    target=json.load(open(fn))
    for c in mix:
        if c['h']>target['h']: break
        try: k=check_mix(c,states)
        except AssertionError: continue
        states.add(k); src[k]=('mix',c)
    key=check_mix(target,states); src[key]=('mix',target)
    h,top,vec=key
    out=[]; fin=expand_state(key,src,1,out)
    n=2**(top+1)-1
    C={v:1 for v in range(2**(top-3),n+1)}           # the bottom 4 layers of T_top
    replay(C,out)
    cnt=[0]*4
    for v,c in C.items():
        if c:
            j=top-depth(v); assert c+j==h, "object not complete"; cnt[j]+=1
    assert tuple(cnt)==vec
    return h,top,len(out)
def load_states(verbose=False):
    """all verified K=3 states: from shave certificates in certs_state/ and mix certificates in mixc/"""
    states=set(); nb=0; nm=0
    for f in sorted(glob.glob('certs_state/*.json')):
        c=json.load(open(f)); assert c['K']==3
        states.add(check_shave(c,want_state=True)); nb+=1
    mix=[json.load(open(f)) for f in glob.glob('mixc/mix_h*.json')]
    mix.sort(key=lambda c:c['h'])
    for c in mix:
        assert all(c['v0']+int(q[0])<c['h'] for q in c['classes'])
        states.add(check_mix(c,states)); nm+=1
    return states,nb,nm
def check_asym(fn='asym.json', verbose=True):
    """Exact (rational) verification of the numerical hypotheses of the Step Theorem (proof.md, Theorem 7.2)."""
    from fractions import Fraction as Fr
    D=json.load(open(fn)); eps=Fr(D['eps']); V=int(D['V']); N=int(D['N'])
    assert V>=4*N+25 and 6*eps<=Fr(1,2) and N>=5
    gam=(Fr(7,2)+6*eps)/(V-2); eta=(1+gam)*eps+gam/4
    p=Fr(1,4); n1=lambda v: sum(abs(z) for z in v)
    res={}
    for r in range(4):
        c=D['cases'][str(r)]; par,d,m=c['par'],c['d'],c['m']
        assert par in (0,1) and (2*par+d)%4==r and 1<=d<=4 and 2<=m<=6
        th=[Fr(t,16) for t in c['theta16']]; u=c['u']; w=c['w']
        assert len(th)==m and sum(th)==1 and all(t>0 for t in th) and len(u)==m and len(w)==m and sum(u)==0 and sum(w)==0
        E=[(s,s+s2-d,s2,j) for s in range(m) for s2 in range(m) for j in range(4) if 0<=s+s2-d<=3 and (j-par-s)%2==0]
        nE=len(E); nr=4*m+1
        R=[[Fr(x) for x in row] for row in c['R']]
        assert len(R)==nE and all(len(row)==nr for row in R)
        # C = [A; B_0]:  A = node-pair incidence (node (s,kind)), B_j = pairs with receiver kind j
        A=[[0]*nE for _ in range(4*m)]; B=[[0]*nE for _ in range(4)]
        for k,(s,i,s2,j) in enumerate(E):
            A[4*s+i][k]+=1; A[4*s2+j][k]+=1; B[j][k]+=1
        C=A+[B[0]]
        for a in range(nr):
            for b in range(nr):
                assert sum(C[a][k]*R[k][b] for k in range(nE))==(1 if a==b else 0), "C R != I"
        rho=[[[R[e][4*cc+q]+R[e][4*m]/8 for q in range(4)] for cc in range(m)] for e in range(nE)]
        BR=[[sum(B[j][k]*R[k][b] for k in range(nE)) for b in range(nr)] for j in range(4)]
        Dm=[[[BR[j][4*cc+q]+BR[j][4*m]/8-Fr(1,8) for q in range(4)] for cc in range(m)] for j in range(4)]
        assert all(v==0 for cc in range(m) for v in Dm[0][cc])
        for cc in range(m):
            for q in range(4): assert Dm[1][cc][q]+Dm[2][cc][q]+Dm[3][cc][q]==0
        for j in (1,2,3): assert sum(th[cc]*sum(Dm[j][cc])*p for cc in range(m))==0, "nominal output not uniform"
        E0=[[sum(Dm[j][cc])*p for j in (2,3)] for cc in range(m)]
        M0=[[sum(u[cc]*E0[cc][k] for cc in range(m)),sum(w[cc]*E0[cc][k] for cc in range(m))] for k in range(2)]
        det=M0[0][0]*M0[1][1]-M0[0][1]*M0[1][0]; assert det!=0
        inv=[[M0[1][1]/det,-M0[0][1]/det],[-M0[1][0]/det,M0[0][0]/det]]
        ninv=max(abs(inv[k][0])+abs(inv[k][1]) for k in range(2))
        dM=max(eta*(sum(abs(u[cc])*n1(Dm[j][cc]) for cc in range(m))+sum(abs(w[cc])*n1(Dm[j][cc]) for cc in range(m))) for j in (2,3))
        assert ninv*dM<1
        mu=ninv/(1-ninv*dM)
        e0=max(eta*sum(th[cc]*n1(Dm[j][cc]) for cc in range(m)) for j in (2,3))
        astar=mu*e0
        zeta=[(abs(u[cc])+abs(w[cc]))*(astar+Fr(1,2**N)) for cc in range(m)]
        assert all(th[cc]-zeta[cc]>0 for cc in range(m)), "mixture weight may vanish"
        worst=None
        for e in range(nE):
            lb=0
            for cc in range(m):
                lo=sum(rho[e][cc])*p-eta*n1(rho[e][cc])
                lb+=(th[cc]-zeta[cc])*lo if lo>=0 else (th[cc]+zeta[cc])*lo
            assert lb>=0, "pairing rule may go negative"
            worst=lb if worst is None else min(worst,lb)
        kM=max(abs(M0[k][0])+abs(M0[k][1]) for k in range(2))+dM
        Gmin=Fr(2**N)*(1-Fr(3,V))
        dev=(4*kM*Fr(1,2**N))/(1-4*eta)+Fr(4*nE)/(Gmin*(1-4*eta))
        assert dev<=eps, "output deviation bound exceeds eps"
        # level bookkeeping: top <= (v0+m-1+3)/2 <= h/4+4 needs m+2-d/2 <= 8 ; pairs start above L0 needs V >= 4N+25 (asserted)
        assert 2*(m+2)-d<=16
        res[r]=(float(worst),float(dev),float(eta),float(astar))
        if verbose: print(f"h = {r} (mod 4): window d={d}, m={m}, parity(v0)={par}, |E|={nE}: C R = I ok; eta={float(eta):.6f}; min pairing lower bound={float(worst):.6f} >= 0; deviation bound={float(dev):.3e} <= eps={float(eps):.1e}")
    return eps,V,N
def brute(h):
    """Exhaustive search over all reachable configurations of T_h (h<=3): returns the set of depths t such that
    the vertices of depth t are solvable targets."""
    n=2**(h+1)-1
    D=[[0]*(n+1) for _ in range(n+1)]
    for u in range(1,n+1):
        for v in range(1,n+1): D[u][v]=dist(u,v)
    start=tuple([0]+[1]*n); seen={start}; st=[start]; fin=set()
    while st:
        c=st.pop()
        for u in range(1,n+1):
            k=c[u]
            if not k: continue
            if k==n: fin.add(depth(u))
            for v in range(1,n+1):
                if v!=u and c[v] and D[u][v]==k:
                    d=list(c); d[v]+=k; d[u]=0; d=tuple(d)
                    if d not in seen: seen.add(d); st.append(d)
    return fin,len(seen)
def check_allv(cert):
    h,t=cert['h'],cert['t']; n=2**(h+1)-1; r=2**t
    assert 0<=t<=h
    C={v:1 for v in range(1,n+1)}
    replay(C,[tuple(m) for m in cert['moves']])
    assert C[r]==n and all(C[v]==0 for v in range(1,n+1) if v!=r)
    return True
def main():
    a=sys.argv[1:]
    if a[0]=='asym':
        eps,V,N=check_asym(); print(f"STEP THEOREM hypotheses verified exactly: eps={eps}, V={V}, N={N}"); return
    if a[0]=='expandmix':
        for fn in a[1:]:
            h,top,nm=check_expand_mix(fn); print(f"{fn}: weight {h}, expanded on T_{top}: {nm} explicit moves replayed OK, population as claimed")
        return
    if a[0]=='small':
        for h in range(0,4):
            fin,ns=brute(h); print(f"T_{h}: solvable target depths = {sorted(fin)} (exhaustive, {ns} reachable configurations)")
        return
    if a[0]=='allv':
        got={}
        for f in sorted(glob.glob('certs_allv/h*_t*.json')):
            c=json.load(open(f)); check_allv(c); got.setdefault(c['h'],[]).append(c['t'])
        for h in sorted(got): print(f"T_{h}: explicit solutions replayed for target depths {sorted(got[h])}"+("  (ALL depths)" if sorted(got[h])==list(range(h+1)) else ""))
        return
    if a[0]=='direct': print(check_direct(json.load(open(a[1]))))
    elif a[0]=='shave': print(check_shave(json.load(open(a[1]))))
    elif a[0]=='expand': print(check_expand(json.load(open(a[1]))))
    elif a[0]=='all':
        EXP=int(a[1]) if len(a)>1 else 14
        quiet='quiet' in a
        solved={0:'trivial (single vertex)'}
        for f in sorted(glob.glob('certs/direct_h*.json')):
            c=json.load(open(f)); check_direct(c); solved[c['h']]=f'explicit solution replayed ({f})'
        sh={}
        for f in glob.glob('certs/shave_h*_K*.json'):
            c=json.load(open(f)); check_shave(c); sh.setdefault(c['h'],[]).append((c['K'],f,c))
        nexp=0
        for h in sorted(sh):
            for K,f,c in sorted(sh[h],key=lambda t:t[0]):
                if h<=EXP: check_expand(c); nexp+=1
                r=h-K-1
                if h not in solved and r in solved: solved[h]=f'shave K={K} ({f}) -> T_{r}'
        states,nb,nm=load_states()
        best={}
        for (v,lev,vec) in states:
            if lev<=v and (v not in best or lev<best[v][0]): best[v]=(lev,vec)
        for h in sorted(best):
            if h not in solved and h-4 in solved: solved[h]=f'K=3 state at level {best[h][0]} (base/mix certificate) -> T_{h-4}'
        H=3
        while H+1 in solved: H+=1
        if not quiet:
            for h in sorted(solved): print(h,solved[h])
        print(f"K=3 states verified: {nb} from shave certificates (certs_state/), {nm} from mix certificates (mixc/)")
        print(f"shave certificates checked: {sum(len(v) for v in sh.values())}; expanded+replayed on the real tree (h<={EXP}): {nexp}")
        missing=[h for h in range(max(solved)+1) if h not in solved]
        print("ROOT SOLVABLE VERIFIED BY CERTIFICATES for h in {0,1} and every h with 3 <= h <=",H,"; missing below max:",missing)
        # hypotheses of the Step Theorem and its base range
        from fractions import Fraction as Fr
        eps,V,N=check_asym(verbose=not quiet)
        bad=[]
        for v in range(V,2*V+8):
            ok=False
            for (vv,lev,vec) in states:
                if vv!=v or 4*lev>v+16: continue
                tot=sum(vec)
                if all(abs(4*x-tot)*eps.denominator<=4*tot*eps.numerator for x in vec): ok=True; break
            if not ok: bad.append(v)
        print(f"good states (level <= v/4+4, every kind fraction within {eps} of 1/4) verified for every v in [{V},{2*V+7}]:", "YES" if not bad else f"NO, missing {bad[:10]}")
        if not bad and H>=2*V+7 and missing==[2]:
            print("=> by the Step Theorem (proof.md, Theorem 7.2) a good K=3 state exists for every weight v >=",V)
            print("=> THE ROOT OF T_h IS SOLVABLE FOR EVERY h >= 3 (and h = 0, 1; not h = 2)")
if __name__=="__main__": main()
