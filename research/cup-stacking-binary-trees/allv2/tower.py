# SEARCH CODE (untrusted): "tower" integer program for Z(m, l, c).
# Symmetric level game on the whole of T_m (K=3 blocks at the bottom, then one apex vertex per level), followed by the tail.
# A solution is expanded into an explicit move list and written as a direct certificate zc/z_m{m}_l{l}_c{c}.json
# (check.py only replays the move list; nothing here is trusted).
import sys, os, json, time, pickle
from ortools.sat.python import cp_model
HERE=os.path.dirname(os.path.abspath(__file__))
_P={}
def blocks(K):
    if K not in _P: _P[K]=pickle.load(open(os.path.join(HERE,f"../blocks{K}.pkl"),"rb"))
    return _P[K]
def depth(v): return v.bit_length()-1
def dist(a,b):
    d=0
    while a!=b:
        if a>b: a>>=1
        else: b>>=1
        d+=1
    return d
def shift(x,v):
    d=depth(x); return (v<<d)+(x-(1<<d))
def solve(m,l,c,K=3,kmax=4,tl=60,workers=2,amax=6):
    """returns plan dict or 'INFEASIBLE'/'UNK'. Base: one block population for every block (L0=K)."""
    w=m+c; P=blocks(K)
    if m<K: return 'INFEASIBLE'
    opts=[p for p in P if all(a+j<=w for a,j in p)]
    M=cp_model.CpModel()
    co={o:M.NewBoolVar('') for o in opts}
    M.AddExactlyOne(co.values())
    cur={}
    for o in opts:
        for t in set(o): cur.setdefault(t,[]).append(co[o]*o.count(t))
    cur={t:sum(v) for t,v in cur.items()}        # population of one block (includes the block root, height K)
    U={}; NA={}; SA={}; DA={}
    def apex_phase(L,cur,mult):
        # cur: expressions for the population below the apex (already multiplied); apex of height L arrives with 1 cup
        BIG=2**(min(L,m)+2)
        n={}
        for i in range(0,L):
            t=(L-i,i)
            if t in cur:
                n[i]=M.NewIntVar(0,amax,''); NA[L,i]=n[i]
        new=dict(cur)
        for i,v in n.items():
            t=(L-i,i); new[t]=new[t]-v
        for i,v in n.items(): M.Add(new[(L-i,i)]>=0)
        size=1+sum((L-i)*v for i,v in n.items())
        bmax=w-L
        if bmax<1: return None
        s={b:M.NewBoolVar('') for b in range(1,bmax+1)}
        M.AddExactlyOne(s.values()); M.Add(sum(b*v for b,v in s.items())==size)
        for b,v in s.items(): SA[L,b]=v
        # apex may move down onto an object at height j=L-b
        for b,v in s.items():
            j=L-b
            if j<0:
                new[(b,L)]=new.get((b,L),0)+v; continue
            ds=[]
            for (b2,j2) in list(cur):
                if j2==j and b2+b+j<=w:
                    d=M.NewBoolVar(''); DA[L,b,(b2,j)]=d; ds.append(d)
                    new[(b2,j)]=new[(b2,j)]-d
                    new[(b2+b,j)]=new.get((b2+b,j),0)+d
            if ds: M.Add(sum(ds)<=v)
            new[(b,L)]=new.get((b,L),0)+v-sum(ds)
        for t,e in new.items():
            if t in cur: M.Add(e>=0)
        return new
    for L in range(K+1,m+1):
        BIG=2**(L+2)
        rec={}; mov={}; cre={}
        for (b,j) in cur:
            for i in range(0,L):
                a=2*L-j-i
                if a<1 or (a,i) not in cur: continue
                for k in range(1,kmax+1):
                    if b+k*a+j>w: continue
                    u=M.NewIntVar(0,BIG,''); U[L,(b,j),i,k]=u
                    rec.setdefault((b,j),[]).append(u); mov.setdefault((a,i),[]).append(k*u); cre.setdefault((b+k*a,j),[]).append(u)
        new={}
        for t in set(cur)|set(cre):
            base=cur.get(t,0)
            used=sum(rec.get(t,[]))+sum(mov.get(t,[]))
            if t in rec or t in mov: M.Add(used<=base)
            v=M.NewIntVar(0,BIG*8,''); M.Add(v==2*(base-used+sum(cre.get(t,[])))); new[t]=v
        cur=apex_phase(L,new,2)
        if cur is None: return 'INFEASIBLE'
    for L in range(m+1,m+l+1):
        cur=apex_phase(L,cur,1)
        if cur is None: return 'INFEASIBLE'
    for (a,j),e in cur.items():
        if a+j!=w: M.Add(e==0)
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=tl; S.parameters.num_workers=workers
    st=S.Solve(M)
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return 'INFEASIBLE' if st==cp_model.INFEASIBLE else 'UNK'
    return {'m':m,'l':l,'c':c,'K':K,'block':[o for o in opts if S.Value(co[o])][0],
            'U':{k:S.Value(v) for k,v in U.items() if S.Value(v)},
            'NA':{k:S.Value(v) for k,v in NA.items() if S.Value(v)},
            'SA':{k:1 for k,v in SA.items() if S.Value(v)},
            'DA':{k:1 for k,v in DA.items() if S.Value(v)}}
def expand(plan):
    """explicit moves in host coordinates (sink 1, g = 2^c, tail 2^(c-1)..2^(c-l)); final jumps to the sink included"""
    m,l,c,K=plan['m'],plan['l'],plan['c'],plan['K']; P=blocks(K); out=[]
    bm=[tuple(x) for x in P[plan['block']]]
    def apex(L,v,pool):
        size=1
        for (L2,i),n in plan['NA'].items():
            if L2!=L: continue
            for _ in range(n):
                x=pool[(L-i,i)].pop(); out.append((x,v)); size+=L-i
        assert plan['SA'].get((L,size))==1
        tgt=[k for k in plan['DA'] if k[0]==L and k[1]==size]
        if tgt:
            (_,b,(b2,j))=tgt[0]
            y=pool[(b2,j)].pop(); out.append((v,y)); pool.setdefault((b2+b,j),[]).append(y)
        else:
            pool.setdefault((size,L),[]).append(v)
    def build(v,L):
        if L==K:
            pos={x:1 for x in range(1,2**(K+1))}
            for a,b in bm:
                assert pos[a]>0 and pos[b]>0 and dist(a,b)==pos[a]; pos[b]+=pos[a]; pos[a]=0
                out.append((shift(a,v),shift(b,v)))
            pool={}
            for x,n in pos.items():
                if n: pool.setdefault((n,K-depth(x)),[]).append(shift(x,v))
            return pool
        A=build(2*v,L-1); B=build(2*v+1,L-1)
        done=[]
        for (L2,(b,j),i,k),u in plan['U'].items():
            if L2!=L: continue
            a=2*L-i-j
            for S_,R_ in ((A,B),(B,A)):
                for _ in range(u):
                    r=R_[(b,j)].pop()
                    for _ in range(k): out.append((S_[(a,i)].pop(),r))
                    done.append((R_,(b+k*a,j),r))
        for R_,t,r in done: R_.setdefault(t,[]).append(r)
        for t,lst in B.items(): A.setdefault(t,[]).extend(lst)
        apex(L,v,A)
        return A
    g=1<<c
    pool=build(g,m)
    for i in range(1,l+1):
        apex(m+i,g>>i,pool)
    for (a,j),lst in pool.items():
        for x in lst: out.append((x,1))
    return out
def replay_ok(m,l,c,moves):
    V=[2**(c-i) for i in range(1,l+1)]
    for d in range(m+1): V+=list(range(2**(c+d),2**(c+d)+2**d))
    pos={v:1 for v in V}; pos[1]=1
    for u,v in moves:
        if pos.get(u,0)<1 or pos.get(v,0)<1 or u==1 or dist(u,v)!=pos[u]: return False
        pos[v]+=pos[u]; pos[u]=0
    return pos[1]==1+len(V)
def attempt(m,l,c,tl,workers=2):
    fn=f"zc/z_m{m}_l{l}_c{c}.json"
    if os.path.exists(fn) or (l==1 and os.path.exists(f"xc/x_m{m}_c{c}.json")): return 'cached'
    r=solve(m,l,c,tl=tl,workers=workers)
    if isinstance(r,str): return r
    mv=expand(r)
    if not replay_ok(m,l,c,mv): return 'EXPANSION-BUG'
    json.dump({'m':m,'l':l,'c':c,'moves':[list(a) for a in mv],'how':'tower'},open(fn,'w'))
    return 'OK'
if __name__=="__main__":
    tl=float(sys.argv[1])
    for spec in sys.argv[2:]:
        ms,ls,cs=spec.split(':')
        rng=lambda s: range(int(s.split('-')[0]),int(s.split('-')[-1])+1)
        for c in rng(cs):
            for m in rng(ms):
                for l in rng(ls):
                    if c<l+1: continue
                    t0=time.time(); print(m,l,c,attempt(m,l,c,tl),f"{time.time()-t0:.0f}s",flush=True)
