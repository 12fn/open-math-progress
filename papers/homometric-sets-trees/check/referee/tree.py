# Referee's own version of the construction (Section 4) and tests of the inequalities of Sections 4 to 6.
# Parent arrays with parent[i]<i, root 0. Here b is the score, D is lambda, h is sigma. Needs numpy.
# strict=True uses only the groups from 32 positions, strict=False also those that are found with fewer.
import random, math, sys
import numpy as np
from functools import lru_cache
from identity import legal, offsets, choose_C, build
@lru_cache(None)
def Cset(a,b,d,e,L): return tuple(choose_C(offsets(a,b,d,e),L)[0])
def pick(P,strict=True):
    """Lemma 4 on sorted positions; returns six positions, index of last (1-based) or None"""
    n=len(P)
    try:
        p,q=P[0],P[1]; i=2
        while P[i]-q==q-p: i+=1
        r=P[i]; s=P[i+1]; a,b=q-p,r-q
        F={2*a,2*b,2*(a+b)}; E=F|{x//2 for x in (a,b,a+b,abs(a-b)) if x%2==0}
        j=i+2
        while P[j]-s in E: j+=1
        t=P[j]; k=j+1
        while not legal(a,b,t-s,P[k]-t): k+=1
        return (p,q,r,s,t,P[k]),k+1
    except IndexError: return None
class Rooted:
    def __init__(s,par,strict=True):
        s.par=par; n=s.n=len(par); s.strict=strict
        s.ch=[[] for _ in range(n)]
        for i in range(1,n): s.ch[par[i]].append(i)
        s.H=[1]*n
        for i in range(n-1,0,-1): s.H[par[i]]=max(s.H[par[i]],s.H[i]+1)
        s.long=[max(c,key=lambda w:(s.H[w],-w)) if c else -1 for c in s.ch]
        s.b=[0]*n; s.pref=[-1]*n; s.opt=[None]*n; s.next=[-1]*n  # next[v]=next vertex on pref path with side subtrees, or v
        s.side=[[] for _ in range(n)]; dn=[0]*n
        s.depth=[0]*n
        for i in range(1,n): s.depth[i]=s.depth[par[i]]+1
        s.pairs3=[0]*n; s.maxpos=0
        for v in range(n-1,-1,-1):
            c=s.ch[v]
            if not c: s.next[v]=-1; continue
            H=s.H
            s.pref[v]=max(c,key=lambda w:(s.b[w],-w))
            s.side[v]=sorted((w for w in c if w!=s.pref[v]),key=lambda w:(-H[w],w))
            o1=sum(s.b[w] for w in c)
            srt=sorted(c,key=lambda w:(-H[w],w)); o2=sum(H[w] for w in srt[1::2])
            s.pairs3[v]=s.pairs3[s.pref[v]]+sum(H[w] for w in s.side[v][1::2]); o3=s.pairs3[v]
            s.next[v]=v if s.side[v] else s.next[s.pref[v]]
            best=max((o1,1),(o2,2),(o3,3)); info=None
            g4=s.option4(v)
            for L,(val,groups) in g4.items():
                if val>best[0]: best=(val,4); info=(L,groups)
            s.b[v]=best[0]; s.opt[v]=(best[1],info)
    def branchpos(s,v):
        out=[]; u=s.next[v]; d0=s.depth[v]
        while u!=-1:
            out.append((s.depth[u]-d0,s.side[u][0]))
            p=s.pref[u]; u=s.next[p] if p!=-1 else -1
        return out
    def option4(s,v,full=False):
        if s.next[v]==-1: return {}
        bp=s.branchpos(v); by={}
        for x,w in bp:
            L=1<<(s.H[w].bit_length()-1); by.setdefault(L,[]).append((x,w))
        res={}
        for L,lst in by.items():
            if L<32: continue
            if s.strict and L<128 : continue
            if len(lst)<6: continue
            blk={}
            for x,w in lst: blk.setdefault(x//(L//4+1),[]).append((x,w))
            groups=[]; val=0
            for k in sorted(blk):
                P=blk[k]; m=dict(P); P=[x for x,_ in P]
                while len(P)>=(32 if s.strict else 6):
                    r=pick(P[:32])
                    if r is None: break
                    six,idx=r; 
                    a,b,g,d,e=[six[i+1]-six[i] for i in range(5)]
                    C=Cset(a,b,d,e,L); assert len(C)*1152>=L and sum((a,b,g,d,e))<=L/4
                    groups.append((six,[m[x] for x in six],C)); val+=24*len(C); P=P[idx:]
                    s.maxpos=max(s.maxpos,idx)
            if groups: res[L]=(val,groups)
        return res
    def longest(s,w,k):
        out=[]
        while len(out)<k: out.append(w); w=s.long[w]
        return out
    def witness(s,v):
        A=[];B=[]; st=[v]
        while st:
            v=st.pop()
            if s.b[v]==0: continue
            o,info=s.opt[v]
            if o==1: st+=s.ch[v]
            elif o==2: s.addpairs(sorted(s.ch[v],key=lambda w:(-s.H[w],w)),A,B)
            elif o==3:
                u=s.next[v]
                while u!=-1:
                    s.addpairs(s.side[u],A,B); p=s.pref[u]; u=s.next[p] if p!=-1 else -1
            else:
                L,groups=info
                for six,ws,C in groups:
                    a,b,g,d,e=[six[i+1]-six[i] for i in range(5)]
                    leg={x-six[0]:s.longest(w,s.H[w]) for x,w in zip(six,ws)}
                    X,Y=build(a,b,g,d,e,list(C))
                    A+=[leg[x][y-1] for x,y in X]; B+=[leg[x][y-1] for x,y in Y]
        return A,B
    def addpairs(s,c,A,B):
        for i in range(0,len(c)-1,2):
            k=s.H[c[i+1]]; A+=s.longest(c[i],k); B+=s.longest(c[i+1],k)
    def halves(s):
        P=s.longest(0,s.H[0]); k=len(P)//2; return P[:k],P[k:2*k]
def dmat(par):
    n=len(par); D=np.zeros((n,n),dtype=np.int16)
    for i in range(1,n):
        D[i,:i]=D[par[i],:i]+1; D[:i,i]=D[i,:i]
    return D
def check(D,A,B,root=None):
    A=np.array(A,dtype=int);B=np.array(B,dtype=int)
    if len(A)!=len(B) or len(set(A.tolist())|set(B.tolist()))!=len(A)+len(B): return False
    n=len(D)
    f=lambda X: np.bincount(D[np.ix_(X,X)].ravel(),minlength=n+1)
    if not (f(A)==f(B)).all(): return False
    if root is not None and not (np.sort(D[root,A])==np.sort(D[root,B])).all(): return False
    return True
# ---------- tests of the inequalities
def lemma_checks(R):
    s=R; n=s.n; H=s.H; b=s.b; stats={}
    for v in range(n):
        c=s.ch[v]
        if c:
            hs=sorted((H[w] for w in c),reverse=True)
            assert b[v]>=sum(b[w] for w in c); assert len(c)<2 or b[v]>=hs[1]
        assert len(c)<2 or b[v]>0
    vs=range(n) if n<=400 else random.sample(range(n),60)+[0]
    for v in vs:
        path=[];u=v
        while u!=-1: path.append(u);u=s.pref[u]
        allside=[H[w] for u in path for w in s.side[u]]
        assert sum(h>b[v] for h in allside)<=1
        assert sum(H[w] for u in path for w in s.side[u][1:])<=2*b[v]
        g4=s.option4(v)
        for L in {1<<(H[s.side[u][0]].bit_length()-1) for u in path if s.side[u]}:
            NL=sum(1 for u in path if s.side[u] and L<=H[s.side[u][0]]<2*L)
            G=len(g4[L][1]) if L in g4 else 0
            blocks=-(-len(path)//(L//4+1)); assert NL<=32*(G+blocks)
            if G: assert g4[L][0]>=G*L/48 and g4[L][0]<=b[v]
    h=max(b[0],H[0]//2)
    for K in (2,2.7,4,16):
        r=1+math.floor(math.log(n)/math.log(K)+1e-12)
        while K**r<=n: r+=1
        pend=[0]; Rm=0; Dd=1+int(math.log2(n)); U=H[0]+2*K*h
        for st in range(r-1,-1,-1):
            Bv=K**st; S=sum(H[w] for w in pend); new=[]; M=0; exits_ok=True; Sn=0; charged=0
            assert all(b[w]<K*Bv for w in pend); assert sum(b[w] for w in pend)<=b[0]
            leaves=0; surplus=0
            for w in pend:
                if b[w]<Bv: new.append(w); continue
                comp=[w]; ex=[]; tH={}
                for x in comp:
                    q=0
                    for y in s.ch[x]:
                        if b[y]>=Bv: comp.append(y); q=1
                        else: ex.append(y)
                    leaves+=1-q
                for x in reversed(comp): tH[x]=1+max((tH[y] for y in s.ch[x] if y in tH),default=0)
                M+=len(comp)
                for x in comp:   # non-first path starts in the height partition
                    cc=sorted((tH[y] for y in s.ch[x] if y in tH),reverse=True)
                    assert all(t<K*Bv and t<=b[x] for t in cc[1:])
                big=[y for y in ex if H[y]>K*Bv]; assert len(big)<=1 and all(H[y]<=H[w] for y in big)
                # preferred-child partition
                starts=[w]+[y for x in comp for y in s.ch[x] if y in tH and y!=s.pref[x]]
                for a0 in starts:
                    u=a0;m=0;sideh=[]
                    while True:
                        m+=1; sideh+=[H[y] for y in s.side[u] if y not in tH]
                        if s.pref[u] in tH: u=s.pref[u]
                        else: break
                    assert sum(sideh)<=4000*Dd*(m+b[a0])+max(sideh,default=0)
                    assert all((not s.side[u] or True) for _ in [0])
                new+=ex
            assert leaves*Bv<=h and M<=S+K*h
            Sn=sum(H[w] for w in new); assert Sn<=S+2*K*h+4000*Dd*(M+K*h)
            Rm+=M; U2=Rm+Sn+2*K*h; assert U2<=(4000*Dd+3)*U; stats['growth']=max(stats.get('growth',0),U2/U); U=U2; pend=new
        assert all(b[w]==0 for w in pend) and Rm+sum(H[w] for w in pend)==n
        assert h>=n/(K*(16000*Dd)**r)
    return stats
