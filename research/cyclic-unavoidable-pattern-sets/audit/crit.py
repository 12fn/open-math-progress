import itertools, random, sys, networkx as nx
from fractions import Fraction as Fr
def st(w): return tuple(1+sum(x<y for x in w) for y in w)
class Sys:
    def __init__(s,k):
        s.k=k; s.d=k-1
        s.pats=list(itertools.permutations(range(1,k+1)))
        s.reps=[(1,)+t for t in itertools.permutations(range(2,k+1))]
        s.V=list(itertools.permutations(range(1,k)))
        s.pre={w:st(w[:-1]) for w in s.pats}; s.suf={w:st(w[1:]) for w in s.pats}
        # up[w][r] = least rank r' (1..d, or d+1 impossible) of suffix letter >= prefix letter of rank r
        s.up={};s.dn={}
        for w in s.pats:
            P=sorted(w[:-1]);S=sorted(w[1:])
            s.up[w]=[None]+[next((i+1 for i,x in enumerate(S) if x>=p),k) for p in P]
            s.dn[w]=[None]+[next((i+1 for i,x in reversed(list(enumerate(S))) if x<=p),0) for p in P]
    def code(s,c): return {r[int(i):]+r[:int(i)] for r,i in zip(s.reps,c)}
    def comps(s,forb):
        G=nx.MultiDiGraph();G.add_nodes_from(s.V)
        for w in s.pats:
            if w not in forb:G.add_edge(s.pre[w],s.suf[w],w=w)
        for C in nx.strongly_connected_components(G):
            E=[w for w in s.pats if w not in forb and s.pre[w] in C and s.suf[w] in C]
            yield C,E
    def solve(s,C,E,sign,wit=False):
        # least (sign=+1) / greatest (sign=-1) solution, sweeping (Gauss-Seidel); with witness realisations if asked
        k=s.k;d=s.d; r={x:1 if sign>0 else d for x in C}
        W={x:(x,[Fr(v) for v in x]) for x in C} if wit else None
        ch=True
        while ch:
            ch=False
            for w in E:
                x,y=s.pre[w],s.suf[w]
                need=(s.up if sign>0 else s.dn)[w][r[x]]
                if (need>r[y]) if sign>0 else (need<r[y]):
                    if wit:
                        seq=W[x][1]; m0=seq[:d]
                        new=place(seq,w,d,sign)
                        seq2=seq+[new]
                        if need==(k if sign>0 else 0): return None,seq2
                        W[y]=(W[x][0],seq2)
                    elif need in(0,k): return None,None
                    r[y]=need; ch=True
        for w in E:
            a=sorted(w[:-1])[r[s.pre[w]]-1]; b=sorted(w[1:])[r[s.suf[w]]-1]
            assert (b>=a) if sign>0 else (b<=a)
        return r,None
def place(seq,w,d,sign):
    last=seq[-d:]; o=sorted(last); rk=w[-1]  # new value has rank rk among the d+1
    lo=o[rk-2] if rk>=2 else None; hi=o[rk-1] if rk<=d else None
    M=min(seq[:d]) if sign>0 else max(seq[:d])
    if sign>0 and (lo is None or lo<M): hi=M if hi is None else min(hi,M)
    if sign<0 and (hi is None or hi>M): lo=M if lo is None else max(lo,M)
    return fresh(seq,lo,hi)
def fresh(used,lo,hi):
    if lo is None and hi is None: return Fr(0)
    if lo is None: return min([x for x in used]+[hi])-1
    if hi is None: return max([x for x in used]+[lo])+1
    b=min([x for x in used if x>lo]+[hi]); return (lo+b)/2
def ext(S,C,E,seq,target,sign):
    # prolong inside component to vertex target keeping separation
    d=S.d;G=nx.MultiDiGraph();G.add_nodes_from(C)
    for w in E:G.add_edge(S.pre[w],S.suf[w],w=w)
    p=nx.shortest_path(G,st(seq[-d:]),target)
    for a,b in zip(p,p[1:]): seq=seq+[place(seq,next(iter(G[a][b].values()))['w'],d,sign)]
    return seq
def circle(S,C,E):
    d=S.d
    _,dn=S.solve(C,E,1,True); _,up=S.solve(C,E,-1,True)
    dn=ext(S,C,E,dn,st(up[:d]),1); up=ext(S,C,E,up,st(dn[:d]),-1)
    assert max(dn[-d:])<min(dn[:d]) and min(up[-d:])>max(up[:d])
    # map: A = d+1..2d in type of dn start; B=1..d in type of up start
    Ab=[x+d for x in st(dn[:d])];Bb=list(st(up[:d]))
    used=[Fr(x) for x in Ab+Bb]
    def embed(seq,X,Y):
        m={seq[i]:Fr(X[i]) for i in range(d)}; m.update({seq[-d+i]:Fr(Y[i]) for i in range(d)})
        out=[]
        for v in seq[d:-d]:
            ks=sorted(m); lo=max([m[x] for x in ks if x<v],default=None); hi=min([m[x] for x in ks if x>v],default=None)
            n=fresh(used,lo,hi); m[v]=n; used.append(n); out.append(n)
        return out
    c=[Fr(x) for x in Ab]+embed(dn,Ab,Bb)+[Fr(x) for x in Bb]+embed(up,Bb,Ab)
    assert len(set(c))==len(c)
    return st(c)
def decide(S,forb,build=False):
    """returns (unavoidable?, certs or circle)"""
    cert=[]
    for C,E in S.comps(forb):
        if not E: cert.append((C,0,None)); continue
        for sg in (1,-1):
            r,_=S.solve(C,E,sg)
            if r: cert.append((C,sg,r)); break
        else: return False,(circle(S,C,E) if build else None,len(C))
    return True,cert
def windows(h,k): n=len(h);return {st([h[(i+j)%n] for j in range(k)]) for i in range(n)}
