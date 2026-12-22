"""The existence-without-uniqueness statement depends on the 2020 convention (whole code is a trunk).
Under the dissertation's convention (Def 3.1.1: proper trunks pull back to proper trunks, so an
output neuron may be always absent but never always present) it fails.  See extensions.md.
Part 1 checks the explicit example literally.  Part 2 applies the criterion in extensions.md to every
finite intersection-complete code (= finite meet-semilattice) with at most N words."""
import sys, itertools as it
from recheck import patterns, bits

def W(s): return sum(1<<(int(c)-1) for c in s)
C=[W(s) for s in ('','1','2','3','4','5','123','145')]
name={W(s):s or '0' for s in ('','1','2','3','4','5','123','145')}
assert all(a&b in C for a in C for b in C)
def proper(code,n): return {frozenset(c for c in code if s&c==s) for s in range(1,1<<n)}|{frozenset()}
def proper_morphism(f,A,B): return all(frozenset(x for x in f if f[x] in T) in A for T in B)

# source: triangles 0,1,2 and 0,1,3 sharing the edge 0,1
X=sorted({s for F in (0b0111,0b1011) for s in range(16) if s&F==s})
def mk(tests): return {x:sum(1<<j for j,t in enumerate(tests) if t&x==t) for x in X}
g1=mk([0b0011,0b0101,0b0110,0b1001,0b1010])
g2=mk([0b0011,0b0101,0b0110,0b1010,0b1001])
def pats(g):
    out=[]
    for v in range(4):
        p=set()
        for c in C:
            T=[x for x in X if g[x]&c==c]; m=T[0]
            for t in T: m&=t
            assert m in T
            if m>>v&1: p.add(c)
        out.append(frozenset(p))
    return out
P=[p for p in patterns(C) if p and 0 not in p]
def separating(G,C): return all(any(x in p and y not in p for p in G) for x in C for y in C if x&y!=x)
def universal(P,C): return [q for q in P if not separating([p for p in P if not q<=p],C)]
def exists(C):
    P=[p for p in patterns(C) if p and min(C) not in p]; Q=universal(P,C)
    return all(set().union(*[q for q in Q if q<=p])==set(p) for p in P)

def part1():
    for g in (g1,g2):
        assert set(g.values())==set(C) and proper_morphism(g,proper(X,4),proper(C,5))
        print('presentation patterns:',[sorted(name[c] for c in p) for p in pats(g)])
    good=[p for p in P if W('1') in p and W('2') not in p]
    print('proper patterns containing 1 and not 2:',[sorted(name[c] for c in p) for p in good])
    for p in good:
        assert not (any(p<=q for q in pats(g1)) and any(p<=q for q in pats(g2)))
    print('none lies inside a pattern of both presentations: no weakly terminal presentation exists')
    assert not exists(C)

def semilattices(N):
    """as families of principal ideals (bitmasks on element labels), up to isomorphism"""
    def canon(S):
        # invariant colouring then permutations inside colour classes
        n=len(S); el=range(n); leq=[[S[i]>>j&1 for j in el] for i in el]
        col=[(sum(leq[i]),sum(leq[j][i] for j in el)) for i in el]
        for _ in range(3):
            raw=[(col[i],tuple(sorted(col[j] for j in el if leq[i][j])),tuple(sorted(col[j] for j in el if leq[j][i]))) for i in el]
            order={c:k for k,c in enumerate(sorted(set(raw)))}; col=[(order[r],0) for r in raw]
        cl={}
        for i in el: cl.setdefault(col[i],[]).append(i)
        best=None
        for ps in it.product(*[it.permutations(cl[c]) for c in sorted(cl)]):
            o=[i for p in ps for i in p]
            m=tuple(leq[i][j] for i in o for j in o)
            if best is None or m<best: best=m
        return best
    level=[[1]]; yield level
    for n in range(1,N):
        seen=set(); nxt=[]
        for S in level:
            for D in range(1,1<<n,2):
                if all(S[i]&D==S[i] for i in bits(D)) and all(D&s in S for s in S):
                    T=S+[D|1<<n]; k=canon(T)
                    if k not in seen: seen.add(k); nxt.append(T)
        level=nxt; yield level

if __name__=='__main__':
    part1()
    for n,lev in enumerate(semilattices(int(sys.argv[1]) if len(sys.argv)>1 else 7),1):
        bad=[S for S in lev if not exists(S)]
        print(f'{n} words: {len(lev)} codes, {len(bad)} with no weakly terminal presentation under the proper-trunk convention')
        for S in bad[:4]: print('   e.g.',[''.join(str(b) for b in bits(s&~1)) or '0' for s in S])
