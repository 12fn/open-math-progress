"""Exact canonical value of the colored graph-deletion game P_n, own code."""
import sys
from functools import lru_cache
from cgt import *

def pn_graph(n):
    col, adj = {}, {}
    def v(name, c): col[name]=c; adj[name]=set()
    def e(a,b): adj[a].add(b); adj[b].add(a)
    prev=None
    for i in range(n):
        for L,c in zip("ABCDE","XXXOO"): v((L,i),c)
        e(("A",i),("B",i)); e(("B",i),("C",i)); e(("C",i),("D",i)); e(("B",i),("E",i))
        if prev: e(prev,("A",i))
        prev=("D",i)
    return col, adj

def value_fn(col, adj):
    @lru_cache(maxsize=None)
    def comp_val(S):  # S frozenset, connected
        L, R = [], []
        for v in S:
            rest = S - {v} - adj[v]
            g = pos_val(rest)
            (L if col[v]=="X" else R).append(g)
        return canon(G(L, R))
    @lru_cache(maxsize=None)
    def pos_val(S):
        left=set(S); g=ZERO
        while left:
            s=left.pop(); c={s}; st=[s]
            while st:
                x=st.pop()
                for y in adj[x]:
                    if y in left: left.discard(y); c.add(y); st.append(y)
            g=add(g, comp_val(frozenset(c)))
        return g
    return pos_val

if __name__=="__main__":
    # sanity
    assert eq(add(u(1),u(1)), ONE); 
    star=G([ZERO],[ZERO]); assert eq(add(star,star),ZERO) and not le(star,ZERO) and not le(ZERO,star)
    for n in range(0, int(sys.argv[1])+1):
        col, adj = pn_graph(n)
        val = value_fn(col, adj)(frozenset(col))
        target = dyadic(2**n - 1, n+1)   # 1/2 - 2^-(n+1) = (2^n - 1)/2^(n+1)
        print(n, "P_n == 1/2 - 2^-(n+1):", eq(val, target), "canonical:", show(val) if n<4 else "...", flush=True)
