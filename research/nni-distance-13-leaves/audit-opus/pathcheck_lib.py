def splits_of(t):
    # unrooted splits as frozensets of the side not containing 0 (0 attached at root)
    out=set()
    def rec(v):
        if isinstance(v,int): return frozenset([v])
        s=rec(v[0])|rec(v[1]); out.add(s); return s
    allv=rec(t)
    full=allv|{0}
    norm=set()
    for s in out|{frozenset([i]) for i in allv}:
        if 1<len(s)<12: norm.add(s)
    return frozenset(norm)
