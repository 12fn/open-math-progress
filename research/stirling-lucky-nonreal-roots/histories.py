"""Exhaust the gap codes at small orders to check the two general arguments."""
def audit(positions=(),spills=(),stack=()):
    k=len(positions)
    # Mark the surviving lucky pushes by the deterministic stack rule,
    # then check the height encoding of all intermediate prefixes.
    bound=1
    for i,(pos,first) in enumerate(positions):
        if i in stack:
            assert pos+1==first
            bound=pos+1
        else:
            bound+=1
        assert first<=bound
    if k==7:
        return 1
    total=0
    for j in range(1,2*k+2):
        g=j-1
        ok=True
        for r in range(k,0,-1):
            pos=positions[r-1][0]
            g-=min(2,max(0,g-pos+1))
            if g-(r-1)<j-1-k:
                ok=False
        assert ok==(not spills or j<=spills[0])
        t=sorted([j,j+1]+[i+2*(i>=j) for i in spills])[1:]
        total+=audit(positions+((j,t[0]),),t,stack+(k,) if ok else stack[:-1])
    return total
print(audit(),'complete histories and all their prefixes checked')
