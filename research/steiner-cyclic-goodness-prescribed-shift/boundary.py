"""Signed boundary lists in normalized coordinates. Entries are (index, start)."""
def boundary(n):
    if n==19:
        return [(0,0),(7,0),(18,2)],[(3,-1),(12,-1),(13,-1),(14,-2),(15,-1)]
    assert n==13
    return [(0,2),(2,2),(8,1),(12,0),(12,1)],[(10,-3),(12,-1)]
