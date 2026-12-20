# Independent check of cert/tiles.txt and cert/all.txt
import sys
T=[(0,0),(1,0),(2,0),(3,0),(4,0),(1,1),(2,1)]
def norm(c):
    mx=min(x for x,y in c); my=min(y for x,y in c)
    return frozenset((x-mx,y-my) for x,y in c)
orients=set()
for sx in (1,-1):
    for sy in (1,-1):
        for sw in (0,1):
            orients.add(norm([((y if sw else x)*sx,(x if sw else y)*sy) for x,y in T]))
print("distinct orientations of T:",len(orients))
def board(W,w): return {(x,y) for x in range(W) for y in range(W) if x<w or y<w}
B=board(33,21); print("board cells",len(B))
def read(fn):
    out=[]
    for line in open(fn):
        v=list(map(int,line.split()))
        if not v: continue
        assert len(v)==14
        out.append([(v[2*i],v[2*i+1]) for i in range(7)])
    return out
def check(tiles):
    seen=set()
    for t in tiles:
        assert len(set(t))==7
        assert norm(t) in orients, t
        for c in t:
            assert c in B, c
            assert c not in seen, c
            seen.add(c)
    assert seen==B
    return frozenset(frozenset(t) for t in tiles)
t1=read("../cert/tiles.txt"); assert len(t1)==135; P1=check(t1); print("tiles.txt OK")
alls=read("../cert/all.txt"); assert len(alls)==24*135
parts=[check(alls[i*135:(i+1)*135]) for i in range(24)]
assert len(set(parts))==24; print("all.txt: 24 distinct valid tilings")
assert P1 in parts
refl=lambda P: frozenset(frozenset((y,x) for x,y in t) for t in P)
S=set(parts)
assert all(refl(P) in S and refl(P)!=P for P in parts); print("closed under diagonal reflection, no fixed points -> 12 classes")
