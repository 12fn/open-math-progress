# independent plain-Python raw solver + examples from the text
import itertools, sys, networkx as nx
def parts(vs):
    if not vs: yield []; return
    f=vs[0]
    for p in parts(vs[1:]):
        for i in range(len(p)): yield p[:i]+[p[i]|{f}]+p[i+1:]
        yield p+[{f}]
def c(n,arcs):
    out=[set() for _ in range(n)]; adj=[set() for _ in range(n)]
    for u,v in arcs: out[u].add(v); adj[u].add(v); adj[v].add(u)
    best=n
    for p in parts(list(range(n))):
        if len(p)<best and all(not(adj[v]&B) for B in p for v in B) and all(not out[v] or any(B<=out[v] for B in p) for v in range(n)): best=len(p)
    return best
if __name__=='__main__':
    for name,E in [("P5",[(0,1),(1,2),(2,3),(3,4)])]+[("spider",[(0,1),(1,2),(1,3),(3,4)])]:
        for o in itertools.product((0,1),repeat=4):
            a=[(u,v) if x==0 else (v,u) for x,(u,v) in zip(o,E)]; b=[(v,u) for u,v in a]
            if c(5,a)<c(5,b): print("reversal gap",name,a,c(5,a),c(5,b))
    print("example 0..5 + 6: ",c(7,[(0,1),(2,1),(2,3),(4,3),(4,5),(2,6)]),c(7,[(0,1),(1,2),(2,3),(3,4),(4,5),(2,6)]), "P6",c(6,[(0,1),(2,1),(2,3),(4,3),(4,5)]))
    print("C5 orientation",c(5,[(1,0),(4,0),(2,1),(2,3),(4,3)]))
