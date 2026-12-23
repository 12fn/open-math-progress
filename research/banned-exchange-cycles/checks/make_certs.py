"""Writes certificates.json (hand-entered data plus the mechanical subdivision). Not trusted: check_certs.py re-checks it."""
import json
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
def norm(c):
    k = c.index(min(c)); return list(c[k:]+c[:k])
def cert(name, before, after, i, banned=(), allowed=(), rest="free", kind="unique", **kw):
    return dict(name=name, before=before, after=after, owner=i, banned=[norm(list(c)) for c in banned],
                allowed=[norm(list(c)) for c in allowed], rest=rest, kind=kind, **kw)
P1 = ([[3,1],[2],[1,3],[2,1,0]], [[3,1],[0,2],[1,3],[2,1,0]], 0)
P2 = ([[3],[3,0],[1,0,3],[2,1]], [[2,3],[3,2,0],[1,0,3],[2,1]], 2)
def subdivide(P, r):
    """replace the arc 0->3 by 0->4->5->...->3 with r new agents"""
    path = [0]+list(range(4, 4+r))+[3]
    out = []
    for L in P[:2]:
        L = [list(l) for l in L]
        L[0] = [path[1] if o == 3 else o for o in L[0]]
        L += [[path[t+1]] for t in range(1, r+1)]
        out.append(L)
    return out[0], out[1], P[2], path[1:-1]
C = []
for r in range(0, 7):
    b, a, i, mid = subdivide(P1, r)
    C.append(cert(f"P1, arc 0->3 subdivided {r} times (banned cycle has length {4+r})", b, a, i,
      banned=[(0,*mid,3,2,1)], allowed=[(0,*mid,3,1), (0,*mid,3)], family="P1", r=r))
    b, a, i, mid = subdivide(P2, r)
    C.append(cert(f"P2, arc 0->3 subdivided {r} times (allowed cycle has length {4+r})", b, a, i,
      banned=[(1,3,2)], allowed=[(0,*mid,3,2,1)], family="P2", r=r))
C.append(cert("complete lists, only 0->1->2->0 banned", [[1,2,3],[2,3,0],[0,3,1],[0,1,2]], [[1,2,3],[2,3,0],[0,3,1],[1,0,2]], 1,
      banned=[(0,1,2)], rest="allowed"))
C.append(cert("one banned swap, n=5, best allotment falls", [[1,2],[0,4],[1],[4],[0,3]], [[1,2],[0,4],[3,1],[4],[0,3]], 3,
      banned=[(0,1)], rest="allowed", kind="best"))
C.append(cert("one banned swap, n=4, worst allotment falls", [[1,2],[3],[1],[0]], [[1,2],[0,3],[1],[0]], 0,
      banned=[(0,1)], rest="allowed", kind="worst"))
C.append(cert("swaps only, n=4, worst allotment falls", [[1,3],[2,0],[3,1],[2]], [[1,3],[2,0],[3,1],[0,2]], 0,
      allowed=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)], rest="banned", kind="worst"))
C.append(cert("n=5, core never has two elements but RI fails", [[1,2],[3,0],[3,4],[1],[0,2]], [[1,2],[3,0],[3,4],[4,1],[0,2]], 4,
      allowed=[(0,1),(1,3),(2,4),(0,2,4),(2,3,4),(0,2,3,4)], rest="banned", kind="unique"))
json.dump(C, open("certificates.json", "w"), indent=1)
