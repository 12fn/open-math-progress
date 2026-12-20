# Independent audit code (Opus). Free Y hexomino, L(W,w) boards.
import sys, itertools
from pysat.formula import CNF
from pysat.card import CardEnc, EncType

BASE = [(0,0),(1,0),(2,0),(3,0),(4,0),(1,1)]
def orients():
    s=set()
    for refl in (False,True):
        for rot in range(4):
            pts=[]
            for x,y in BASE:
                if refl: x=-x
                for _ in range(rot): x,y=-y,x
                pts.append((x,y))
            mx=min(p[0] for p in pts); my=min(p[1] for p in pts)
            s.add(tuple(sorted((x-mx,y-my) for x,y in pts)))
    return sorted(s)
OR = orients()
assert len(OR)==8

def Lcells(W,w):
    return {(x,y) for x in range(W) for y in range(W) if x<w or y<w}

def candidates():
    out=[]
    for w in range(1,60):
        for W in range(w+1,2000):
            A=W*W-(W-w)**2
            if A>=1680: break
            if A%6: continue
            out.append((w,W))
    return out

def reid_ok(cells, n):
    # Reid coloring: each tile weighs +-2, so total must be == 2n mod 4
    tot=0
    for x,y in cells: tot += ((-1)**x + (-1)**y)
    tot//=2
    return (tot - 2*n) % 4 == 0

def placements(cells):
    P=[]
    for o in OR:
        for (cx,cy) in cells:
            # anchor offset so every placement enumerated once: translate o by (tx,ty)
            pass
    seen=set()
    xs=[c[0] for c in cells]; ys=[c[1] for c in cells]
    for o in OR:
        for tx in range(min(xs),max(xs)+1):
            for ty in range(min(ys),max(ys)+1):
                pl=tuple((x+tx,y+ty) for x,y in o)
                if all(p in cells for p in pl):
                    P.append(pl)
    return P

def build(cells, must=None):
    """exact cover of 'must' cells (default all), at most once elsewhere"""
    if must is None: must=cells
    P=placements(cells)
    cov={c:[] for c in cells}
    for i,pl in enumerate(P):
        for c in pl: cov[c].append(i+1)
    cnf=CNF(); top=len(P)
    for c in cells:
        lits=cov[c]
        if c in must:
            if not lits: return None, P
            enc=CardEnc.equals(lits=lits,bound=1,top_id=top,encoding=EncType.seqcounter if len(lits)>8 else EncType.pairwise)
        else:
            if len(lits)<=1: continue
            enc=CardEnc.atmost(lits=lits,bound=1,top_id=top,encoding=EncType.seqcounter if len(lits)>8 else EncType.pairwise)
        top=max(top,enc.nv); cnf.extend(enc.clauses)
    return cnf, P
