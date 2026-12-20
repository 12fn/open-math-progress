import sys, random
sys.path.insert(0,"..")
from engine import Board, outcome_zero
from graphcheck import extract, colored_tree_canon, canon_exp
from construct import build
random.seed(1)
stats={"graph_match_zero":0,"graph_match_nonzero":0,"graph_mismatch_zero":0,"graph_mismatch_nonzero":0,"rejected":0,"illegal":0}
for trial in range(int(sys.argv[1])):
    e=random.choice([2,3,4])
    rows=[list(r) for r in build(e)]
    n=len(rows)
    vac=[(r,c) for r in range(n) for c in range(n) if rows[r][c]=='.']
    # pick a stone within distance 3 of a vacancy and one of opposite color nearby, swap
    vr,vc=random.choice(vac)
    cells=[(r,c) for r in range(max(0,vr-3),min(n,vr+4)) for c in range(max(0,vc-3),min(n,vc+4)) if rows[r][c]!='.']
    a=random.choice(cells); bs=[q for q in cells if rows[q[0]][q[1]]!=rows[a[0]][a[1]]]
    if not bs: continue
    b_=random.choice(bs)
    rows[a[0]][a[1]],rows[b_[0]][b_[1]]=rows[b_[0]][b_[1]],rows[a[0]][a[1]]
    rows=["".join(r) for r in rows]
    B=Board(rows)
    if not B.legal(0,0): stats["illegal"]+=1; continue
    try:
        _,_,_,both,edges,verts,_=extract(rows)
        match = (not both) and colored_tree_canon(verts,edges)==canon_exp(e)
    except AssertionError as ex:
        stats["rejected"]+=1
        lw,rw,_=outcome_zero(B,e)
        if not lw and not rw: print("rejected but zero", ex)
        continue
    lw,rw,_=outcome_zero(B,e)
    z = not lw and not rw
    stats[f"graph_{'match' if match else 'mismatch'}_{'zero' if z else 'nonzero'}"]+=1
    if match and not z: print("BUG: graph matches but value differs", e, rows)
print(stats)
