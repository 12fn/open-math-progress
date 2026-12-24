"""Optimality of Table 1 for 6 <= r <= 13 within the test of Section 3 (exhaustive search)."""
from pathlib import Path
import runpy

data=runpy.run_path(str(Path(__file__).with_name("certificates.py")))
cells=data["cells"]

def excludes_improvement(r,p,target):
    q=r-1
    if p*q<=target:
        return 0
    constraints=[set() for _ in range(q)]
    for lower,clean in cells(r,q):
        if p*lower>target or len(clean)>p:
            continue
        for d in range(p):
            terms=tuple((j,i*d%p) for i,j in clean)
            if len(set(terms))==len(terms):
                constraints[terms[-1][0]].add(terms)
    constraints=[sorted(ts,key=lambda t:(len(t),t)) for ts in constraints]
    a=[0]*q
    def visit(j):
        if j==q:
            raise AssertionError((r,p,a))
        nodes=0
        for v in range(p if j else 1):
            a[j]=v
            nodes+=1
            for terms in constraints[j]:
                if len({(a[u]+b)%p for u,b in terms})==len(terms):
                    break
            else:
                nodes+=visit(j+1)
        return nodes
    return visit(0)

for (r,p,a),span in zip(data['rows'],data['spans'],strict=True):
    if r>13:
        break
    target=p*span
    assert target>=r*r//4 and data['first_bad'](r,p,a)==span
    counts=[excludes_improvement(r,h,target) for h in range(2,r-1)]
    print('r',r,'D',target,'phase prefixes by period',counts,flush=True)
