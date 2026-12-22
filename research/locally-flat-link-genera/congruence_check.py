"""Verify the additional workbook to PD form comparisons, over Z."""
from check import *
def reduce_chain(A,chain):
    for U in chain:
        if isinstance(U,dict):
            H=U["up"];m=len(A)+2
            assert len(H)==m and all(len(r)==m and all(type(i)==int for i in r) for r in H)
            assert sorted([H[0],[r[0] for r in H]])==[[0]*m,[0,1]+[0]*(m-2)]
            assert [r[2:] for r in H[2:]]==A
            A=H
            continue
        n=len(A)
        assert len(U)==n and all(len(row)==n and all(type(x)==int for x in row) for row in U)
        assert abs(det(U))==1
        P=[[sum(x*y for x,y in zip(r,c) if x) for c in zip(*A)] for r in U]
        H=[[sum(x*y for x,y in zip(r,c) if y) for c in U] for r in P]
        l=H[1];r=[x[1] for x in H]
        assert sorted([l,r])==[[0]*n,[1]+[0]*(n-1)]
        A=[x[2:] for x in H[2:]]
    return A
def verify_chain(V,W,cert):
    a,b,flip,U=cert
    X=reduce_chain(V,a);Y=reduce_chain(W,b)
    assert type(flip)==bool and len(X)==len(Y)==len(U)
    if flip:Y=list(zip(*Y))
    assert all(len(r)==len(X) and all(type(x)==int for x in r) for r in U)
    assert abs(det(U))==1 and restrict(Y,U)==X
if __name__=='__main__':
    C=json.load(open('certificates.json'));R=json.load(open('congruences.json'))
    assert C.keys()==R.keys()
    for d in workbook():
        n=d['name']
        verify_chain(C[n]['V'],parse(d['seifert_matrix']),R[n])
    print('integral comparisons',len(R))
