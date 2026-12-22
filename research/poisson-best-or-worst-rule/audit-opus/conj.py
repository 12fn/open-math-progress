# Stress test of CONJECTURES.md far beyond k<=15, l<=203; also sections 5 and 9 shape claims.
from flint import arb, ctx
from ref import D, root
ctx.prec=900
L=900; K=60
d={}
for l in range(3,L+1):
    z=2*l+1; g={3:6.6,4:8.75,5:10.86,6:12.95,7:14.99}.get(l,z+4/z+20/z**2 if l>12 else z+.09)
    d[l]=root(l,guess=g,digits=200).mid()-z
eps=arb(10)**-200
C=dict(d); 
assert all(d[l]<d[l+1] for l in range(3,15)) and all(d[l]>d[l+1] for l in range(15,L))
pa=pb=None
for k in range(K+1):
    m=eps*2**k
    assert all(abs(v)>m for v in C.values()),('ambiguous',k)
    neg=[l for l in C if C[l]<0]
    ok=neg==list(range(neg[0],neg[-1]+1)) and (pa is None or (neg[0] in (pa,pa+1) and neg[-1]>pb))
    print(k,neg[0],neg[-1],'ok' if ok else 'FAIL',flush=True)
    pa,pb=neg[0],neg[-1]
    C={l:C[l]-C[l+1] for l in C if l+1 in C}
