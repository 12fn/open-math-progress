from flint import arb, ctx
from ref import root
ctx.prec=900
d={}; L=700
for l in range(3,L+1):
    z=2*l+1; g={3:6.6,4:8.75,5:10.86,6:12.95,7:14.99}.get(l,z+4/z+20/z**2 if l>12 else z+.09)
    d[l]=root(l,guess=g,digits=200).mid()-z
C=d; last=None
for k in range(0,61):
    assert all(abs(v)>arb(10)**-150 for v in C.values())
    neg=[l for l in sorted(C) if C[l]<0]; runs=[]
    for l in neg:
        if runs and runs[-1][1]==l-1: runs[-1][1]=l
        else: runs.append([l,l])
    if len(runs)!=last or k==60: print(k,len(runs),runs,flush=True); last=len(runs)
    C={l:C[l]-C[l+1] for l in C if l+1 in C}
