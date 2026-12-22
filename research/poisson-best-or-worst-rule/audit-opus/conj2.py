from flint import arb, ctx
from ref import root
ctx.prec=900
d={}
for l in range(3,41+0+0+160):
    z=2*l+1; g={3:6.6,4:8.75,5:10.86,6:12.95,7:14.99}.get(l,z+4/z+20/z**2 if l>12 else z+.09)
    d[l]=root(l,guess=g,digits=200).mid()-z
C=d
for k in range(0,61):
    neg=[l for l in C if C[l]<0]; runs=[]
    for l in neg:
        if runs and runs[-1][1]==l-1: runs[-1][1]=l
        else: runs.append([l,l])
    if k in (14,15,16,17,18,20,25,30,40,43,44,50): print(k,runs,'C_k(3..6)=',[C[l].str(6,radius=False) for l in range(3,7)])
    C={l:C[l]-C[l+1] for l in C if l+1 in C}
