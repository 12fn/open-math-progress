from flint import arb, ctx
from ref import root
ctx.prec=900
d={}
for l in range(3,204):
    z=2*l+1; g={3:6.6,4:8.75,5:10.86,6:12.95,7:14.99}.get(l,z+4/z+20/z**2 if l>12 else z+.09)
    d[l]=root(l,guess=g,digits=200).mid()-z
for k in range(4):
    print(k,[l for l in sorted(d) if d[l]<0]); d={l:d[l]-d[l+1] for l in d if l+1 in d}
