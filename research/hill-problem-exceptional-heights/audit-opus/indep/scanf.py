import sys,numpy as np
from factored import quantities
lo,hi,n,out=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
hs=np.geomspace(lo,hi,n)
res={}
for k in range(0,n,50):
    q=quantities(hs[k:k+50])
    for key,v in q.items(): res.setdefault(key,[]).append(v)
np.savez(out,**{k:np.concatenate(v) for k,v in res.items()})
print('done',out)
