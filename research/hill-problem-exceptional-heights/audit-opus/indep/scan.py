import sys,numpy as np
from tests import tests
lo,hi,n,out,rtol=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),sys.argv[4],float(sys.argv[5])
log='log' in sys.argv
hs=np.geomspace(lo,hi,n) if log else np.linspace(lo,hi,n)
Ts=[]
for k in range(0,n,50):
    Ts.append(tests(hs[k:k+50],rtol=rtol))
np.savez(out,h=hs,T=np.concatenate(Ts,axis=1))
print('done',out)
