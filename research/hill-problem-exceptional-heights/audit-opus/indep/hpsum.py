import numpy as np
from tests import NAMES
for f in ['hp_small.txt','hp_large1.txt','hp_mid.txt','hp_large2.txt']:
    A=np.loadtxt(f,ndmin=2); h=A[:,0]; s=np.sign(A[:,1:])
    sg=lambda r:''.join('+-'[int(x<0)] for x in r)
    ch={NAMES[i]:[round(h[k],4) for k in np.where(s[:-1,i]*s[1:,i]<0)[0]] for i in range(15) if np.any(s[:-1,i]*s[1:,i]<0)}
    print(f,'h=[%.4g,%.4g] n=%d'%(h[0],h[-1],len(h)),'first',sg(s[0]),'last',sg(s[-1]),'changes:',ch)
