import numpy as np,sys
from tests import NAMES
H=[];T=[]
for f in sys.argv[1:]:
    d=np.load(f); H.append(d['h']); T.append(d['T'])
h=np.concatenate(H); T=np.concatenate(T,axis=1)
o=np.argsort(h); h=h[o]; T=T[:,o]
tot=0
for i,nm in enumerate(NAMES):
    s=np.sign(T[i]); ch=np.where(s[:-1]*s[1:]<0)[0]
    z=[(h[k]+h[k+1])/2 for k in ch]
    tot+=len(z)
    print(f"{nm:6s} init_sign={'+' if s[0]>0 else '-'} zeros={len(z)}: "+' '.join(f"{x:.5f}" for x in z))
print('total sign changes',tot,'grid',len(h),h.min(),h.max())
