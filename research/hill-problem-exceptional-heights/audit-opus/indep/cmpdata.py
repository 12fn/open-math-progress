import numpy as np,glob
from fractions import Fraction as Q
from tests import transfer
D='../../data/'
worst=0;maxrad=0;nchk=0
for fn in sorted(glob.glob(D+'*.txt')):
    lines=open(fn).read().split('\n')[:-1]
    pick=lines[::max(1,len(lines)//6)]
    for ln in pick:
        t=ln.split(); mode=int(t[0]); p=Q(int(t[2]),int(t[3]))
        v=list(map(int,t[5:])); mid=np.array([Q(a,2**320) for a in v[::2]],dtype=object); rad=[Q(a,2**320) for a in v[1::2]]
        mid=np.array([float(x) for x in mid]).reshape(4,4); rr=max(float(x) for x in rad)
        if mode==0: eps=float(p); F=transfer([eps])[0][0]
        else:
            tt=float(p); eps=tt**-0.5
            if eps>2e3: continue   # tail samples (t~2^-50): too singular for float DOP853 check
            F=transfer([eps])[0][0]; S=np.diag([1,1,1/eps,1/eps]); F=np.sqrt(tt)*S@F@np.linalg.inv(S)
        err=np.abs(F-mid).max()/max(1,np.abs(mid).max())
        worst=max(worst,err); maxrad=max(maxrad,rr); nchk+=1
    print(fn[-6:],mode,'worst rel diff so far %.2e  max radius %.2e'%(worst,maxrad),flush=True)
print('checked',nchk)
