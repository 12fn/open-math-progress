import numpy as np, time
from math import gcd, acos, pi
from ks import indices
t=time.time()
H=np.linspace(0.4145,0.4355,8)
rows=[]
for h in H:
    s,ta,_=indices(h); rows.append((h,s,ta,acos(s)/(2*pi),acos(ta)/(2*pi)))
    print("h=%.5f sigma=%.6f tau=%.6f xi=%.6f Yrot=%.6f"%rows[-1],flush=True)
print("time",time.time()-t)
xs=[r[3] for r in rows]; ys=[r[4] for r in rows]
for name,v in (("xi",xs),("Y",ys)):
    lo,hi=min(v),max(v)
    fr=[(p,q) for q in range(3,130) for p in range(1,q) if gcd(p,q)==1 and lo<p/q<hi]
    print(name,"range",lo,hi,"min q",min(q for p,q in fr),"q<=60:",[f"{p}/{q}" for p,q in fr if q<=60])
