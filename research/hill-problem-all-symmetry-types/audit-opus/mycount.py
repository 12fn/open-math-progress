import numpy as np
from math import gcd, acos, pi, floor, ceil
from ks import indices
H=np.linspace(0.4140,0.4360,45)
xi=[];yy=[]
for h in H:
    s,t,_=indices(h); xi.append(acos(s)/(2*pi)); yy.append(acos(t)/(2*pi))
from scipy.interpolate import CubicSpline
Y=CubicSpline(xi,yy)
print("Y(1/8)=%.7f Y'(1/8)=%.5f Y'' range %.3f..%.3f"%(Y(0.125),Y(0.125,1),min(Y(np.linspace(.12,.13,50),2)),max(Y(np.linspace(.12,.13,50),2))))
bad=[];worst=(1,0)
for q in range(300,200001):
    lo=floor(12*q/100)+1; hi=ceil(13*q/100)-1
    best=0
    for p in range(lo,hi+1):
        if gcd(p,q)==1:
            v=q*float(Y(p/q)); dist=abs(v-round(v)); best=max(best,dist)
            if best>0.05: break
    if best<=0.02: bad.append((q,round(best,4)))
    elif q>=511 and best<worst[0]: worst=(best,q)
print("q in [300,200000] with no coprime p having qY at distance >0.02 from Z:",[b for b in bad if b[0]>=480])
print("max such q:",max(b[0] for b in bad),"; worst margin for q>=511:",worst)
