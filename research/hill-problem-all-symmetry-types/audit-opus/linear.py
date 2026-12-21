import numpy as np
from math import gcd, acos, pi, sin, cos
from scipy.optimize import brentq
from ks import indices
def rot(h):
    s,t,_=indices(h); return acos(s)/(2*pi), acos(t)/(2*pi), s, t
def hstar(which, p, q):
    f=lambda h: rot(h)[which]-p/q
    return brentq(f,0.4145,0.4355,xtol=1e-14)
cases=[(0,3,23),(0,3,25),(0,4,31),(0,7,54),(0,7,58),(0,13,101),(0,51,401),(1,2,29),(1,3,43),(1,3,44),(1,7,102),(0,1,8)]
# also every resonance q<=130 both rotations: nondegeneracy table
allc=[(w,p,q) for w in (0,1) for q in range(3,131) for p in range(1,q) if gcd(p,q)==1]
lo=[rot(0.4145),rot(0.4355)]
out=[]
for w,p,q in allc:
    if not (lo[0][w] < p/q < lo[1][w]): continue
    h=hstar(w,p,q); u,v_,s,t=rot(h); other=(v_ if w==0 else u)
    e=1e-6; du=(rot(h+e)[w]-rot(h-e)[w])/(2*e)
    if q%2: aw=sin(pi*q*other); kind='odd'
    else: aw=cos(pi*q*other/2); kind='2mod4' if q%4==2 else '0mod4'
    out.append((w,p,q,h,q*other,aw,du))
    print(f"{'xi' if w==0 else 'Y '} {p}/{q} {kind:6s} h*={h:.10f} q*other={q*other:.5f} a_w={aw:+.4f} u'={du:.4f}",flush=True)
print("count",len(out),"min |a_w|",min(abs(o[5]) for o in out))
