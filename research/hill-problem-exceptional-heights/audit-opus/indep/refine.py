import numpy as np
from scipy.optimize import brentq
from tests import tests,NAMES
claimed={1:58672266,2:66044938,3:71900864,4:76070116,5:82236823,6:83211105,7:85015968,8:89756007,9:99041341,10:99857226,
11:111715535,12:111968579,13:114014397,14:116406061,15:125026401,16:128311768,17:129645492,18:130802935,19:131808046,
20:287525050,21:292766909,22:297598687,23:350592559}
H=[];T=[]
for f in ['s1.npz','s2.npz','s3.npz']:
    d=np.load(f);H.append(d['h']);T.append(d['T'])
h=np.concatenate(H);T=np.concatenate(T,axis=1);o=np.argsort(h);h=h[o];T=T[:,o]
rows=[]
for i,nm in enumerate(NAMES):
    s=np.sign(T[i]); 
    for k in np.where(s[:-1]*s[1:]<0)[0]:
        if h[k]<0.07: continue
        z=brentq(lambda x: tests([x])[i,0],h[k],h[k+1],xtol=1e-13,rtol=1e-15)
        ev=min(claimed,key=lambda e: abs(claimed[e]/1e8-z))
        lo=claimed[ev]/1e8; inside=lo<z<lo+1e-8
        rows.append((ev,nm,z,lo,inside))
for r in sorted(rows): print('event %2d %-6s mine=%.10f  claimed=(%.8f,+1e-8) inside=%s  off=%.1e'%(r[0],r[1],r[2],r[3],r[4],r[2]-r[3]-5e-9))
print(len(rows),'zeros;',sum(r[4] for r in rows),'inside claimed brackets')
