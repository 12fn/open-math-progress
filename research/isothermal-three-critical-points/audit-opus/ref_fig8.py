# curves of Fig. 8 of arXiv:1305.7134 (EPS in arXiv source). usage: ref_fig8.py EPS
import re,sys,numpy as np
from ref_fig import folds
t=open(sys.argv[1],errors='ignore').read(); t=t[t.index('%%EndPageSetup') if '%%EndPageSetup' in t else 0:]
for m in re.finditer(r'(-?[\d.]+ -?[\d.]+ m\s+(?:-?[\d.]+\s+-?[\d.]+\s+l\s+){5,})',t):
    p=np.array([[float(a),float(b)] for a,b in re.findall(r'(-?[\d.]+)\s+(-?[\d.]+)\s+[ml]',m.group())])
    lam=3.3+.7*(p[:,0]-80.416)/(564.679-80.416); T=1.8e11+(2e10-1.8e11)*(p[:,1]+5.02)/(-381.258+5.02)
    print(len(p),'first (%.4f,%.4e) last (%.4f,%.4e)'%(lam[0],T[0],lam[-1],T[-1]))
for k in (1,2):
    from scipy.optimize import brentq
    f=lambda S:[q[1]**.5 for q in folds(k,S) if q[1]>0][1]
    for l in (4.0,3.8,3.6): print(k,l,'upper-edge T at mu=1/2: %.4e'%(5.4441e12*brentq(lambda S:f(S)-l,1e-3,(.0343377,.0175485)[k-1])))
