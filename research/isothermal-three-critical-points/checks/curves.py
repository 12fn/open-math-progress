"""Read the v2 EPS axes and both polylines. Run with the directory as argument."""
import sys
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.constants import m_p, c, k as boltzmann

scale = m_p*c*c/(2*boltzmann)
r, s, L = sp.symbols('r s L')
for k, name in enumerate(('chiso.eps','quiso.eps'), 1):
    # Stroke paths after the page setup. Short marks give axis calibration.
    body = (Path(sys.argv[1])/name).read_text().split('%%EndPageSetup')[-1]
    marks, paths = [], []
    for stroke in body.split(' S Q'):
        tokens = stroke.split()
        if 'm' not in tokens or not tokens[-1:] == ['l']:
            continue
        tokens = tokens[len(tokens)-1-tokens[::-1].index('m')-2:]
        if any(op not in ('m','l') for op in tokens[2::3]):
            continue
        xy = np.array(list(zip(tokens[::3],tokens[1::3])),float)
        if len(xy)==2:
            marks.append(xy)
        elif len(xy)>10:
            paths.append(xy)
    X = sorted({x for (x,y),(u,v) in marks if x==u and y>v})
    Y = sorted({y for (x,y),(u,v) in marks if y==v and x<u},reverse=True)
    assert (len(X), len(Y), len(paths)) == (10,9,2)
    angle = np.poly1d(np.polyfit(X,np.linspace(3.35,3.8,10),1))
    temp = np.poly1d(np.polyfit(Y,np.arange(1,10)*2e10/k,1))
    p = s*(1+k*(r-2))*(r**3-L*(r-2))-r**3+L*(r-2)**2
    q = sp.cancel(sp.discriminant(p,r)/L**2)
    def zeros(t):
        coeff = sp.lambdify(L if t==s else s, sp.Poly(q,t).all_coeffs())
        return lambda a: sorted(z.real for z in np.roots(coeff(a)) if z.imag==0 and z.real>0)
    sound, levels = zeros(s), zeros(L)
    def edges(S):
        # For the left edge, the larger level may be outside the box.
        return np.sqrt([x for x in levels(S) if x<27])
    print(name, 'scale',scale,'example folds',edges(1.4e11/k/scale))
    for pts in paths:
        lam,T = angle(pts[:,0]),temp(pts[:,1])
        print('vertices',len(pts),'endpoints',lam[0],T[0],lam[-1],T[-1])
        if lam[0]>3.79:
            mu = np.array([t/max(z for z in sound(l*l) if z<0.05)/(2*scale)
                           for l,t in zip(lam,T)])
            print('OB implied mu min/median/max',np.percentile(mu,[0,50,100]))
        else:
            delta = [l-edges(t/scale)[0] for l,t in zip(lam,T)]
            print('OA horizontal offsets',np.percentile(delta,[0,10,50,90,100]))
    for upper in np.array([-.005,.005]) + (3.63 if k==1 else 3.67):
        S = max(z for z in sound(upper**2) if z<.05)
        print('printed OB limit',upper,S,edges(S))
