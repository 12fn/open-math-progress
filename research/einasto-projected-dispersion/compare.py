"""Independent floating-point check, starting from spherical shells.
Optional argument is the page-5 SVG from pdftocairo (see REPORT.md).
"""
from bisect import bisect_left
from itertools import accumulate
from math import exp, log, log10, sqrt
import re
import sys
import xml.etree.ElementTree as ET

def interp(X, Y, x):
    i = bisect_left(X, x)
    if i == 0:
        return Y[0]
    if i == len(X):
        return Y[-1]
    f = (x-X[i-1])/(X[i]-X[i-1])
    return Y[i-1] + f*(Y[i]-Y[i-1])

def areas(X, Y):
    return [(x1-x0)*(y0+y1)/2
            for x0,x1,y0,y1 in zip(X,X[1:],Y,Y[1:])]

def model(n, cells):
    # Length and density set by exp(-r^(1/n)), G=1/(4 pi).
    # Determine both mass and half-mass radius by direct trapezoids.
    a, b = -36, n*log(120)
    r = [0.] + [exp(a+(b-a)*j/cells) for j in range(cells+1)]
    def rho(x):
        return exp(-x**(1/n))
    mass = list(accumulate(areas(r, [x*x*rho(x) for x in r]), initial=0.))
    rh = interp(mass,r,mass[-1]/2)
    force_density = [rho(x)*m/x**2 if x else 0. for x,m in zip(r,mass)]
    p = list(accumulate(reversed(areas(r, force_density)), initial=0.))[::-1]

    def variance(R):
        line = [sqrt(z*z+R*R) for z in r]
        P = sum(areas(r, [interp(r,p,s) for s in line]))
        D = sum(areas(r, [rho(s) for s in line]))
        return P/D
    def sigma(R_over_rh):
        return sqrt(variance(R_over_rh*rh)*rh/mass[-1])
    return variance, sigma

def panel(filename):
    # Poppler SVG coordinates, PDF p.5 panel b. Calibrate with labeled ticks.
    # Identify coloured curves by origin and order, as in panel a's legend.
    curves = []
    for e in ET.parse(filename).iter('{http://www.w3.org/2000/svg}path'):
        m = re.fullmatch(r'matrix\(([^)]+)\)', e.get('transform',''))
        if not m or 'stroke' not in e.attrib:
            continue
        a,b,c,d,x,y = map(float,m[1].split(','))
        if abs(x-326.38) > .03 or not 100 < y < 140:
            continue
        path = e.get('d')
        assert not re.search('[A-DF-KN-Za-df-z]',path)
        points = [tuple(map(float,p.split())) for p in re.split('[ML]',path) if p.strip()]
        X = [(a*s+c*t+x-422.294193)/64.806465 for s,t in points]
        Y = [(92.288126-(b*s+d*t+y))/88.673073 for s,t in points]
        assert X == sorted(X)
        curves.append((X,Y))
    assert len(curves)==8, "Check the PDF edition and Poppler SVG syntax"
    def read(n,R):
        X,Y = curves[[10,5,2,1,.5,.2,.1,.05].index(n)]
        assert X[0] < log10(R) < X[-1]
        return 10**interp(X,Y,log10(R))
    return read

if __name__ == '__main__':
    for cells in (12000,48000):
        v, s = model(.6,cells)
        print("n=3/5, cells",cells,"S(0) %.11f" % v(0))
        for R in (.001,.005,.01,.05,.2,1.,2.):
            val = v(R)
            print(" R=%5g S=%.11f  (S-S0)/R^2=% .8f" % (R,val,(val-v(0))/R**2))
    print("sigma_los in units sqrt(GM/r_h)")
    print(" n          0         .01          .1          .3           1           2")
    read = panel(sys.argv[1]) if len(sys.argv)>1 else None
    for n in (.2,.5,.6,.627,.628,.7,1,2,5,10):
        v,s = model(n,48000)
        values = [s(R) for R in (0,.01,.1,.3,1,2)]
        print("%5g"%n,*(f"{q:11.7f}" for q in values))
        if read and n in (.2,.5,1,2,5,10):
            digitized = [read(n,R) for R in (.1,.3,1,2)]
            deviation = max(abs(u/w-1) for u,w in zip(values[2:],digitized))
            print("Fig3b"+' '*24,*(f"{q:11.7f}" for q in digitized),
                  "max rel %.3g"%deviation)
