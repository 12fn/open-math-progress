"""Floating-point estimate of the critical sharpness xi_crit. Needs NumPy.

NOT part of the proof: no error bounds. For each truncation radius R and each
alpha = lambda*R^2 it bisects on the sharpness xi for the sign of the smallest
value of f(Q). It shares no code with certificate.py or raw_check.py.
"""
import numpy as np
from math import erfc, pi, sqrt

GX, GW = np.polynomial.legendre.leggauss(6)


def distribution(R, xi, alpha, n=1500):
    """Radii (decreasing from R) and f on the energy cells between them."""
    d = 1-xi

    def rho(r):
        y = (1-r/R)/d
        taper = np.where(y >= 1, 1., 0.)
        inside = (y > 0) & (y < 1)
        ell = np.log(y[inside]/(1-y[inside]))
        taper[inside] = [erfc(-t/sqrt(2))/2 for t in ell]
        return taper/(2*pi*r*(1+r)**3)

    fade = R*(1-d*np.linspace(1, 0, n+1)[:-1])
    r = np.concatenate([np.geomspace(R*1e-3, R*xi, n//2)[:-1], fade, [R]])
    a, h = r[:-1, None], np.diff(r)[:, None]
    t = (GX+1)/2
    s = a+h*t
    flux = 4*pi*r**2*rho(r)
    mass = (r[0]/(1+r[0]))**2+np.concatenate(
        [[0], np.cumsum((4*pi*s**2*rho(s.ravel()).reshape(s.shape)*GW*h/2).sum(1))])
    # Cubic Hermite interpolation of the mass inside each cell.
    m = ((1+2*t)*(1-t)**2*mass[:-1, None]+t*(1-t)**2*h*flux[:-1, None]
         + t*t*(3-2*t)*mass[1:, None]+t*t*(t-1)*h*flux[1:, None])
    step = (m/s**2*GW*h/2).sum(1)
    psi = mass[-1]/R+np.concatenate([np.cumsum(step[::-1])[::-1], [0]])
    r, psi = r[::-1], psi[::-1]
    aug = (1+alpha*(r/R)**2)*rho(r)
    # f = (1/(sqrt(8) pi^2)) d/dQ of the integral of D'(P)/sqrt(Q-P), D piecewise linear.
    slope = np.diff(aug)/np.diff(psi)
    G = np.zeros(len(psi))
    for i in range(1, len(psi)):
        root = np.sqrt(np.maximum(psi[i]-psi[:i+1], 0))
        G[i] = (slope[:i]*2*(root[:-1]-root[1:])).sum()
    return r, np.diff(G)/np.diff(psi)/(sqrt(8)*pi**2)


def critical(R, alpha, n=1500):
    # Skip the first cells, where f tends to 0, and the innermost radii.
    low, high = .3, .97
    for _ in range(15):
        mid = (low+high)/2
        if distribution(R, mid, alpha, n)[1][5:n+200].min() < 0:
            high = mid
        else:
            low = mid
    return (low+high)/2


if __name__ == "__main__":
    print("Floating point only, no error bounds.")
    r, f = distribution(4, .99, -1)
    i = abs(r-3.962).argmin()
    print("Example R=4, xi=0.99, lambda*R^2=-1: f near r=3.962 is %.5f" % ((f[i-1]+f[i])/2))
    print("   R   lambda*R^2    xi_crit")
    for alpha in (0, -.95, -1):
        for R in (2, 4, 8):
            print("%4d   %8g      %.4f" % (R, alpha, critical(R, alpha)))
