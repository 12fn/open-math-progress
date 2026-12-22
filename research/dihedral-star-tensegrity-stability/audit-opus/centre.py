"""Centre-member star.  Closed-form test against a full numerical framework.
g = signed distance of each centre OUTSIDE its ring plane (paper's h), H = ring separation, R = 1."""
import numpy as np
from math import gcd, pi, sin, cos, sqrt, atan2, hypot
from scipy.linalg import eigvalsh
from frameworks import analyse

def data(n, v, H, g):
    G = g/H; phi = pi*v/n; s = sin(phi)
    assert 1+2*G > 0
    pq = (1+2*G)/(4*s*s); p = (-G+sqrt(G*G+4*pq))/2; q = p+G          # strut -p, cable q, radial 1
    # -p e(d) + q e(d+2phi) = 1+G
    z = -p+q*complex(cos(2*phi), sin(2*phi)); d = -atan2(z.imag, z.real)
    return G, p, q, d

def critical(n, v, H, g):
    """positive exactly when the worst nonconstant Fourier block is positive definite"""
    G, p, q, d = data(n, v, H, g); phi = pi*v/n
    Cs, Ss, Cc, Sc = cos(d), sin(d), cos(d+2*phi), sin(d+2*phi)
    k = Ss/(H+(1-Cs)*g); k2 = Sc/(H+(1-Cc)*g)
    assert abs(k-k2) < 1e-9*(1+abs(k))
    m = g*k
    E = lambda C, S: (1-m*m)*C-2*m*S+k*k
    B = sin(pi*(n//2)/n)**2
    D = (1+G)*(1+m*m+k*k); F0 = (1+G)*(1-m*m)+G*k*k
    assert abs(F0-(q*E(Cc, Sc)-p*E(Cs, Ss))) < 1e-9*(1+abs(F0))
    return D*D-F0*F0-4*p*q*E(Cs, Ss)*E(Cc, Sc)*B

def build(n, v, H, g):
    G, p, q, d = data(n, v, H, g)
    P = [[cos(2*pi*i/n), sin(2*pi*i/n), H] for i in range(n)]
    P += [[cos(2*pi*i/n+d), sin(2*pi*i/n+d), 0] for i in range(n)] + [[0, 0, H+g], [0, 0, -g]]
    E = [(i, n+i, 's') for i in range(n)]+[(i, n+(i+v) % n, 'v') for i in range(n)]
    E += [(i, 2*n, 'r') for i in range(n)]+[(n+i, 2*n+1, 'r') for i in range(n)]+[(2*n, 2*n+1, 'c')]
    return np.array(P), E, {'s': -p, 'v': q, 'r': 1, 'c': -n*g/(H+2*g)}

def lam(n, v, H, g):
    P, E, want = build(n, v, H, g)
    k, qq, M, S = analyse(P, E)
    assert k == 1 and M.shape[1] == 2*n
    r = np.array([want[e[2]] for e in E])
    assert max(abs(r/want['v']-qq)) < 1e-6*(1+max(abs(r/want['v'])))
    return eigvalsh(M.T@np.kron(S*want['v'], np.eye(3))@M)[0]

if __name__ == '__main__':
    rng = np.random.default_rng(5); c = [0, 0]
    for n in range(3, 13):
        for v in range(1, n//2+1):
            if gcd(n, v) > 1: continue
            for _ in range(40):
                H = float(np.exp(rng.uniform(-3, 2)))
                g = H*float(rng.choice([rng.uniform(-.49, 0), rng.uniform(0, 1), np.exp(rng.uniform(0, 3))]))
                f = critical(n, v, H, g)
                if abs(f) < 1e-5: continue
                l = lam(n, v, H, g)
                assert (l > 0) == (f > 0), (n, v, H, g, f, l)
                c[f > 0] += 1
    print('framework sign = closed form sign:', c[1], 'stable,', c[0], 'unstable')
    # behaviour with g/H fixed, H huge; and all g at once
    for (n, v) in [(4, 1), (7, 1), (7, 2), (10, 1), (10, 3), (41, 1), (41, 7), (40, 19), (7, 3)]:
        Gs = np.r_[np.linspace(-.4999, 1, 400), np.geomspace(1, 1e5, 200)]
        big = [critical(n, v, 1e4, G*1e4) for G in Gs]
        def worst(H): return min(critical(n, v, H, G*H) for G in Gs)
        hs = np.geomspace(.01, 100, 400); bad = [H for H in hs if worst(H) <= 0]
        print((n, v), 'min over g/H at H=1e4: %.3e' % min(big), 'largest tested H with some bad g:', max(bad, default=0),
              ' c/sqrt s=%.3f' % (cos(pi*v/n)/sqrt(sin(pi*v/n))))
