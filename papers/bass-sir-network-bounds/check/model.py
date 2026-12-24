"""The model and the formulas of the paper. numpy is used for the floating-point parts only.

A network is a list of rows w[k][j]: the rate at which an active node k pushes node j. States: 0 not yet adopted,
1 adopted and contagious, 2 adopted and recovered; a configuration is a number with M digits in base 3."""
from fractions import Fraction as Fr
import numpy as np


def rk4(f, y, ts, sub):
    """Classical Runge-Kutta method; sub steps between consecutive times. Returns the values at the times ts."""
    out = [np.array(y, float)]
    y = out[0]
    for t0, t1 in zip(ts, ts[1:]):
        h = (t1 - t0) / sub
        for i in range(sub):
            t = t0 + i * h
            a = f(t, y); b = f(t + h/2, y + h/2*a); c = f(t + h/2, y + h/2*b); d = f(t + h, y + h*c)
            y = y + h/6*(a + 2*b + 2*c + d)
        out.append(y)
    return np.array(out)


# ---------- networks ----------
def equal_weights(M, edges, q):
    """Undirected graph; every neighbour of j pushes j at rate q / degree(j), as in the source."""
    deg = [0]*M
    for a, b in edges:
        deg[a] += 1; deg[b] += 1
    w = [[0*q]*M for _ in range(M)]
    for a, b in edges:
        w[a][b] = q/deg[b]; w[b][a] = q/deg[a]
    return w


def comb_edges(s):
    return [(i, (i+1) % s) for i in range(s)] + [(i, s+i) for i in range(s)]


def one_sided_ring(M, q):
    return [[q if j == (k+1) % M else 0*q for j in range(M)] for k in range(M)]


# ---------- the full Markov chain ----------
def levels(w, p, r, ts, sub=60):
    """f_j(t) for all nodes j and times ts, from the linear equations for all 3^M configurations."""
    w = np.array(w, float); M = len(w); N = 3**M; pw = 3**np.arange(M)
    d = (np.arange(N)[:, None]//pw) % 3
    rate = p + (d == 1).astype(float) @ w
    S = [np.where(d[:, j] == 0)[0] for j in range(M)]
    I = [np.where(d[:, j] == 1)[0] for j in range(M)]

    def f(t, x):
        y = np.zeros(N)
        for j in range(M):
            v = rate[S[j], j]*x[S[j]]; y[S[j]] -= v; y[S[j]+pw[j]] += v
            v = r*x[I[j]]; y[I[j]] -= v; y[I[j]+pw[j]] += v
        return y
    x = np.zeros(N); x[0] = 1
    X = rk4(f, x, ts, sub)
    return np.array([[1 - v[S[j]].sum() for j in range(M)] for v in X])


def derivatives(w, p, r):
    """Exact derivatives of order 0, 1, 2, 3 at t = 0 of P(j has not adopted), for all j. Rational arithmetic."""
    M = len(w); x = {(0,)*M: Fr(1)}; out = []
    for _ in range(4):
        out.append([sum((c for s, c in x.items() if s[j] == 0), Fr(0)) for j in range(M)])
        y = {}
        for s, c in x.items():
            for j in range(M):
                if s[j] == 2: continue
                g = r if s[j] == 1 else p + sum((w[k][j] for k in range(M) if s[k] == 1), Fr(0))
                n = s[:j] + (s[j]+1,) + s[j+1:]
                y[n] = y.get(n, 0) + c*g; y[s] = y.get(s, 0) - c*g
        x = y
    return out


# ---------- the curves of the paper ----------
def pair(p, q, r, t):
    t = np.asarray(t, float); e = np.exp(-(r+q)*t)
    if abs(r+q-p) < 1e-9: part = t*np.exp(-p*t)
    else: part = (np.exp(-p*t) - e)/(r+q-p)
    return 1 - np.exp(-p*t)*(1 - q*((1-e)/(r+q) - part))


def nonspatial(p, q, r, ts, sub=400):
    y = rk4(lambda t, y: np.array([-y[0]*(p+q*y[1]), y[0]*(p+q*y[1]) - r*y[1]]), [1, 0], ts, sub)
    return 1 - y[:, 0]


def line(p, q, r, ts, sub=400):
    y = rk4(lambda t, x: -(r+q)*x + q*np.exp(-p*t)*x + r, [1.], ts, sub)
    return 1 - np.exp(-p*np.asarray(ts))*y[:, 0]


def comb(p, q, r, ts, sub=400):
    """Infinite comb: a, l, b = probability of no contact from spine to spine, leaf to spine, spine to leaf."""
    w = q/3

    def f(t, y):
        a, l, b = y; e = np.exp(-p*t)
        return np.array([-w*(1-e*a*l) + (r+w)*(1-a), -w*(1-e) + (r+w)*(1-l), -q*(1-e*a*a) + (r+q)*(1-b)])
    y = rk4(f, [1, 1, 1], ts, sub)
    a, l, b = y.T
    return 1 - np.exp(-p*np.asarray(ts))*(a*a*l + b)/2


def spider(p, q, r, ts, sub=400):
    """Limit of the spiders with n arms of two nodes, n to infinity (mean over the arms, w = q/2).
    u: no contact from the end to the middle node; v: from the middle to the end; c: from the hub to the middle;
    K(t) = int_0^t f_mid(t-s) e^{-rs} ds. The hub has many weak influencers: f_hub = 1 - e^{-pt} e^{-qK}."""
    w = q/2

    def f(t, y):
        u, v, c, K = y; e = np.exp(-p*t)
        return np.array([-w*(1-e) + (r+w)*(1-u), -q*(1-e*c) + (r+q)*(1-v),
                         -w*(1-e*np.exp(-q*K)) + (r+w)*(1-c), 1-e*u*c - r*K])
    y = rk4(f, [1, 1, 1, 0], ts, sub)
    u, v, c, K = y.T
    return 1 - np.exp(-p*np.asarray(ts))*(u*c + v)/2


def on_tree(M, edges, p, q, r, ts, sub=4):
    """Mean level on a finite tree with equal weights. x[d]: probability of no contact along the directed edge d = (k, j)
    in the network without j. On a tree these equations are exact (message passing)."""
    a = np.array(edges); src = np.r_[a[:, 0], a[:, 1]]; dst = np.r_[a[:, 1], a[:, 0]]; m = len(a)
    rev = np.r_[np.arange(m, 2*m), np.arange(m)]; w = q/np.bincount(dst, minlength=M)[dst]

    def s(t, x):
        return np.exp(-p*t + np.bincount(dst, np.log(x), minlength=M))

    def f(t, x):
        return -w*(1 - s(t, x)[src]/x[rev]) + (r+w)*(1-x)
    x = rk4(f, np.ones(2*m), ts, sub)
    return np.array([1 - s(t, v).mean() for t, v in zip(ts, x)])


def attachment_edges(M, m, rng):
    """Preferential attachment: each new node links to m different old nodes, chosen in proportion to their degrees."""
    E = [(0, i) for i in range(1, m+1)]; ends = [v for e in E for v in e]
    for v in range(m+1, M):
        old = set()
        while len(old) < m: old.add(ends[int(rng.integers(len(ends)))])
        for u in sorted(old): E.append((u, v)); ends += [u, v]
    return E
