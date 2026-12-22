"""Referee's own value iteration for equation (7) of arXiv:2201.02787v2.
Written from the paper, not from the author's code. numpy, floating point.
J has axes (E, T-1, tau-1, Cprev, H); H index 0 = H2 (dry), 1 = H1 (harvesting)."""
import numpy as np

def solve(P, p, B=3, Ep=1, Es=1, alpha=.5, h12=.01, h21=.01, arr=(0., 1.),
          TM=60, iters=200, tol=1e-13):
    P = np.array(P, float); p = np.array(p, float); m = len(p)
    arr = np.array(arr, float)                  # law of A(t) given H1
    hop = np.array([[1-h21, h21], [h12, 1-h12]])  # H2 -> ., H1 -> .
    law = [None]; Q = np.eye(m)
    for _ in range(TM): Q = Q @ P; law.append(Q.copy())
    law = np.array(law[1:])                      # law[tau-1][Cprev][C]
    T = np.arange(1, TM+1, dtype=float)
    up = np.minimum(np.arange(1, TM+1), TM-1)     # index of T+1 (age frozen at TM)
    J = np.zeros((B+1, TM, TM, m, 2))
    def cont(J, h):
        """alpha E[J(min(e+A,B), ., ., ., Hnext) | H=h], first axis e = residual energy"""
        N = J @ hop[h]
        if h == 0: return alpha*N
        return alpha*sum(a*N[np.minimum(np.arange(B+1)+k, B)] for k, a in enumerate(arr))
    for it in range(iters):
        new = np.empty_like(J); W = {}
        for h in (0, 1):
            F = cont(J, h)
            wait = T[None,:,None,None] + F[:, up][:, :, up]
            new[..., h] = wait
            K = Ep+Es
            skip = T[None,:,None] + F[Ep:B+1-Es, :, 0][:, up]
            send = (T[None,:,None]*(1-p) + p*F[:B+1-K, :1, 0]
                    + (1-p)*F[:B+1-K, :, 0][:, up])
            probe = np.einsum('kci,eti->etkc', law, np.minimum(skip, send))
            W[h] = (skip, send, wait[K:], probe)
            new[K:, ..., h] = np.minimum(wait[K:], probe)
        d = abs(new-J).max(); J = new
        if d < tol: break
    return J, W

def show(P, p, E=3, T=2, tau=1, c=0, h=0, **kw):
    kw = {'B':3, **kw}
    J, W = solve(P, p, **kw)
    K = kw.get('Ep', 1)+kw.get('Es', 1)
    skip, send, wait, probe = W[h]
    print(f' wait-probe {wait[E-K,T-1,tau-1,c]-probe[E-K,T-1,tau-1,c]:+.6f}')
    for i in range(len(p)):
        a, b = skip[E-K,T-1,i], send[E-K,T-1,i]
        print(f'  p={p[i]:.4f} P(obs)={np.linalg.matrix_power(np.array(P,float),tau)[c,i]:.4g}'
              f' skip={a:.6f} send={b:.6f} skip-send={a-b:+.6f} -> {"SEND" if a>b else "SKIP"}')
    return J, W

if __name__ == '__main__':
    base = [(1, 2), (3,), (4,), (3,), (4,)]
    P = [[.002+.99*t.count(j)/len(t) for j in range(5)] for t in base]
    print('Original five-state example'); show(P, [1/2, 1/4, 1/3, 1/100, 99/100])
    print('Same, p0 = 3/10 (first ordered variant)'); show(P, [3/10, 1/4, 1/3, 1/100, 99/100])
    # TP2 variant, order b,l,s,r,g, exact rows then float
    from fractions import Fraction as F
    w = [2, 497, 2, 497, 2]; R = F(100000)
    K = [[w[j]*R**((i-2)*(j-2)) for j in range(5)] for i in range(5)]
    Pt = [[x/sum(r) for x in r] for r in K]
    q = [F(1,100), F(1,4), F(3,10), F(1,3), F(99,100)]
    I = range(5)
    assert all(sum(r) == 1 for r in Pt) and q == sorted(q)
    assert all(Pt[i][a]*Pt[j][b] > Pt[i][b]*Pt[j][a] for i in I for j in I for a in I for b in I if i<j and a<b)
    assert all(sum(Pt[i][k:]) <= sum(Pt[i+1][k:]) for i in range(4) for k in I)
    # reversibility by Kolmogorov's cycle condition on triangles (all entries positive)
    assert all(Pt[i][j]*Pt[j][k]*Pt[k][i] == Pt[i][k]*Pt[k][j]*Pt[j][i] for i in I for j in I for k in I)
    print('Strict-TP2 variant: rows exactly stochastic, ordered, TP2, reversible')
    print('  rows (float):'); [print('   ', ['%.3g' % float(x) for x in r]) for r in Pt]
    show([[float(x) for x in r] for r in Pt], [float(x) for x in q], c=2)
    print('Three-state example (dry forever), see EXTENSION.md')
    P3 = [[.8,.2,0],[.1,.1,.8],[0,.1,.9]]; p3 = [.5,.6,1]
    show(P3, p3, h12=.5, h21=0)
    for h12, h21, arr in [(.5,.02,(0,1)), (.01,.02,(0,0,0,1)), (.3,.3,(.6,.4)), (.3,.3,(0,1))]:
        print(f'  same with h12={h12} h21={h21} arrivals={arr}'); show(P3, p3, h12=h12, h21=h21, arr=arr)
