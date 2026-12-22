"""Rigorous enclosure of the optimal costs for the two-state example (see EXTENSION.md).
Integer fixed point with floor (lower bound) and ceiling (upper bound). No floating point enters a bound.
Lower run: start at 0, value 0 whenever age exceeds M.  Upper run: start at the never-send cost N(T),
value N(M+1) at age M+1.  Bellman's operator is monotone and 0 <= J* <= N, so L <= J* <= U at every step."""
import sys
import numpy as np
S = 10**8                        # one unit of cost
B, EP, ES = 2, 1, 1
def run(alpha=(9,10), h12=(1,2), h21=(1,20), sw=(1,100), pB=(2,5), pG=(9,10), M=170, steps=420):
    an, ad = alpha
    T = np.arange(1, M+1, dtype=np.int64)
    # never-send cost N(T) = T/(1-a) + a/(1-a)^2
    N = lambda t: -((-(t*ad*(ad-an) + an*ad)*S)//(ad-an)**2)
    # switching probability after k steps, x_k = (1-(1-2s)^k)/2, enclosed on a grid of 10^-7
    G = 10**7; num, den = sw; xl = []; xu = []
    for k in range(1, M+1):
        a, b = den**k-(den-2*num)**k, 2*den**k
        xl.append(a*G//b); xu.append(-(-a*G//b))
    xl = np.array(xl, dtype=np.int64)[None, None, :]; xu = np.array(xu, dtype=np.int64)[None, None, :]
    out = []
    for up in (False, True):
        div = (lambda a, b: -((-a)//b)) if up else (lambda a, b: a//b)
        J = np.zeros((B+1, M+2, M+2, 2, 2), dtype=np.int64)          # E, T, tau, C (0 bad, 1 good), H (0 dry, 1 on)
        if up:
            for t in range(M+2): J[:, t] = int(N(max(t, 1)))
        for _ in range(steps):
            new = J.copy(); res = {}
            for h in (0, 1):
                nn, dd = (h21 if h == 0 else h12)
                shift = np.minimum(np.arange(B+1)+h, B)               # one unit arrives in every H1 slot
                X = J[shift]
                F = div(((dd-nn)*X[..., h]+nn*X[..., 1-h])*an, dd*ad)  # discounted continuation
                TT = (T*S)[None, :, None, None]
                wait = TT + F[:, 2:M+2, 2:M+2]
                skip = (T*S)[:, None] + F[B-EP, 2:M+2, 1]              # E = 2 only
                cols = []
                for i, (u, v) in enumerate((pB, pG)):
                    cols.append(div((v-u)*(T*S + F[B-EP-ES, 2:M+2, 1, i]) + u*F[B-EP-ES, 1, 1, i], v))
                send = np.stack(cols, 1)
                m = np.minimum(skip, send)                            # age, channel
                pr = np.empty((M, M, 2), dtype=np.int64)
                for c in (0, 1):
                    d = (m[:, 1-c]-m[:, c])[:, None]
                    assert int(abs(d).max())*G < 2**62 and int(J.max())*max(dd*ad, v*v, G//10**5) < 2**62   # no int64 overflow
                    a, b = d*xl[0], d*xu[0]
                    pr[..., c] = m[:, c][:, None] + (div(np.maximum(a, b), G) if up else div(np.minimum(a, b), G))
                new[:, 1:M+1, 1:M+1, :, h] = wait
                new[B, 1:M+1, 1:M+1, :, h] = np.minimum(wait[B], pr)
                res[h] = (wait[B], pr, skip, send)
            J = new
        out.append(res)
    return out
def report(E=2, T=2, tau=2, h=1, **kw):
    lo, hi = run(**kw)
    f = lambda k, *ix: (int(lo[h][k][ix]), int(hi[h][k][ix]))
    t = T-1
    q = {'wait': f(0, t, tau-1, 0), 'probe': f(1, t, tau-1, 0), 'skip bad': f(2, t, 0), 'send bad': f(3, t, 0),
         'skip good': f(2, t, 1), 'send good': f(3, t, 1)}
    for k, (a, b) in q.items(): print(f'  {k:10s} in [{a/S:.7f}, {b/S:.7f}]')
    g = {'wait - probe': ('wait', 'probe'), 'skip - send at bad': ('skip bad', 'send bad'),
         'send - skip at good': ('send good', 'skip good')}
    ok = True
    for k, (a, b) in g.items():
        m = q[a][0]-q[b][1]; ok &= m > 0; print(f'  {k:20s} >= {m/S:.7f}', 'POSITIVE' if m > 0 else 'NOT PROVED')
    return ok
if __name__ == '__main__':
    print('Two-state example: alpha=9/10, h12=1/2, h21=1/20, switching 1/100, p=(2/5,9/10), E=2 T=2 tau=2 Cprev=bad H1')
    ok = report()
    print('Control: switching 1/10 (the paper\'s own value) must NOT certify a reversal')
    ctl = report(sw=(1, 10))
    print('ACCEPT' if ok and not ctl else 'REJECT'); sys.exit(not (ok and not ctl))
