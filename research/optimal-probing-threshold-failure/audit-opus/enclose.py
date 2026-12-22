"""Rigorous enclosures of J* and of the action costs in equation (7), any finite channel, integers only.
Lower run starts at 0 and uses 0 beyond age M; upper run starts at the never-send cost N(T) and uses N(T)
beyond age M. All divisions round down (lower run) or up (upper run). The Bellman operator is monotone and
0 <= J* <= N, so every iterate encloses J*. P^k is computed exactly and enclosed on a grid of 1/G."""
import sys
import numpy as np
from fractions import Fraction as F
S, G = 10**8, 10**7
def ints(fr):
    den = int(np.lcm.reduce([x.denominator for x in fr])); return [int(x*den) for x in fr], den
def run(P, p, alpha, h12, h21, arr, B, EP=1, ES=1, M=120, steps=160):
    P = [[F(x) for x in r] for r in P]; p = [F(x) for x in p]; al = F(alpha); m = len(p); K = EP+ES
    arr = [F(x) for x in arr]; assert sum(arr) == 1 and all(sum(r) == 1 and min(r) >= 0 for r in P)
    hop = [[1-F(h21), F(h21)], [F(h12), 1-F(h12)]]           # H2 row, H1 row
    never = lambda t: -((-(F(t)/(1-al)+al/(1-al)**2)*S)//1)
    lo = np.zeros((M, m, m), dtype=np.int64); hi = lo.copy()
    D = int(np.lcm.reduce([x.denominator for r in P for x in r])); A = [[int(x*D) for x in r] for r in P]
    Q = [[int(i == j) for j in range(m)] for i in range(m)]; den = 1
    for k in range(M):
        Q = [[sum(Q[i][z]*A[z][j] for z in range(m)) for j in range(m)] for i in range(m)]; den *= D
        for i in range(m):
            for j in range(m): lo[k, i, j] = Q[i][j]*G//den; hi[k, i, j] = -(-Q[i][j]*G//den)
    T = np.arange(1, M+1, dtype=np.int64); out = []
    for up in (False, True):
        div = (lambda a, b: -((-a)//b)) if up else (lambda a, b: a//b)
        L = hi if up else lo
        J = np.zeros((B+1, M+2, M+2, m, 2), dtype=np.int64)     # E, T, tau, Cprev, H (0 dry, 1 on)
        if up:
            for t in range(M+2): J[:, t] = int(never(max(t, 1)))
        for _ in range(steps):
            new = J.copy(); res = {}
            for h in (0, 1):
                law = {}                                        # weights on (arrivals, next H), discounted
                for n, a in enumerate(arr if h else [F(1)]):
                    for z in (0, 1): law[n, z] = al*a*hop[h][z]
                w, d = ints(list(law.values())); X = 0
                assert int(J.max())*max(d, 2*G) < 2**62           # no int64 overflow
                for (n, z), q in zip(law, w):
                    if q: X = X + q*J[np.minimum(np.arange(B+1)+n, B)][..., z]
                C = div(X, d)
                wait = (T*S)[None, :, None, None] + C[:, 2:, 2:]
                skip = (T*S)[None, :, None] + C[ES:B-EP+1, 2:, 1]
                send = np.stack([div((q.denominator-q.numerator)*((T*S)[None, :]+C[:B-K+1, 2:, 1, i])
                                     + q.numerator*C[:B-K+1, 1:2, 1, i], q.denominator) for i, q in enumerate(p)], 2)
                best = np.minimum(skip, send)
                probe = np.stack([div(sum(L[None, None, :, c, j]*best[:, :, j][:, :, None] for j in range(m)), G)
                                  for c in range(m)], 3)
                new[:, 1:M+1, 1:M+1, :, h] = wait
                new[K:, 1:M+1, 1:M+1, :, h] = np.minimum(wait[K:], probe)
                res[h] = (wait[K:], probe, skip, send)
            J = new
        out.append(res)
    return out
def report(name, P, p, E, T, tau, c, h, low, high, B, EP=1, ES=1, **kw):
    print(name); l, u = run(P, p, B=B, EP=EP, ES=ES, **kw); e = E-EP-ES; t = T-1
    w = lambda r: r[h][0][e, t, tau-1, c]; q = lambda r: r[h][1][e, t, tau-1, c]
    for i in range(len(p)):
        a, b, x, y = l[h][2][e,t,i], u[h][2][e,t,i], l[h][3][e,t,i], u[h][3][e,t,i]
        print(f'   p={str(p[i]):5s} skip in [{a/S:.5f},{b/S:.5f}] send in [{x/S:.5f},{y/S:.5f}]',
              'SEND strictly' if y < a else 'SKIP strictly' if b < x else 'undecided')
    g = [w(l)-q(u), l[h][2][e,t,low]-u[h][3][e,t,low], l[h][3][e,t,high]-u[h][2][e,t,high]]
    print('   wait-probe >= %.5f, skip-send at low >= %.5f, send-skip at high >= %.5f' % tuple(x/S for x in g))
    return min(g) > 0
Pm = [['4/5','1/5','0'],['1/10','1/10','4/5'],['0','1/10','9/10']]
paper = dict(h12='3/10', h21='3/10', arr=['3/5','2/5'], B=9)
if __name__ == '__main__':
    ok = report('A. Three states, all other parameters from Section VI-C, alpha=9/10, E=3 T=6 tau=6 Cprev=good H2',
        Pm, ['2/5','1/2','9/10'], 3, 6, 6, 2, 0, 0, 1, alpha='9/10', M=170, steps=330, **paper)
    ok &= report('B. Same, alpha=4/5, E=3 T=4 tau=4 Cprev=middle H2',
        Pm, ['2/5','1/2','9/10'], 3, 4, 4, 1, 0, 0, 1, alpha='4/5', M=120, steps=160, **paper)
    s = [['99/100','1/100'],['1/100','99/100']]
    ok &= report('C. Two states, alpha=9/10, E=2 T=2 tau=2 Cprev=bad H1', s, ['2/5','9/10'], 2, 2, 2, 0, 1, 0, 1,
        alpha='9/10', h12='1/2', h21='1/20', arr=['0','1'], B=2, M=170, steps=330)
    o = lambda *t: [str(F(1,500)+F(99,100)*F(t.count(j), len(t))) for j in range(5)]
    ok &= report("D. The submitted five-state example", [o(1,2),o(3),o(4),o(3),o(4)], ['1/2','1/4','1/3','1/100','99/100'],
        3, 2, 1, 0, 0, 1, 2, alpha='1/2', h12='1/100', h21='1/100', arr=['0','1'], B=3, M=60, steps=60)
    i5 = ['1/5','3/10','1/2']
    ctl = report('Control (must fail): i.i.d. channel, where the paper proves a threshold', [i5]*3, ['2/5','1/2','9/10'],
        3, 12, 2, 2, 0, 0, 1, alpha='9/10', M=170, steps=330, **paper)
    print('ACCEPT' if ok and not ctl else 'REJECT'); sys.exit(not (ok and not ctl))
