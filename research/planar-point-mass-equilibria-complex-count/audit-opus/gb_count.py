"""Exact length of the physical signed system via Groebner basis mod a prime.
Formulation (isomorphic to the saturated system): variables x,y,s_1..s_n with s_i = 1/r_i:
   s_i^2 * ((x-p_i)^2+(y-q_i)^2) = 1,
   x = sum m_i (x-p_i) s_i^3,   y = sum m_i (y-q_i) s_i^3.
Length = number of standard monomials of a grevlex GB (zero-dim check included)."""
import sys, random, itertools, time
import sympy as sp

def count(n, seed, prime):
    rnd = random.Random(seed)
    x, y = sp.symbols('x y'); S = sp.symbols('s1:%d' % (n+1))
    P = [rnd.randint(-50, 50) for _ in range(n)]; Q = [rnd.randint(-50, 50) for _ in range(n)]
    M = [rnd.randint(1, 30) for _ in range(n)]
    eqs = [S[i]**2*((x-P[i])**2+(y-Q[i])**2)-1 for i in range(n)]
    eqs.append(x - sum(M[i]*(x-P[i])*S[i]**3 for i in range(n)))
    eqs.append(y - sum(M[i]*(y-Q[i])*S[i]**3 for i in range(n)))
    gens = (x, y) + tuple(S)
    t = time.time()
    G = sp.groebner(eqs, *gens, order='grevlex', modulus=prime)
    lts = [sp.Poly(g, *gens).monoms(order='grevlex')[0] for g in G.exprs]
    nv = len(gens)
    # zero-dim: each variable has a pure power leading term
    pure = {}
    for lt in lts:
        nz = [k for k in range(nv) if lt[k] > 0]
        if len(nz) == 1:
            pure[nz[0]] = min(pure.get(nz[0], 10**9), lt[nz[0]])
    assert len(pure) == nv, "not zero-dimensional"
    # enumerate standard monomials
    bounds = [pure[k] for k in range(nv)]
    cnt = 0
    for mon in itertools.product(*[range(b) for b in bounds]):
        if not any(all(mon[k] >= lt[k] for k in range(nv)) for lt in lts):
            cnt += 1
    return dict(n=n, seed=seed, prime=prime, centres=list(zip(P, Q)), masses=M, length=cnt, secs=round(time.time()-t, 1))

if __name__ == '__main__':
    n = int(sys.argv[1]); seeds = [int(a) for a in sys.argv[2].split(',')]
    prime = int(sys.argv[3]) if len(sys.argv) > 3 else 32003
    for sd in seeds:
        print(count(n, sd, prime), flush=True)
