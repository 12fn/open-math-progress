"""Generate the polynomials by specialization and Sylvester determinants."""
import json
from math import factorial
from pathlib import Path
from cases import CASES


def det(mat, mod):
    # Pivoted Gaussian elimination modulo a prime, Bareiss over the integers.
    n = len(mat)
    sign, denom, lead = 1, 1, 1
    for i in range(n-1):
        k = next((k for k in range(i,n) if mat[k][i]), None)
        if k is None:
            return 0
        if i != k:
            sign = -sign
            mat[i], mat[k] = mat[k], mat[i]
        row = mat[i]
        pivot = row[i]
        if mod:
            inv = pow(pivot, -1, mod)
            lead = lead * pivot % mod
            for v in mat[i+1:]:
                if v[i]:
                    fac = inv * v[i] % mod
                    for j in range(i+1,n):
                        v[j] = (v[j] - fac * row[j]) % mod
        else:
            for v in mat[i+1:]:
                for j in range(i+1,n):
                    v[j], r = divmod(v[j]*pivot - v[i]*row[j], denom)
                    assert not r
            denom = pivot
    result = sign * lead * mat[-1][-1]
    return result % mod if mod else result


def specialize(case, t):
    mod, p, q, r, s, (a, b, c, d, m, n) = case
    def row(degree, power, mass, force, z, w):
        poly = [1]
        for u,v in [force]*power + [z,w]*degree:
            poly = [u*x+v*y for x,y in zip(poly+[0], [0]+poly)]
        poly[0] -= mass**power*t**(2*degree)
        return [x % mod if mod else x for x in reversed(poly)]
    z0, w0 = b*(1-t), d*(1-t)
    f = row(p,q,m,(0,1),(a*t+z0,a-b),(c*t+w0,c-d))
    g = row(r,s,n,(1-t,-1),(b*t+z0,a-b),(d*t+w0,c-d))
    def shifts(h,k):
        return [[0]*i+h+[0]*(k-i-1) for i in range(k)]
    return det(shifts(f,len(g)-1)+shifts(g,len(f)-1),mod)


def interpolate(v, mod):
    out = [0]*len(v)
    basis = [1]
    for i in range(len(v)):
        if mod:
            c = v[0] * pow(factorial(i),-1,mod) % mod
        else:
            c, rem = divmod(v[0],factorial(i))
            assert rem == 0
        for j,a in enumerate(basis):
            out[j] += a*c
            if mod:
                out[j] %= mod
        basis = [a-i*b for a,b in zip([0]+basis,basis+[0])]
        v = [b-a for a,b in zip(v,v[1:])]
        if mod:
            v = [x % mod for x in v]
            basis = [x % mod for x in basis]
    while out and out[-1] == 0:
        out.pop()
    assert out
    return out


def generate(case):
    mod,p,q,r,s,_ = case
    bound = (2*p+q)*(2*r+s)
    a = interpolate([specialize(case,t) for t in range(bound+1)],mod)
    order = next(i for i,c in enumerate(a) if c)
    print(case[:5], 'degree', len(a)-1, 'ord', order, 'length',len(a)-1-order,flush=True)
    return {'input':case, 'coeffs':a}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    # Reserve a CPU for the driver.
    import subprocess, sys
    if len(sys.argv) > 1:
        worker = int(sys.argv[1])
        assert worker in range(3)
        rows = [generate(case) for case in CASES[worker::3]]
        Path(__file__).with_name(f'part{worker}.json').write_text(json.dumps(rows)+'\n')
    else:
        tasks = [subprocess.Popen([sys.executable, '-B', __file__, str(i)]) for i in range(3)]
        status = [p.wait() for p in tasks]
        assert not any(status)
