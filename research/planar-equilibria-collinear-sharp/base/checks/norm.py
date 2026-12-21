"""Verify three-site determinants by iterated cubic norms. No generator imports."""
import json
from math import prod
from fractions import Fraction
from pathlib import Path


def times(a, b, cubes):
    out = {}
    for u, x in a.items():
        for v, y in b.items():
            f = x*y
            r = []
            for i, (j, k) in enumerate(zip(u, v)):
                if j + k >= 3:
                    f *= cubes[i]
                r.append((j+k) % 3)
            w = tuple(r)
            out[w] = out.get(w, 0) + f
    return out


def norm(poly, cubes):
    if not cubes:
        return poly.get((), 0)
    a, b, c = ({u[:-1]: x for u, x in poly.items() if u[-1] == j}
               for j in range(3))
    d = cubes[-1]
    out = {}
    for x, y, z, scale in [(a,a,a,1), (b,b,b,d), (c,c,c,d*d), (a,b,c,-3*d)]:
        for key, val in times(times(x, y, cubes[:-1]), z, cubes[:-1]).items():
            out[key] = out.get(key, 0) + val * scale
    return norm(out, cubes[:-1])


def check_value(p, m, t):
    # First solve h_1+h_2=1-t and p_1*h_1+p_2*h_2=-p_3*t.
    assert p[1] == p[0]+1
    h0 = (1-t)*p[1] + p[2]*t
    h = [h0, 1-t-h0, t]
    cubes = [x*x*y for x, y in zip(m, h)]
    lin = {(0,0,0): 0}
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        coeff = (p[k]-p[j])*h[j]*h[k]
        lin[tuple(int(i == q) for q in range(3))] = coeff
        lin[(0,0,0)] -= coeff*h[i]*p[i]**2
    return norm(lin, cubes)


def order(coeffs, x):
    # Taylor coefficients by Horner shift.
    shifted = []
    for c in reversed(coeffs):
        shifted = [sum(pair) for pair in zip([c]+shifted, [a*x for a in shifted]+[0])]
    return next(i for i, v in enumerate(shifted) if v)


def check(rows):
    inputs = [
        ([1],[2]), ([1,2],[2,3]), ([1,2,4],[2,3,5]),
        ([0,1],[2,3]), ([0,1,4],[2,3,5]), ([0,1,4],[2,1,2])]
    assert [(r['centers'],r['masses']) for r in rows] == inputs
    for r in rows:
        p, m = r['centers'], r['masses']
        n = len(p)
        assert r['axis_degrees'] == [2*n+1]*(2**n)
        if n < 3:
            off = 18 if n == 2 and prod(p) else 0
        else:
            a = r['determinant']
            assert 0 < len(a) <= 82 and a[-1] != 0
            assert all(type(v) is int for v in a)
            for t in range(-85, -3):
                assert sum(v * t**j for j, v in enumerate(a)) == check_value(p, m, t)
            poles = {Fraction(0), Fraction(p[1], p[1]-p[2]), Fraction(p[0], p[0]-p[2])}
            removed = {str(x): order(a, x) for x in poles}
            assert r['removed'] == removed
            off = 2*(len(a)-1-sum(removed.values()))
        assert r['L_zero_length'] == off
        assert r['length'] == (2*n+1)*2**n + off


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    cert = json.loads(Path(__file__).with_name('saturation.json').read_text())
    check(cert)
    for key in ['determinant', 'removed', 'axis_degrees', 'length']:
        trial = json.loads(json.dumps(cert))
        val = trial[2][key]
        if key == 'length':
            trial[2][key] += 1
        else:
            val['0' if key == 'removed' else 0] += 1
        try:
            check(trial)
        except AssertionError:
            continue
        raise RuntimeError('Accepted corrupted ' + key)
    print('Cubic norm checks passed. Rejected four certificate mutations.')
