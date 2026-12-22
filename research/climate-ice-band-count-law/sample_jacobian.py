"""Compare the Jacobian formula in samples.py with finite differences.

The contraction test in samples.py would reject a badly wrong Jacobian but
does not identify the formula, so test it separately. By the mean value
theorem F_i(x + R e_j) - F_i(x) lies in R times the enclosure of J_ij over
the box. Flipping the sign of the jump term must fail wherever it is used."""
import inspect
import samples
from certify import I, S, box, center

R = S//10**17
points = []
verify = samples.verify

def record(m, s, contact, guess):
    points.append((s, contact, [center(box(str(v))) for v in guess]))
    return verify(m, s, contact, guess)

samples.verify = record
for m in (40, 41):
    for s in (1, -1):
        samples.check_sample(m, s)

def compare(residual):
    total = bad = 0
    for s, contact, x in points:
        F = residual(x, s, contact)[0]
        J = residual([I(t.lo-R, t.hi+R) for t in x], s, contact)[1]
        for j, t in enumerate(x):
            moved = list(x)
            moved[j] = I(t.lo+R, t.hi+R)
            G = residual(moved, s, contact)[0]
            for i in range(len(F)):
                if contact and j == len(x)-1 and residual is not samples.residual:
                    continue    # the Q column has no jump term
                d = G[i]-F[i]
                total += 1
                bad += d.hi*S < J[i][j].lo*R or d.lo*S > J[i][j].hi*R
    return total, bad

total, bad = compare(samples.residual)
assert bad == 0, bad
source = inspect.getsource(samples.residual)
assert source.count('d[j]*basis') == 1
space = dict(vars(samples))
exec(source.replace('d[j]*basis', '-d[j]*basis'), space)
tried, caught = compare(space['residual'])
print(f'PASS: {len(points)} profiles, {total} Jacobian entries consistent with '
      f'differences; {caught} of {tried} inconsistent after the sign flip')
assert caught == tried
