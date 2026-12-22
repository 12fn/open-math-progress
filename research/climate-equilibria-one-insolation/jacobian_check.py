"""Compare the Jacobian formula in check_297.py with finite differences.

By the mean value theorem F_i(d + R e_j) - F_i(d) must lie in R times the
enclosure of J_ij over the box. Flipping the sign of the jump term must fail."""
import inspect
import check_297 as c
from bounds import I, S, box

def compare(system):
    total = bad = 0
    for line in open('profiles.txt'):
        t, *e = map(box, line.split())
        warm = t.lo > -S
        if not e:
            continue
        F = system(warm, e)[0]
        J = system(warm, [I(x.lo-c.R, x.hi+c.R) for x in e])[1]
        for j in range(len(e)):
            moved = list(e)
            moved[j] = I(e[j].lo+c.R, e[j].hi+c.R)
            G = system(warm, moved)[0]
            for i in range(len(e)):
                d = G[i]-F[i]
                total += 1
                bad += d.hi*S < J[i][j].lo*c.R or d.lo*S > J[i][j].hi*c.R
    return total, bad

total, bad = compare(c.system)
assert bad == 0
source = inspect.getsource(c.system)
assert source.count('d[j]*basis') == 1
space = dict(vars(c))
exec(source.replace('d[j]*basis', '-d[j]*basis'), space)
assert compare(space['system']) == (total, total)
print(f'PASS: {total} Jacobian entries consistent with differences, '
      'all inconsistent after the sign flip')
