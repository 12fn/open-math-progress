"""Constants of the proofs, and the sizes from which the bounds beat the earlier ones.

n is given by l = ln n. D = 1 + floor(log2 n). The floor makes the bounds jump at powers of two."""
from math import ceil, exp, floor, log, sqrt


def D(l):
    return 1+floor(l/log(2)+1e-9)


def tree(l):
    """ln of the best tree bound, n^(1-1/r)/(16000 D)^r over integers r with 2^r <= n."""
    c = log(16000*D(l))
    return max(l-l/r-r*c for r in range(1, max(2, min(3000, floor(l/log(2)))+1)))


def comb(l):
    return l-log(16006*D(l))


def last_failure(f, g, hi, step):
    """Largest l in the grid with f(l) <= g(l)."""
    return max(l for l in (step*i for i in range(1, int(hi/step))) if f(l) <= g(l))


half = lambda l: (l-log(2))/2                       # sqrt(n/2)
fm = lambda l: 2*l/3-log(128)/3                      # n^(2/3)/128^(1/3), see the paper
rows = [('tree bound > 1', tree, lambda l: 0, 1500, .05),
        ('tree bound > sqrt(n/2)', tree, half, 1500, .05),
        ('n exp(-25 sqrt(ln n ln ln n)) > sqrt(n/2)', lambda l: l-25*sqrt(l*log(max(l, 3))), half, 60000, .5),
        ('haircomb bound > 1', comb, lambda l: 0, 200, .002),
        ('haircomb bound > sqrt(n/2)', comb, half, 200, .002),
        ('haircomb bound > 0.198 n^(2/3)', comb, fm, 200, .002),
        ('haircomb bound > n^(2/3)', comb, lambda l: 2*l/3, 200, .002)]
print('bound                                        holds from about')
for name, f, g, hi, step in rows:
    print(f'{name:44s} n = 10^{last_failure(f, g, hi, step)/log(10):.1f}')

# For all larger n: r = 4 suffices for trees, and the differences increase with n.
l = 108*log(10)
real_D = lambda l: 1+l/log(2)
assert l*3/4-4*log(16000*real_D(l)) > half(l) and 1/4 > 4/l
l = 18*log(10)
assert l-log(16006*real_D(l)) > 2*l/3 and 1/3 > 1/l
print('n >= 10^108: n^(3/4)/(16000 D)^4 > sqrt(n/2);  n >= 10^18: n/(16006 D) > n^(2/3)')

# Constants in the proofs.
assert round(1/128**(1/3), 3) == .198
assert 4+1+8+19 == 32 and 7+1+6+4 == 18                                      # 32 positions
assert all((3*L//4)-(L//4) >= L/2-1 >= L/3 for L in range(28, 5000))          # number of bases
assert 6*8*8 == 384 and 3*384 == 1152 and 1152/24 == 48                      # 24 |C| >= L/48
assert 64*49+2 == 3138 < 4000 and 64*4 == 256 < 4000                         # height estimate
assert 4*4000 == 16000 and 3*2 == 6                                          # haircombs
assert 16000/4003 > 3.5                                                      # last step for trees
# The display with 25 sqrt(t u), for t from ln 16 to 10000.
t = log(16)
while t < 10000:
    u = log(t)
    k = sqrt(t*u)
    r = 1+floor(t/k)
    assert u >= 1 and exp(min(k, 50)) >= 2 and D(t) <= 2*t and r <= 1+sqrt(t/u)+1e-9
    assert k+r*log(16000*D(t)) <= 25*k
    t += .05
print('constants of the proofs: all relations hold')
