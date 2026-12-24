"""The numerical statements in the paper. Comparisons are exact, decimals are only printed."""
from fractions import Fraction as Q
from math import log, sqrt

n = lambda k: 24*4**k - 15*3**k - 9
# 9^k against n^(3/2), squared
k = next(k for k in range(1, 100) if 81**k > n(k)**3)
assert k == 41 and 81**41 > (24*4**41)**3 and 81 > 4**3          # so 9^k > n_k^(3/2) for every k >= 41
print(f'9^k first exceeds n_k^(3/2) at k={k}, n_k={n(k)}')
k = next(k for k in range(1, 100) if 81**k > (96*4**k)**3)
print(f'9^k exceeds n^(3/2) for all n < 96*4^k from k={k} on, n_k={n(k)}')
assert k == 59
low = min(range(1, 42), key=lambda k: Q(81**k, n(k)**3))
print('9^k/n_k^(3/2) for k = 1 to 7:', *(f'{9**k/n(k)**1.5:.4f}' for k in range(1, 8)), f' smallest at k={low}')
# exponents
assert 9**12 > 4**19 and 81 > 4**3
print(f'log_4 9 = {log(9, 4):.6f} > 19/12, log_3 6 = {log(6, 3):.6f}, log(27)/log(27/4) = {log(27)/log(27/4):.6f}')
assert 6**100 > 3**163
assert 12**500 > 2**1792
print(f'log_2(2 sqrt 3) = {log(2*sqrt(3), 2):.6f} > 1.792')
e, f, t = Q(1002539, 550576), Q(209357544569848128, 114631769327023765), Q(4785864240814563464816432634036471899, 2619096017836492522862695316182077572)
assert e < Q(122, 67) < f < t < Q(11, 6) and e < Q(1820892, 10**6) and f < Q(1826349, 10**6) and t < Q(18272963, 10**7)
print(f'upper bounds: Eriksson {float(e):.6f}, Iqbal {122/67:.6f}, Farnamfar {float(f):.6f}, Tomar {float(t):.7f}, Katz and Tao {11/6:.6f}')
# every n >= 96
for N in range(96, 200000):
    k = 1
    while 24*4**(k+1) <= N: k += 1
    assert n(k) <= N < 96*4**k
print('for 96 <= n < 200000 the k in the proof has n_k <= n < 96*4^k')
