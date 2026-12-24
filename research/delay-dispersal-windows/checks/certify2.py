# Second exact program for the nine examples.  It shares no code with certify.py and uses another method.
# Whole-number arithmetic from the standard library only.
#   exp:     bounds for exp(+x) from the series with positive terms, then the reciprocal  (certify.py: alternating series)
#   lambda:  for a positive vector u and a matrix A >= 0,  min (A u)_i/u_i <= lambda <= max (A u)_i/u_i   (certify.py: pivots)
# The vector u may come from anywhere.  Only the last step, the two bounds, has to be trusted.
# usage: python3 certify2.py                       the nine examples; prints lambda - 1 at every listed delay
#        python3 certify2.py --altered dispersal   a wrong dispersal value; must end with REJECTED and exit code 1
import sys
from fractions import Fraction as F
if not __debug__: sys.exit('refusing to run under -O')
BITS = 420
ONE = 1 << BITS

def reject(msg):
    print('REJECTED:', msg); sys.exit(1)

def exp_minus(x):
    """integers lo, hi with lo/ONE <= exp(-x) <= hi/ONE, for a rational x >= 0"""
    halvings = 0
    while x > 1: x /= 2; halvings += 1
    lo = hi = tlo = thi = ONE
    for k in range(1, 90):                                     # term k is x^k/k!, rounded down and up
        tlo = tlo * x.numerator // (x.denominator * k)
        thi = -(-thi * x.numerator // (x.denominator * k))
        lo += tlo; hi += thi
    hi += 2 * thi                                              # tail after term 89: at most (x/90)(1+...) times it
    for _ in range(halvings): lo = lo * lo >> BITS; hi = -(-hi * hi >> BITS)
    return ONE * ONE // hi, -(-ONE * ONE // lo)

def solve(M, b):
    """Gauss elimination in fractions, results cut to BITS bits (needs no rounding control: it only proposes u)"""
    n = len(b); M = [r[:] + [y] for r, y in zip(M, b)]
    cut = lambda v: F(round(v * ONE), ONE)
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(M[i][k])); M[k], M[p] = M[p], M[k]
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            for j in range(k, n + 1): M[i][j] = cut(M[i][j] - f * M[k][j])
    x = [F(0)] * n
    for k in reversed(range(n)): x[k] = (M[k][n] - sum(M[k][j] * x[j] for j in range(k + 1, n))) / M[k][k]
    return x

def bracket(S, glo, ghi, u):
    """the two bounds for the largest eigenvalue of S diag(g), glo <= g <= ghi, from a positive vector u"""
    n = len(u)
    lo = min(sum(S[i][j] * glo[j] * u[j] for j in range(n)) / u[i] for i in range(n))
    hi = max(sum(S[i][j] * ghi[j] * u[j] for j in range(n)) / u[i] for i in range(n))
    return lo, hi

def self_test():
    """exp(-1) against its decimals, exp(-x) against exp(-1) for whole x, and the bounds for a known eigenvalue and a poor vector"""
    e1 = F(36787944117144232159552377016146086744581113103176, 10 ** 50)
    lo, hi = exp_minus(F(1))
    if not (F(lo, ONE) < e1 + F(1, 10 ** 50) and e1 < F(hi, ONE) and hi - lo < ONE >> 300): reject('self-test: exp(-1)')
    for x in (F(1, 7), F(3, 8), F(5, 2), F(20)):                # exp(-x)^k = exp(-1)^(k x)
        k = x.denominator; a, b = exp_minus(x)
        if F(b, ONE) ** k < F(lo, ONE) ** (k * x) or F(a, ONE) ** k > F(hi, ONE) ** (k * x) or b - a > ONE >> 300: reject('self-test: exp(-%s)' % x)
    A = [[F(2), F(1)], [F(1), F(2)]]                            # largest eigenvalue 3; for u = (1, 2) the quotients are 4 and 5/2
    if bracket(A, [F(1)] * 2, [F(1)] * 2, [F(1), F(2)]) != (F(5, 2), F(4)): reject('self-test: bounds for a known eigenvalue')

def perron_bounds(S, m, c, t):
    """rational lo <= lambda(t) <= hi"""
    n = len(m); e = [exp_minus(a * t) for a in m]
    glo = [F(p[0], ONE) * (1 + b * t) for p, b in zip(e, c)]
    ghi = [F(p[1], ONE) * (1 + b * t) for p, b in zip(e, c)]
    u = [F(1)] * n
    for _ in range(60):                                        # inverse iteration, the shift approaches lambda from above
        Au = [sum(S[i][j] * ghi[j] * u[j] for j in range(n)) for i in range(n)]
        r = [a / b for a, b in zip(Au, u)]; top = max(r)
        if top - min(r) < F(1, 1 << 220): break
        z = solve([[(top if i == j else 0) - S[i][j] * ghi[j] for j in range(n)] for i in range(n)], u)
        big = max(z); u = [F(round(v / big * ONE), ONE) for v in z]
        if min(u) <= 0: reject('no positive test vector')
    if min(u) <= 0: reject('no positive test vector')
    return bracket(S, glo, ghi, u)

def island(pi, d):
    """a share 1-d stays, a share d enters a pool and settles in patch i with probability pi_i"""
    n = len(pi); d = F(d)
    return [[(1 - d if i == j else F(0)) + d * F(pi[i]) for j in range(n)] for i in range(n)]

def swap(d): d = F(d); return [[1 - d, d], [d, 1 - d]]

def four():
    w = {(1, 4): '0.049491', (3, 4): '0.00022562', (1, 2): '0.0000000000175', (1, 3): '0.000000000000017',
         (2, 3): '0.00000000000002', (2, 4): '0.000000000000016'}
    S = [[F(w.get((min(i, j), max(i, j)), '0')) for j in range(1, 5)] for i in range(1, 5)]
    for i in range(4): S[i][i] = 1 - sum(S[i])
    return S

# name, S, m, c, delays, signs of lambda-1, stationary weights pi
half = ['1/2', '1/2']
EXAMPLES = [
 ('1  two patches, m=(10,0.01), c=(50,0.1), d=0.3',          swap('0.3'),      ['10', '0.01'], ['50', '0.1'], ['0.05', '2', '50', '2000'], '+-+-', half),
 ('2  two patches, m=(5,1), c=(0,6.475), d=0.6458',          swap('0.6458'),   ['5', '1'], ['0', '6.475'], ['0.063', '0.315', '0.69', '6'], '+-+-', half),
 ('3  two patches, m=(5,1), c=3.0916 in both, d=0.38784',    swap('0.38784'),  ['5', '1'], ['3.0916'] * 2, ['0.042', '0.204', '0.435', '6'], '+-+-', half),
 ('4  two patches, m=(2,1), c=1.50128 in both, d=0.105776',  swap('0.105776'), ['2', '1'], ['1.50128'] * 2, ['0.0126', '0.0547', '0.101', '6'], '+-+-', half),
 ('5  two patches, m=(1.5,1), c=1.25012667 in both, d=0.039275', swap('0.039275'), ['1.5', '1'], ['1.25012667'] * 2, ['0.005', '0.022', '0.0396', '6'], '+-+-', half),
 ('6  three patches, equal m, island d=0.014836',            island(['1/3'] * 3, '0.014836'), ['1'] * 3, ['1.119115', '0.94075', '0.94075'], ['0.0045', '0.0193', '0.0344', '5'], '+-+-', ['1/3'] * 3),
 ('7  ten patches, equal m, island d=0.1341',                island(['1/10'] * 10, '0.1341'), ['1'] * 10, ['1.64511'] + ['0.94377'] * 9, ['0.0386', '0.1516', '0.2713', '5'], '+-+-', ['1/10'] * 10),
 ('8  two patches, equal m, S not symmetric, pool (1/3,2/3), d=0.014836', island(['1/3', '2/3'], '0.014836'), ['1'] * 2, ['1.119115', '0.94075'], ['0.0045', '0.0193', '0.0344', '5'], '+-+-', ['1/3', '2/3']),
 ('9  four patches, equal m, symmetric S',                   four(), ['1'] * 4, ['0.7269402006', '1.0000381907', '1.0081711804', '1.2648530006'],
      ['0.000038', '0.000116', '0.00327', '0.0362', '0.0777', '5'], '+-+-+-', ['1/4'] * 4),
]

def main(argv):
    if argv not in ([], ['--altered', 'dispersal']):
        print('usage: python3 certify2.py [--altered dispersal]', file=sys.stderr); return 64
    self_test()
    ex = EXAMPLES
    if argv: ex = [('4 with d=0.106', swap('0.106')) + EXAMPLES[3][2:]]
    for name, S, m, c, ts, want, pi in ex:
        n = len(m); m = [F(x) for x in m]; c = [F(x) for x in c]; pi = [F(x) for x in pi]
        if any(sum(S[i][j] for i in range(n)) != 1 for j in range(n)): reject(name + ': a column of S does not sum to 1')
        if min(min(r) for r in S) <= 0: reject(name + ': S has an entry that is not positive')
        if [sum(S[i][j] * pi[j] for j in range(n)) for i in range(n)] != pi or sum(pi) != 1: reject(name + ': pi is not the stationary vector')
        if sum(p * x for p, x in zip(pi, c)) <= sum(p * x for p, x in zip(pi, m)): reject(name + ': mean c is not above mean m')
        if name[0] in '6789' and len(set(m)) != 1: reject(name + ': mortality is not equal')
        if name[0] in '679' and any(S[i][j] != S[j][i] for i in range(n) for j in range(n)): reject(name + ': S is not symmetric')
        got, show = '', []
        for t in ts:
            lo, hi = perron_bounds(S, m, c, F(t))
            if not lo <= hi or hi - lo > F(1, 10 ** 50): reject('%s: bounds too wide at t = %s' % (name, t))
            got += '+' if lo > 1 else '-' if hi < 1 else '?'
            show.append('%.3g' % float(lo - 1))
        if got != want: reject('%s: signs of lambda-1 are %s, claimed %s' % (name, got, want))
        print(name); print('     t        =', ', '.join(ts)); print('     lambda-1 =', ', '.join(show), ' signs', got, ' ranges of survival: at least', want.count('+'))
    print('ALL NINE EXAMPLES CERTIFIED (second program)')
    return 0

if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
