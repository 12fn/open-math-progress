"""Exponents, parameters and thresholds. Fractions are exact; sizes that are astronomically large are given by log10."""
from fractions import Fraction as F
from math import comb, log10, log2

def family(r):
    """The numbers u_0 > u_1 > ... > u_b = 3 and q_1, ..., q_b of Section 5, with b = r-1."""
    u = [3, 5, 17]
    while len(u) < r:
        u.append(2*u[-1]-1)
    u = u[:r][::-1]
    q = [51 if (a, b) == (17, 5) else comb(a, b) for a, b in zip(u, u[1:])]
    P = 1
    for x in q:
        P *= x
    return u, q, P

print('Exponents of n in the bounds for the size of twins')
print(' r   earlier   by blocks   Theorem 1   upper bound')
for r in range(3, 11):
    old, blocks, new, top = F(3, 5*(2**(r-1)-1)), F(1, r), F(3, 3*r-1), F(2, r+1)
    assert old < blocks < new < top
    print(f'{r:2}   {str(old):>7}   {str(blocks):>9}   {str(new):>9}   {str(top):>11}      '
          f'{float(old):.4f} {float(blocks):.4f} {float(new):.4f} {float(top):.4f}')
assert F(3, 3*2-1) == F(3, 5)

print('\nTheorem 8: list of the u, P, and gain over Theorem 1')
for r in range(3, 9):
    u, q, P = family(r)
    gain = F(3)/(3*r-1-F(r-2, P)) - F(3, 3*r-1)
    assert P >= 510*2**(r-3) and F(r-2, P) <= F(1, 510)
    if r == 3:
        assert (P, F(3)/(8-F(1, P)), gain) == (510, F(1530, 4079), F(3, 32632))
        print('  r=3: exponent 1530/4079 =', round(1530/4079, 7), ' eta =', (1+F(1, P))/3)
    lg = log10(gain.numerator)-log10(gain.denominator)
    print(f'  r={r}: u = {u}, P = 10^{log10(P):.1f}, gain 10^{lg:.1f}' + (f' = {float(gain):.2e}' if r == 3 else ''))

const = {}
print('\nThresholds: every condition on K_0 used in Section 4, with k = K_0^(1/8), and the resulting sizes')
for r in range(3, 9):
    u, q, P = family(r)
    for name, m, gamma, C in (('Theorem 1', 3, F(0), r-1), ('Theorem 8', u[0], F(r-2, P), (4*(r-1))**(r-1)*P)):
        eta = (1+gamma)/3
        alpha = F(1, 3*r**r)
        delta = alpha/(16*m)
        k = 4096*r*r/delta
        assert F(1, 3) <= eta <= F(3, 8) and k.denominator == 1
        # K^(1-eta) >= k^5, K^(1-2 eta) >= k^2, K^(1-2 eta-1/8) >= k
        assert delta*k**5 >= 2
        assert F(3*r*r, 2)/delta/k**2 <= F(1, 6)
        assert 48*r*r/delta/k <= F(1, 2)
        assert 2+r*8*log2(k) <= 16*r*k
        # the constant c is smaller than the constants in the two easy cases, C^(1/3) >= 1
        assert (2*m)**(1/3)/36 >= 1/64 and alpha*delta/(12*r*64*m) <= alpha/(16*r*r) <= F(1, 4*r*r)
        if r == 3:
            K0 = 8*log10(k)
            a = 1/(r-eta)
            lc = log10(alpha)+log10(delta)-log10(12*r*64*m)-log10(C)/3
            print(f'  {name}, r={r}: K_0 = 10^{K0:.1f}, n = 10^{K0*float(r-eta):.0f}, c = 10^{lc:.1f}')
            # c n^a against the block bound (n/2)^(1/r)/(4 r^2), rounding ignored
            const[name] = lc
            lead = (-log10(4*r*r)-log10(2)/r-lc)/float(a-F(1, r))
            print(f'     c n^a exceeds the block bound (n/2)^(1/3)/36 from about n = 10^{lead:.0f} on')
digits = (const['Theorem 1']-const['Theorem 8'])/(3/32632)
print(f'  r=3: the bound of Theorem 8 exceeds that of Theorem 1 from about n = 10^{digits:.0f} on')
print('all conditions hold for r = 3, ..., 8')

print('\nLimits of the method for r = 3')
print('  all tail signatures free: eta = 2/3, exponent', 1/(3-F(2, 3)))
print('  eta = 1 would be needed for the conjecture: exponent', 1/(3-F(1)))
print('  without the tree: eta = 1/4, exponent', 1/(3-F(1, 4)))
