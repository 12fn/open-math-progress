# Computes the numbers quoted on this page directly from the definitions of K and R, in whole numbers and fractions.
from fractions import Fraction as Q
def kr(s, d, m=None):
    # s[i] is the rank of item i in the other list, d the distances, m the item masses
    n = len(s); m = m or [1]*n
    K = sum(m[i]*m[j]*d(i, j) for i in range(n) for j in range(i+1, n) if s[i] > s[j])
    R = sum(m[i]*abs(sum(m[j]*d(i, j) for j in range(n) if s[j] <= s[i]) - sum(m[j]*d(i, j) for j in range(i+1))) for i in range(n))
    return K, R
def expect(name, got, want):
    print(name, got)
    assert got == want, (name, got, want)
# README: songs J1 R1 J2 R2 J3 R3 in the first list, R3 J2 R1 J3 R2 J1 in the second; same style 1 apart, different style 10 apart
style = 'JRJRJR'; s = (6, 3, 2, 5, 4, 1); songs = lambda i, j: 0 if i == j else 1 if style[i] == style[j] else 10
expect('README, six songs             ', kr(s, songs), (74, 68))
before = [sum(songs(i, j) for j in range(i)) for i in range(6)]; after = [sum(songs(i, j) for j in range(6) if s[j] < s[i]) for i in range(6)]
expect('README, table                 ', (before, after), ([0, 10, 11, 21, 22, 32], [32, 11, 10, 22, 21, 0]))
# parity example: 1 within a parity, h across
def parity(m, h):
    n = 2*m+2; s = [n] + [v for r in range(1, m+1) for v in (2*r+1, 2*r)] + [1]
    return s, lambda i, j: 0 if i == j else h if (i-j) % 2 else 1
for m, h in ((2, 101), (10, 1000), (100, 10**6)):
    s, d = parity(m, h); K, R = kr(s, d)
    expect('parity example m=%d h=%d' % (m, h), (K, R), ((3*m+1)*h+2*m, 2*(m+1)*h+4*m)); print('   K/R =', round(K/R, 4))
expect('six items, h=101              ', kr((6, 3, 2, 5, 4, 1), lambda i, j: 0 if i == j else 101 if (i-j) % 2 else 1), (711, 614))
s, d = parity(3, 2); K, R = kr(s, d); assert Q(K, R) == Q(8*3+2, 8*3+4)
# the interval sum of the 2010 proof for the same six items: distances from i to the items in the rank interval that i crosses
s = (6, 3, 2, 5, 4, 1); d = lambda i, j: 0 if i == j else 101 if (i-j) % 2 else 1; at = {v: i for i, v in enumerate(s)}
expect('interval sum, six items       ', sum(d(i, j) for i in range(6) for j in range(min(i, s[i]-1), max(i, s[i]-1)+1)), 1014)
# layers of a line metric
x = (0, 10, 10, 10, 10, 10, 20); s = (7, 5, 4, 3, 2, 6, 1)
expect('line example                  ', kr(s, lambda i, j: abs(x[i]-x[j])), (120, 140))
expect('line example, sum of layer R  ', sum(kr(s, lambda i, j: 10*((x[i] > c) != (x[j] > c)))[1] for c in (5, 15)), 240)
print('EXAMPLES PASSED')
