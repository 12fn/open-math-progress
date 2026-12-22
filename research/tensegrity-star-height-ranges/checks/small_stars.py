"""Exact signs showing three separate ranges for the stars n = 28,...,33, v = 1.

Each height below is rational and each sign is decided exactly in the real cyclotomic field.
Signs +,-,+,-,+ force four roots, and proof.md section 3 allows no more than four."""
from fractions import Fraction as F
from heights import parameters, polynomial, evaluate

CASES = {28: ('0.734', '0.05 0.12 1 2.4 4'),
         29: ('0.73', '0.05 0.12 1 2.6 5'),
         30: ('0.725', '0.04 0.12 1 2.6 5'),
         31: ('0.72', '0.04 0.12 1 2.6 5'),
         32: ('0.72', '0.04 0.12 1 2.6 6'),
         33: ('0.71', '0.03 0.12 1 2.6 6')}


def test():
    for n, (g, heights) in CASES.items():
        g = F(g)
        R = polynomial(*parameters(n, 1), 1, g*g)    # the sextic at K = 1 + H/g
        signs = [evaluate(R, F(h)/g).sign() for h in heights.split()]
        assert signs == [1, -1, 1, -1, 1], (n, signs)
        print('n=%d g=%s: signs + - + - + at H = %s' % (n, float(g), heights))
    print('OK  three ranges for n = 28 to 33 with v = 1')


if __name__ == '__main__':
    test()
