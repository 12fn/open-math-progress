"""Two stable quintics whose leading blocks leave the Hadamard core.
Exact integers. Uses check.py's functions."""
import contextlib
import io
with contextlib.redirect_stdout(io.StringIO()):
    from check import V1, V5, block, hurwitz, leading, mul, tn

assert __debug__
for name, p in [('small example', (1, 1, 5, 4, 5, 2)),
                ('Kudra, arXiv:2605.07628, section 7, Example 1', (100, 230, 80, 164, 8, 16))]:
    h = hurwitz(p)
    t = block(h, 4)
    dets = leading(h)
    one, five = leading(mul(t, V1)), leading(mul(t, V5))
    print(name, p)
    print('  leading determinants', dets)
    print('  after the multiplier V1', one, ', after V5', five)
    lead, a, b, c, d, e = p
    # criterion for a general positive leading coefficient
    left, right = (a*b - lead*c)*(c*d - b*e), (a*d)**2
    print('  (ab-pc)(cd-be) =', left, ' a^2 d^2 =', right)
    assert min(dets) > 0 and tn(h) and tn(V1) and tn(V5)
    assert one[2] < 0 and five[3] < 0
    assert five[3] == left - right
print('all checks passed')
