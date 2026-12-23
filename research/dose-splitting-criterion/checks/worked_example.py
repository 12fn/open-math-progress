"""The small examples on the front page, in 40-digit arithmetic (standard library only).
alpha=(2.2,0.2), beta=b for both types, cap 2 per window, two windows, total 2. No growth, instantaneous windows,
steady-state start, weights (1,1), windows one time unit apart. Usage: python3 checks/worked_example.py"""
from decimal import Decimal as D, getcontext
getcontext().prec = 40
al = (D('2.2'), D('0.2')); cap = D(2)
cosh = lambda z: (z.exp() + (-z).exp())/2
threshold = 4/cap**2*cosh((al[0]-al[1])*cap/4).ln()
print('threshold 4/Dmax^2 ln cosh(|a1-a2|Dmax/4) = ln cosh 1 = %.6f' % threshold)
w = al[0].exp()/(al[0].exp() + al[1].exp())           # weight for which the half amount is the worst place
print('w = %.6f' % w)
def value(amounts, b, G):
    """e for exchange rates G(1-w), G w; G=None means complete mixing between windows"""
    keep = D(0) if G is None else (-D(G)).exp()        # e^Q = Pi + keep (I-Pi), Pi = projection on the steady state
    n = [w, 1-w]
    for k, d in enumerate(amounts):
        n = [n[i]*(-(al[i]*d + b*d*d)).exp() for i in (0, 1)]
        if k < len(amounts)-1:
            s = n[0] + n[1]; n = [w*s + keep*(n[0]-w*s), (1-w)*s + keep*(n[1]-(1-w)*s)]
    return n[0] + n[1]
for b in ('0.3', '0.5'):
    for G in (None, 5):
        half, full = value((D(1), D(1)), D(b), G), min(value((cap, D(0)), D(b), G), value((D(0), cap), D(b), G))
        print('beta', b, 'complete mixing' if G is None else 'G=%d' % G, ' 1 and 1: %.6f   2 and 0: %.6f   quotient %.4f' % (half, full, half/full))
        assert (half < full) == (D(b) < threshold)
        if G is None: assert abs(half/full - (2*D(b)).exp()/cosh(D(1))**2) < D('1e-35')
print('worked_example.py: passed')
