import sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, '..')
from fractions import Fraction as Q
from schedule import optimum
from brute import RmH, rat
for m, target, Hs in [(4, Q(49,34), range(5, 9)), (5, Q(73,50), range(6, 8))]:
    for H in Hs:
        t = time.time(); r, w = RmH(m, H)
        print("brute R", m, H, rat(r), "<= base", target, rat(r) <= target, f"{time.time()-t:.0f}s", flush=True)
    for K in range(m, m + 3):
        t = time.time(); b, a, f = optimum(m, K, True)
        print("grind B", m, K, b, float(b), "<= base", target, b <= target, f"{time.time()-t:.0f}s", flush=True)
