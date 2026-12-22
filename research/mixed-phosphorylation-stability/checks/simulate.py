"""Ordinary simulation (needs numpy and scipy). It illustrates the results and proves nothing."""
import numpy as np
from scipy.integrate import solve_ivp


def system(k, K, P, S):
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10 = k

    def f(t, y):
        x1, x3, x4, x5, x7, x9 = y
        x2, x6, x8 = K - x3 - x4, P - x7 - x9, S - y.sum()
        a, b, c = k1*x1*x2, k5*x5*x6, k8*x6*x8
        return [-a + k2*x3 + k10*x9, a - (k2 + k3)*x3, k3*x3 - k4*x4,
                k4*x4 - b + k6*x7, b - (k6 + k7)*x7, c - (k9 + k10)*x9]
    return f


def settle(k, tot, y0, end, level):
    """Integrate; return range of x5 and period over the last part of the run."""
    ev = lambda t, y: y[3] - level
    ev.direction = 1
    r = solve_ivp(system(k, *tot), (0, end), y0, method='LSODA', rtol=1e-10, atol=1e-12, events=ev, max_step=0.05*end/50)
    late = r.y[3][r.t > 0.9*end]
    t = r.t_events[0]
    return late.min(), late.max(), (np.diff(t)[-1] if len(t) > 3 else float('nan'))


if __name__ == '__main__':
    k = (1, 1, 9/10, 3/5, 180, 3/5, 3/2, 2, 3/5, 180)
    tot = (121/15, 611/375, 61821/700)
    rest = np.array([76/21, 8/3, 4, 7/6, 8/5, 1/75])
    print('Example 1. Start at the steady state with an amount d moved from S1 (x8) to S0 (x1).')
    out = {}
    for d in (2, 5, -2, -3.5):
        y = rest.copy(); y[0] += d
        lo, hi, T = settle(k, tot, y, 6000, 7/6)
        out[d] = hi - lo
        print(f'  d = {d:4}: late x5 between {lo:.4f} and {hi:.4f}' + (f', period {T:.3f}' if hi - lo > 1 else '  (back to rest, 7/6 = 1.1667)'))
    assert out[2] < .01 and out[-2] < .01 and out[5] > 3 and out[-3.5] > 3
    print('Table 1 rates, P = 2063/450, S = 6029/225: the oscillation for growing K.')
    k = (1, 1, 1, 1, 100, 1, .9, 3, 1, 100)
    y = np.array([.1, 5.4983492869, 5.1245969797, .844, 4.449263203, .0332092885])
    for K in (100, 1000, 10000, 100000):
        z = y.copy(); z[0] = (z[1] + 100*z[5])/K
        lo, hi, T = settle(k, (K, 2063/450, 6029/225), z, 300, 1.)
        print(f'  K = {K:6}: period {T:.4f}, x5 between {lo:.4f} and {hi:.4f}')
    print('  limit     : period 4.8584, x5 between 0.3683 and 1.8042 (proved, see orbits.md)')
