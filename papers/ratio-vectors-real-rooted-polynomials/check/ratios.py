"""Common functions: turning points by bisection, ratio vectors, zeros from gaps."""
from mpmath import mp


def turning_points(r, m):
    "The zeros of sum m_k/(x - r_k), one in each gap, by bisection in the working precision of mp."
    out = []
    for lo, hi in zip(r, r[1:]):
        for _ in range(mp.prec + 5):
            x = (lo + hi) / 2
            if sum(q / (x - s) for q, s in zip(m, r)) > 0:
                lo = x
            else:
                hi = x
        out.append((lo + hi) / 2)
    return out


def ratios(r, m):
    x = turning_points(r, m)
    return [(x[k] - r[k]) / (r[k + 1] - r[k]) for k in range(len(x))]


def zeros(d):
    "Zeros 0, d_1, d_1+d_2, ... from the gaps."
    r = [d[0] * 0]
    for q in d:
        r.append(r[-1] + q)
    return r
