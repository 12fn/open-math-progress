"""A model of the line that shares no code with check_model.py: no events, only paths.
Worker n walks a straight line. The path of worker i is the smaller of the free straight line and the path of worker i+1
(proof.md, section 1). A path is a list of corners (time, position), in exact fractions.
Used by check_page.py and draw_picture.py."""
import sys
if not __debug__: sys.exit('run without -O')
from fractions import Fraction as F

def at(path, t):
    if t == path[0][0]: return path[0][1]
    for (a, p), (b, q) in zip(path, path[1:]):
        if a <= t <= b: return p + (q - p) * (t - a) / (b - a)
    raise ValueError('time outside the path')

def paths(v, x):
    """(duration, paths of all workers, workers blocked at some time) for the item that starts at the positions x"""
    n = len(v); end = (1 - x[-1]) / F(v[-1]); out = [None] * n; blocked = []
    out[-1] = [(F(0), x[-1]), (end, F(1))]
    for i in range(n - 2, -1, -1):
        free = lambda t: x[i] + v[i] * t
        times = [t for t, _ in out[i + 1]]; corners = set(times)
        for a, b in zip(times, times[1:]):
            ga, gb = free(a) - at(out[i + 1], a), free(b) - at(out[i + 1], b)
            if ga * gb < 0: corners.add(a + (b - a) * ga / (ga - gb))
        out[i] = [(t, min(free(t), at(out[i + 1], t))) for t in sorted(corners)]
        if free(end) > out[i][-1][1]: blocked.append(i + 1)
    return end, out, sorted(blocked)

def item(v, x):
    end, out, blocked = paths(v, x)
    return end, (F(0),) + tuple(p[-1][1] for p in out[:-1]), blocked

def balance(v): return tuple(F(sum(v[:i]), sum(v)) for i in range(len(v)))
def distance(x, y): return max(abs(a - b) for a, b in zip(x, y))
def short(x, B=10**40): return tuple(F(int(c * B), B) for c in x)
def stable(v):
    """root test by exact Schur-Cohn step-down, written with the reversed polynomial"""
    p = [F(c) for c in reversed(v)]                      # p[0] z^(n-1) + ... + p[-1]
    while len(p) > 1:
        k = p[-1] / p[0]
        if abs(k) >= 1: return False
        p = [a - k * b for a, b in zip(p, reversed(p))][:-1]
    return True
