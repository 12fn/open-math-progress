"""Minimal short-game CGT with canonical forms (own code, for the audit)."""
from functools import lru_cache
import sys
sys.setrecursionlimit(100000)

_intern = {}


def G(L, R):
    key = (frozenset(L), frozenset(R))
    g = _intern.get(key)
    if g is None:
        g = _intern[key] = len(_intern)
        _games.append(key)
    return g


_games = []


def opts(g):
    return _games[g]


@lru_cache(maxsize=None)
def le(g, h):
    # g <= h iff no gL >= h and no hR <= g
    gl, _ = opts(g)
    _, hr = opts(h)
    return not any(le(h, x) for x in gl) and not any(le(x, g) for x in hr)


def eq(g, h):
    return le(g, h) and le(h, g)


@lru_cache(maxsize=None)
def canon(g):
    L, R = opts(g)
    L = [canon(x) for x in L]
    R = [canon(x) for x in R]
    changed = True
    while changed:
        changed = False
        # remove dominated
        L2 = [x for x in L if not any(y != x and le(x, y) and not (le(y, x) and y > x) for y in L)]
        R2 = [x for x in R if not any(y != x and le(y, x) and not (le(x, y) and y > x) for y in R)]
        L2, R2 = list(dict.fromkeys(L2)), list(dict.fromkeys(R2))
        if (L2, R2) != (L, R):
            L, R, changed = L2, R2, True
        cur = G(L, R)
        # reversible left options
        for i, x in enumerate(L):
            for xr in opts(x)[1]:
                if le(xr, cur):
                    L = L[:i] + list(opts(xr)[0]) + L[i + 1:]
                    L = [canon(y) for y in L]
                    changed = True
                    break
            if changed:
                break
        if changed:
            continue
        for i, x in enumerate(R):
            for xl in opts(x)[0]:
                if le(cur, xl):
                    R = R[:i] + list(opts(xl)[1]) + R[i + 1:]
                    R = [canon(y) for y in R]
                    changed = True
                    break
            if changed:
                break
    return G(L, R)


@lru_cache(maxsize=None)
def add(g, h):
    gl, gr = opts(g)
    hl, hr = opts(h)
    L = [add(x, h) for x in gl] + [add(g, y) for y in hl]
    R = [add(x, h) for x in gr] + [add(g, y) for y in hr]
    return canon(G(L, R))


@lru_cache(maxsize=None)
def neg(g):
    L, R = opts(g)
    return G([neg(x) for x in R], [neg(x) for x in L])


ZERO = G([], [])
ONE = G([ZERO], [])


@lru_cache(maxsize=None)
def u(i):
    return ONE if i == 0 else G([ZERO], [u(i - 1)])


@lru_cache(maxsize=None)
def dyadic(p, k):
    """p / 2^k as canonical game (simple recursive construction via sums)."""
    if p == 0:
        return ZERO
    if p < 0:
        return neg(dyadic(-p, k))
    g = ZERO
    for _ in range(p):
        g = add(g, u(k))
    return g


def show(g, depth=0):
    L, R = opts(g)
    if not L and not R:
        return "0"
    return "{" + ",".join(show(x) for x in L) + "|" + ",".join(show(x) for x in R) + "}"
