"""Minimal independent short-game CGT: canonical forms, order, sums. Written for the audit."""
from functools import lru_cache
import sys
sys.setrecursionlimit(100000)

_tab = {}
_games = []
def mk(L, R):
    key = (frozenset(L), frozenset(R))
    g = _tab.get(key)
    if g is None:
        g = len(_games); _games.append(key); _tab[key] = g
    return g
def opts(g): return _games[g]

@lru_cache(maxsize=None)
def le(g, h):
    # g <= h iff no gL >= h and no hR <= g
    GL, _ = opts(g); _, HR = opts(h)
    return not any(le(h, x) for x in GL) and not any(le(x, g) for x in HR)

def eq(g, h): return le(g, h) and le(h, g)

def canon(L, R):
    """Given canonical options, return canonical form."""
    L = set(L); R = set(R)
    changed = True
    while changed:
        changed = False
        # remove dominated
        L2 = {x for x in L if not any(y != x and le(x, y) and not eq(x, y) for y in L)}
        # among equals keep one (canonical => equal implies identical, but be safe)
        R2 = {x for x in R if not any(y != x and le(y, x) and not eq(x, y) for y in R)}
        L, R = L2, R2
        G = mk(L, R)
        # reversible Left options: x in L with some xR <= G
        newL = set()
        for x in L:
            rev = next((xr for xr in opts(x)[1] if le(xr, G)), None)
            if rev is None: newL.add(x)
            else:
                newL |= set(opts(rev)[0]); changed = True
        newR = set()
        for x in R:
            rev = next((xl for xl in opts(x)[0] if le(G, xl)), None)
            if rev is None: newR.add(x)
            else:
                newR |= set(opts(rev)[1]); changed = True
        L, R = newL, newR
    return mk(L, R)

ZERO = mk((), ())
@lru_cache(maxsize=None)
def neg(g):
    L, R = opts(g)
    return canon([neg(x) for x in R], [neg(x) for x in L])
@lru_cache(maxsize=None)
def add(g, h):
    if g == ZERO: return h
    if h == ZERO: return g
    GL, GR = opts(g); HL, HR = opts(h)
    return canon([add(x, h) for x in GL] + [add(g, y) for y in HL],
                 [add(x, h) for x in GR] + [add(g, y) for y in HR])

from fractions import Fraction
@lru_cache(maxsize=None)
def number(q):
    q = Fraction(q)
    if q == 0: return ZERO
    d = q.denominator
    if d == 1:
        return canon([number(q-1)], []) if q > 0 else canon([], [number(q+1)])
    assert d & (d-1) == 0
    return canon([number(q - Fraction(1, d))], [number(q + Fraction(1, d))])

def as_number(g, maxden=1 << 20):
    """Return Fraction if g equals a dyadic number, else None (search by comparison)."""
    # numbers: g is number iff exists dyadic q with g==q. binary search on bounds.
    # find integer bounds
    lo, hi = -64, 64
    for k in range(1, 22):
        d = 1 << k
    # brute: canonical forms are unique, so compare with candidates via structure
    def isnum(x):
        L, R = opts(x)
        return all(isnum(a) for a in L) and all(isnum(b) for b in R) and \
               all(not le(b, a) for a in L for b in R)
    if not isnum(g): return None
    # evaluate number value recursively via simplest number between
    return numval(g)

@lru_cache(maxsize=None)
def numval(g):
    L, R = opts(g)
    lv = max((numval(a) for a in L), default=None)
    rv = min((numval(b) for b in R), default=None)
    return simplest(lv, rv)

def simplest(a, b):
    # simplest dyadic strictly between a and b (None = unbounded)
    if a is None and b is None: return Fraction(0)
    if a is None:
        return Fraction(0) if b > 0 else Fraction(int(-((-b) // 1)) - 1 if b == int(b) else (b // 1))
    if b is None:
        return Fraction(0) if a < 0 else Fraction(int(a // 1) + 1)
    if a < 0 < b: return Fraction(0)
    import math
    # integers first
    if b - a > 0:
        lo_int = math.floor(a) + 1; hi_int = math.ceil(b) - 1
        if lo_int <= hi_int:
            if lo_int > 0: return Fraction(lo_int)
            if hi_int < 0: return Fraction(hi_int)
            return Fraction(0)
    d = 2
    while True:
        lo = math.floor(a * d) + 1; hi = math.ceil(b * d) - 1
        if lo <= hi:
            # pick odd numerator in range (smallest denominator guaranteed odd exists)
            for k in range(lo, hi + 1):
                if k % 2: return Fraction(k, d)
        d *= 2

def show(g, depth=0):
    v = as_number(g)
    if v is not None: return str(v)
    L, R = opts(g)
    if not L and not R: return '0'
    if L == R and len(L) == 1 and next(iter(L)) == ZERO: return '*'
    return '{' + ','.join(show(x) for x in L) + '|' + ','.join(show(x) for x in R) + '}'
