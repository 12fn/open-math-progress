"""Theorem 3.2 (factorisation) check: generate every word of the grammar
        n T0 (U T)^* Fin        (with the two exclusions when T0 is empty and there is one u-block),
decode it (Lemma 3.1) and compare with the brute-force list of simple permutations in
Av(2341,25314,42513,42531,45213,45231,52314,642135,642153) produced by simples.c.
Usage: check_grammar.py N simplesN.txt"""
import sys
from functools import lru_cache
from machine import legal, decode, word

@lru_cache(None)
def smirnov(m):
    """words over l,a,b of length m, no two equal adjacent letters"""
    if m == 0: return ((),)
    if m == 1: return (('l',), ('a',), ('b',))
    return tuple(w + (c,) for w in smirnov(m - 1) for c in 'lab' if c != w[-1])

def core(m):
    """v' : nonempty, first letter != b, last letter != b"""
    return [w for w in smirnov(m) if w[0] != 'b' and w[-1] != 'b'] if m >= 1 else []

@lru_cache(None)
def U(m):
    out = [('u', 'l1')] if m == 2 else []
    if m >= 4: out += [('u',) + w + ('b', 'l1') for w in core(m - 3)]
    return tuple(out)

@lru_cache(None)
def D(m):
    if m < 3: return ()
    return tuple(('d',) + w + ('b', 'l1') for w in smirnov(m - 3)
                 if not w or (w[0] != 'a' and w[-1] != 'b'))

@lru_cache(None)
def T(m, last):
    """tenure words with m entries; letters l, b, D-blocks; no 'l l', no 'b b'"""
    if m == 0: return ((),)
    out = []
    for c in 'lb':
        if c != last: out += [(c,) + t for t in T(m - 1, c)]
    for k in range(3, m + 1):
        for d in D(k): out += [d + t for t in T(m - k, 'D')]
    return tuple(out)

def Fin(m, restricted):
    out = [u + ('l1',) for u in U(m - 1)]                                   # F1
    if m == 2 and not restricted: out.append(('u', 'l2'))                   # F2a
    if m >= 4:                                                              # F2b
        out += [('u',) + w + ('b', 'l2') for w in core(m - 3) if not (restricted and 'l' not in w)]
    return out

@lru_cache(None)
def middle(m):
    """(U T)^* with m entries"""
    if m == 0: return ((),)
    out = []
    for k in range(2, m + 1):
        for u in U(k):
            for j in range(0, m - k + 1):
                for t in T(j, None): out += [u + t + r for r in middle(m - k - j)]
    return tuple(out)

def words(n):
    for f in Fin(n - 1, True): yield ('n',) + f
    for j in range(0, n - 1):
        for t in T(j, 'b'):                     # T0: first letter is not b
            for k in range(0, n - j):
                if j == 0 and k == 0: continue
                for mid in middle(k):
                    for f in Fin(n - 1 - j - k, False): yield ('n',) + t + mid + f

if __name__ == "__main__":
    N = int(sys.argv[1]); S = {}
    for line in open(sys.argv[2]):
        p = tuple(map(int, line.split())); S.setdefault(len(p), set()).add(p)
    fib = [0, 1]
    while len(fib) < 100: fib.append(fib[-1] + fib[-2])
    for n in range(3, N + 1):
        ws = list(words(n)); ok = len(set(ws)) == len(ws)
        ps = set()
        for w in ws:
            if not legal(w): ok = False; continue
            p = decode(w); ps.add(p)
            if word(p) != w: ok = False
        ok = ok and len(ps) == len(ws) and ps == S.get(n, set()) and len(ws) == fib[2 * n - 5] - n % 2
        print(n, "grammar words:", len(ws), "simple sortable permutations (brute force):", len(S.get(n, ())),
              "OK" if ok else "FAIL", flush=True)
