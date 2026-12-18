"""Exhaustive checks, over ALL sortable permutations of size n <= N, of
  (a) Lemma 3.1: decode(word(pi)) = pi, backward sizes = actual gap sizes, word is legal;
      and (n <= 9) every legal well-formed word is the word of exactly one sortable permutation;
  (b) Lemma 2.2 (adjacency table): pi has two adjacent entries with consecutive values  <=>  its word
      contains a forbidden pair;
  (c) Theorem 2.1: pi not simple  <=>  N0 or N1 or N2 or N3;
  (d) Lemma 2.3: N3  <=>  not S3.
"""
import sys
from itertools import product
from lib import is_simple
from machine import *

def forbidden_pair(r, i):
    """is (letter i, letter i+1) one of the forbidden pairs of Lemma 2.2?  (r = run records)"""
    c, e = r[i]['letter'], r[i + 1]['letter']
    L = ('l', 'l1', 'l2'); P = ('l1', 'l2')
    if c == 'l' and e in L: return True
    if c == 'a' and (e == 'a' or e in P): return True
    if c == 'b' and e == 'b': return True
    if c == 'b' and r[i]['mode'] == 1 and e in P: return True
    if c == 'n' and (e == 'b' or e in P): return True
    if c == 'n' and e == 'u' and r[i + 1]['gaps'][1] == 0: return True      # u with empty g1
    if c == 'd' and (e == 'a' or e in P): return True
    if c == 'd' and e == 'b' and r[i + 1]['gaps'][1] == 0: return True      # b emptying g1
    if c == 'u' and e == 'b': return True
    return False

def N0(p, r): return any(r[t]['mode2'] == 0 for t in range(len(p) - 1))
def N1(p, r): return any(abs(p[i] - p[i + 1]) == 1 for i in range(len(p) - 1))
def N2(p, r):
    k = p.index(1)   # entries before 1 are p[0..k-1]
    return any(max(p[:t]) - min(p[:t]) == t - 1 for t in range(2, k + 1))
def N3(p, r):
    n = len(p)
    for t in range(n):          # state after t+1 entries
        if r[t]['mode2'] == 1:
            g = r[t]['gaps'][0]
            if g >= 2:
                G = set(range(r[t]['o'] + 1, r[t]['B'][0]))
                if set(p[t + 1:t + 1 + g]) == G: return True
    return False
def S3(p, r):
    n = len(p)
    for t in range(n):
        if r[t]['mode2'] == 1 and r[t]['gaps'][0] >= 2:
            top = r[t]['B'][1]; ok = False
            for s in range(t + 1, n):
                if r[s]['mv'] == 'u': ok = True; break
                if r[s]['B'] is None or r[s]['B'][1] != top: break    # the single stack was popped
            if not ok: return False
    return True

N = int(sys.argv[1]) if len(sys.argv) > 1 else 11
for n in range(1, N + 1):
    cl = sortable(n); bad = [0, 0, 0, 0]; ns = 0; ws = set()
    for p in cl:
        r = run(p); w = tuple(x['letter'] for x in r); ws.add(w)
        s = sizes(w)
        if not (legal(w) and decode(w) == p and all(s[t + 1] == r[t]['gaps'] for t in range(n))): bad[0] += 1
        if N1(p, r) != any(forbidden_pair(r, i) for i in range(n - 1)): bad[1] += 1
        simple = is_simple(p); ns += simple
        if n >= 3 and (not simple) != (N0(p, r) or N1(p, r) or N2(p, r) or N3(p, r)): bad[2] += 1
        if N3(p, r) == S3(p, r): bad[3] += 1
    extra = ''
    if n <= 9:
        # all well-formed legal words of length n
        cnt = 0
        def rec(w, m):
            global cnt
            if len(w) == n:
                if m == 0 and legal(tuple(w)):
                    cnt += 1
                    assert tuple(w) in ws
                return
            for c in MODE:
                if m in MODE[c]:
                    w.append(c); rec(w, MODE[c][m]); w.pop()
        rec([], 0)
        extra = f"legal words: {cnt} ({'OK' if cnt == len(cl) == len(ws) else 'FAIL'})"
    print(n, "sortable", len(cl), "simple", ns, "failures (a,b,c,d):", bad, extra, flush=True)
