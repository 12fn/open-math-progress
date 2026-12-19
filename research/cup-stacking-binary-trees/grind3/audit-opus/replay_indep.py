#!/usr/bin/env python3
"""Capture the move sequence that replay.expand generates for large records
(Section 4.3 recipe) and replay it with my own, independent rule engine.

Usage: python3 replay_indep.py KIND LEVEL [INDEX]
  KIND 0 = bands.gz (B(w,3,L)), 1 = xs.gz (X(L,c)), 2 = sevens.gz (B(w,6,L)).
The captured log is turned into moves (src, dst). My engine:
  * tree = heap vertices 1..2^(L+1)-1; for X also a tail vertex (parent of
    the root) and a sink at distance c from the root along the same path;
  * a move is legal iff source and target are distinct, both non-empty,
    and the source's stack size equals their distance;
  * for bands, every endpoint must lie in the bottom 4 (or 7) layers.
Final state: X -> every cup on the sink; band -> each stack at height j has
size w - j (uniform weight), nothing outside the band touched.
"""
import sys, os
from array import array
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.dont_write_bytecode = True
import json
import verify as v
import replay

LOG_I = array('q')
LOG_V = array('q')


class Rec(list):
    def __mul__(self, n):
        return Rec(list.__mul__(self, n))
    def __add__(self, o):
        return Rec(list.__add__(self, o))
    def __setitem__(self, i, val):
        LOG_I.append(i); LOG_V.append(val)
        list.__setitem__(self, i, val)


def fake_array(code, init):
    return Rec(init)


def depth(x):
    return x.bit_length() - 1


def hdist(a, b):
    d = 0
    while a != b:
        if a > b: a >>= 1
        else: b >>= 1
        d += 1
    return d


def main():
    kind = int(sys.argv[1]); level = int(sys.argv[2]); idx = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    fn = ['bands', 'xs', 'sevens'][kind]
    rows = [r for r in v.read(v.here / (fn + '.gz')) if r[2] == level]
    row = rows[idx]
    assert row[0] == kind
    blocks = json.loads((v.here / 'blocks.json').read_text())
    shaves = v.old.load_all(False)['shave']
    replay.array = fake_array
    n = replay.expand(row, blocks, shaves)
    _, C, L, *_ = row
    N = 2 << L
    # turn the log into moves: each move logs (y,new) then (x,0)
    assert len(LOG_I) == 2 * n
    moves = []
    for t in range(0, len(LOG_I), 2):
        y, x = LOG_I[t], LOG_I[t + 1]
        assert LOG_V[t + 1] == 0
        moves.append((x, y))
    del LOG_I[:]; del LOG_V[:]
    # ---- my engine
    if kind == 1:
        w = C + L
        TAIL, SINK = 0, N          # replay uses index -1 == N for the sink
        pos = {}
        def dist(a, b):
            if a == SINK or b == SINK:
                o = b if a == SINK else a
                return C - 1 if o == TAIL else C + depth(o)
            if a == TAIL or b == TAIL:
                o = b if a == TAIL else a
                return depth(o) + 1
            return hdist(a, b)
        stack = [1] * (N + 1)      # 0 tail, 1..N-1 tree, N sink
        for x, y in moves:
            y = SINK if y == -1 else y
            assert 0 <= x < N and 0 <= y <= N and x != y
            k = stack[x]
            assert k > 0 and stack[y] > 0 and dist(x, y) == k, (x, y, k)
            stack[y] += k; stack[x] = 0
        assert stack[SINK] == N + 1 and sum(stack) == N + 1
        print('X(%d,%d), w=%d: %d moves legal under raw rules; all %d cups on the sink' % (L, C, w, len(moves), N + 1))
    else:
        w = C
        width = 4 if kind == 0 else 7
        low = 1 << (L - width + 1)
        stack = [0] * low + [1] * (N - low)
        for x, y in moves:
            assert low <= x < N and low <= y < N and x != y
            k = stack[x]
            assert k > 0 and stack[y] > 0 and hdist(x, y) == k, (x, y, k)
            stack[y] += k; stack[x] = 0
        assert sum(stack) == N - low
        hs = {}
        for z in range(low, N):
            if stack[z]:
                j = L - depth(z)
                assert stack[z] + j == w, (z, stack[z], j)
                hs[j] = hs.get(j, 0) + 1
        print('B(%d,%d,%d): %d moves legal; final stacks per height %s, all of weight %d'
              % (w, width - 1, L, len(moves), hs, w))


if __name__ == '__main__':
    main()
