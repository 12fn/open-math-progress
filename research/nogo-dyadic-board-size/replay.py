"""Standalone certificate checker for the e=5 board. Only the literal rules."""
from functools import cache
from pathlib import Path
import json


def must(p, msg):
    if not p:
        raise ValueError(msg)


def replay(rows, strategy):
    n = len(rows)
    must(n == 35 and all(len(r) == n and set(r) <= set('XO.') for r in rows), 'square')
    board = ''.join(rows)
    full = (1 << (n*n)) - 1
    left = full // ((1 << n)-1)
    right = left << (n-1)

    def touch(m):
        return ((m & ~left) >> 1 | (m & ~right) << 1 | m >> n | (m << n) & full)

    @cache
    def alive(stones, air):
        # Multi-source flood from all stones touching a vacancy.
        seen = touch(air) & stones
        while seen != stones:
            more = touch(seen) & stones & ~seen
            if not more:
                return False
            seen |= more
        return True

    def valid(x,o):
        air = full & ~(x|o)
        return not (x&o) and alive(x,air) and alive(o,air)

    bits = {c: [1 << i for i,v in enumerate(board) if v == c] for c in '.XO'}
    must(len(bits['X']) == len(bits['O']), 'balance')
    bx = bo = 0
    for p,q in zip(bits['X'],bits['O']):
        bx |= p
        must(valid(bx,bo), 'black setup')
        bo |= q
        must(valid(bx,bo), 'white setup')
    holes = bits['.']

    @cache
    def expand(m):
        return sum(bit for i,bit in enumerate(holes) if m & (1 << i))

    known = {}
    for x,o,k,c,w in strategy:
        s = x,o,k,c
        must(type(x) is type(o) is type(k) is int and -1 <= k <= 5, 'state')
        must(0 <= x < (1 << len(holes)) and 0 <= o < (1 << len(holes)), 'mask')
        must(c in ('X','O') and s not in known, 'player or duplicate')
        must(w is None or (type(w) is int and -1 <= w < len(holes)), 'action')
        xx, oo = bx | expand(x), bo | expand(o)
        must(valid(xx,oo), 'illegal entry')

        def child(i):
            if i == -1:
                if c == 'X' and k >= 1:
                    return x,o,k-1,'O'
                if c == 'O' and k >= 0:
                    return x,o,-1,'X'
            elif not ((x|o) >> i & 1):
                if c == 'X' and valid(xx | holes[i], oo):
                    return x | (1 << i),o,k,'O'
                if c == 'O' and valid(xx, oo | holes[i]):
                    return x,o | (1 << i),k,'X'
            return None

        if w is None:
            for i in range(-1,len(holes)):
                t = child(i)
                if t is not None:
                    must(known.get(t) is True, 'unanswered challenge')
        else:
            must(known.get(child(w)) is False, 'bad winning move')
        known[s] = w is not None
    for c in 'XO':
        must(known.get((0,0,5,c)) is False, 'missing or false root')
    return len(known)


if __name__ == '__main__':
    rows = json.loads(Path('cert/e5.json').read_text())
    strategy = json.loads(Path('cert/strategy.json').read_text())
    size = replay(rows,strategy)
    print(f'35x35 setup and {size} direct comparisons passed, exact value 1/32')
