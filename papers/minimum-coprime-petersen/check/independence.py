"""How many spokes of GP(n,s), n odd, must miss a given independent set? The least number h(n,s), for all odd n
below the bound (s-1)(2s-3) from which on the hand proof works, by longest closed walks.

The state holds the last s inner bits and the last outer bit. One step appends one column."""

def least(s):
    limit = (s-1)*(2*s-3)
    half = 1 << (s-1)                                      # the oldest of the s inner bits
    states = [(a, v) for a in range(2*half) for v in (0, 1) if not (a & v)]
    step = {x: [(((2*x[0]+u) % (2*half), v), u+v) for u, v in ((0, 0), (0, 1), (1, 0))
                if not (v and x[1]) and not (u and x[0] >= half)] for x in states}
    best = {}
    for start in states:
        value = {start: 0}
        for n in range(1, limit+1):
            new = {}
            for x, c in value.items():
                for y, gain in step[x]: new[y] = max(new.get(y, -1), c+gain)
            value = new
            if n % 2 and n > 2*s and start in value: best[n] = max(best.get(n, -1), value[start])
    assert sorted(best) == list(range(2*s+1, limit+1, 2))
    return {n: n-a for n, a in best.items()}

for s in (1, 3, 5, 7):
    h = least(s)
    other = {n: h[n] for n in sorted(h) if h[n] != (s+1)//2}
    assert other == ({15: 3, 17: 3} if s == 7 else {})
    if h: print(f's={s}: the {len(h)} odd n from {2*s+1} to {max(h)}: least number of missed spokes {(s+1)//2}'
                + (f', but 3 at n = {sorted(other)}' if other else ''))
    else: print(f's={s}: no n below the bound')
