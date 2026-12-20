#!/usr/bin/env python3
"""Independent finite verification of the local identities in proof.md.

Input is the projection followed by one list of options per parity triple.
No imports from the search, Lean, or the small-board verification.
"""
from itertools import product
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def code(a, b, c, e, h, i, j):
    return 4*((a^i)&1) + 2*((b^c^h)&1) + ((b^e^j)&1)


def marked(a, b, c, e, h, i, j):
    # By the bits of the parity code, then the geometric exceptions.
    t = code(a,b,c,e,h,i,j)
    if b or h:
        return t == 0
    if c:
        if i == 1 and e+j == 0:
            return t == 2
        return t == 0
    d = e-j
    if not i:
        if d >= 0 or (e,j) == (0,1):
            return t in (4,5)
        return t == 0
    if t == 0:
        return d <= -2 or (e+j == 0 and i > 1)
    return t == 5 and d > 0 and e > 1


def moves(n):
    # Digit 7 permits the empty remainder, digit 6 requires a positive one.
    for u in range(n):
        for v in range(u, n):
            if n-u-v == 1 or (n-u-v == 2 and v):
                yield n,u,v


def plus(x,y):
    return tuple(p+q for p,q in zip(x,y))


def difference(x,y):
    return tuple(p-q for p,q in zip(x,y))


def normalized(delta):
    return (delta[0] % 2,) + delta[1:]


def read(path):
    lines = Path(path).read_text().splitlines()
    require(len(lines) == 9, 'expected projection and eight cases')
    words = ['-'] + lines[0].split()
    require(words[1:] == 'a - b ab c a e b ab h i j'.split(), 'wrong projection')
    vec = [tuple(w.count(z) for z in 'abcehij') for w in words]
    actions = {m:difference(plus(vec[u],vec[v]), vec[n])
               for n in range(1,13) for m in moves(n) for _,u,v in [m]}
    eligible = {n:{normalized(actions[m]) for m in moves(n)} for n in range(1,13)}
    plan = []
    for k,line in enumerate(lines[1:]):
        label,*triples = line.split()
        require(label == format(k,'03b'), 'bad parity key')
        checks = []
        for entry in triples:
            m = tuple(map(int,entry.split(',')))
            require(m in actions, 'illegal move')
            src = vec[m[0]]
            require(sum(src) == 1, 'not a unit source')
            idx = src.index(1)
            delta = actions[m]
            # Each possible heap supplying that letter can realize the
            # same change, up to an even change of the first coordinate.
            for n in range(1,13):
                if vec[n][idx]:
                    require(normalized(delta) in eligible[n], 'failed lift')
            checks.append((idx,delta))
        plan.append(checks)
    return vec,actions,plan


def verify(path):
    vec,actions,plan = read(path)
    for delta in actions.values():
        a,b,c,e,h,i,j = delta
        require(min(delta) >= -1 and abs(e-j) <= 2, 'outside reduction bounds')
    zero = (0,)*7
    require(not marked(*zero) and marked(*vec[1]) and vec[2] == zero and
            (2,0,1) in actions, 'terminal or all-2 case')
    cases = 0
    for x in product(range(3),range(4),range(4),range(9),range(4),range(5),range(9)):
        cases += 1
        if marked(*x):
            # Permit any elementary move whose entire source vector fits.
            for move,delta in actions.items():
                if all(v >= w for v,w in zip(x,vec[move[0]])) and marked(*plus(x,delta)):
                    raise ValueError(f'marked edge at {x} via {move}')
        elif any(x):
            if not any(x[idx] and marked(*plus(x,delta)) for idx,delta in plan[code(*x)]):
                raise ValueError(f'uncovered {x}')
    print(f'PASS: {cases} representatives, {len(actions)} legal triples, lifts and strategy')


if __name__ == '__main__':
    try:
        verify(sys.argv[1])
    except (OSError, ValueError, IndexError) as exc:
        sys.exit(f'REJECT: {exc}')
