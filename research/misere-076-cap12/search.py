"""Reconstruct the two certificates from the conjectured rule.

Neither checker imports this file. Python 3, no third-party dependencies.
"""
from itertools import combinations_with_replacement, product, combinations
from pathlib import Path
import sys

letters = 'abcehij'
images = ['', 'a', '', 'b', 'ab', 'c', 'a', 'e', 'b', 'ab', 'h', 'i', 'j']
out = Path(sys.argv[1] if len(sys.argv) > 1 else 'certificates')


def project(heaps):
    word = ''.join(images[k] for k in heaps)
    return tuple(word.count(x) for x in letters)


def parity(a, b, c, e, h, i, j):
    return (a+i) % 2, (b+c+h) % 2, (b+e+j) % 2


def guess(a, b, c, e, h, i, j):
    if b == h == 0:
        if c == 0:
            if i == 0:
                if j <= e or (e == 0 and j == 1):
                    return a % 2 == 1
            elif j < e:
                return e >= 2 and (e+j) % 2 == (a+i) % 2 == 1
            elif not (e+2 <= j or (e == j == 0 and i >= 2)):
                return False
        elif i == 1 and e == j == 0:
            return a % 2 == c % 2 == 1
    return parity(a, b, c, e, h, i, j) == (0, 0, 0)


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def cover():
    # Search a sample for short lists of moves, grouped by parity.
    groups = {k: [] for k in product(range(2), repeat=3)}
    for x in product(range(3), range(4), range(4), range(8),
                     range(4), range(5), range(8)):
        if any(x) and not guess(*x):
            groups[parity(*x)].append(x)
    with (out / 'strategy.txt').open('w') as f:
        print(*(s or '-' for s in images[1:]), file=f)
        for key, points in groups.items():
            choices = {}
            for src, letter in enumerate(letters):
                n = images.index(letter)
                for remove in [1, 2]:
                    for u in range((n-remove)//2+1):
                        v = n-remove-u
                        dv = list(project((u, v)))
                        dv[src] -= 1
                        choices[n,u,v] = {idx for idx, x in enumerate(points)
                                           if x[src] and guess(*plus(x, dv))}
            left = set(range(len(points)))
            moves = []
            while left:
                move = max(choices, key=lambda m: len(choices[m] & left))
                if not left & choices[move]:
                    raise ValueError("no cover")
                moves.append(','.join(map(str, move)))
                left -= choices[move]
            print(''.join(map(str,key)), *moves, file=f)


def small():
    heaps = sorted((tuple(h for h in x if h) for x in
                    combinations_with_replacement(range(13), 5) if sum(x) <= 38),
                   key=lambda x: (sum(x), len(x), x))
    # For search only, group by sufficient statistics. Try light tests first.
    reps = {}
    for pos in heaps:
        a,b,c,e,h,i,j = project(pos)
        sig = a%2,b,c,e,h,i,j
        reps.setdefault(sig, pos)
    sigs = list(reps)
    def row(x):
        return ''.join('P' if guess(*plus(x,y)) else 'N' for y in sigs)
    seen = {}
    for x in sigs:
        seen.setdefault(row(x), reps[x])
    rows = list(seen)
    pairs = list(combinations(range(len(rows)),2))
    tests = []
    while pairs:
        test = max(range(len(sigs)),
                   key=lambda t: sum(rows[r][t] != rows[s][t] for r,s in pairs))
        tests.append(test)
        pairs = [(r,s) for r,s in pairs if rows[r][test] == rows[s][test]]
    with (out / 'small.txt').open('w') as f:
        print(len(rows),len(tests),file=f)
        for t in tests:
            x = reps[sigs[t]]
            print(len(x),*x,file=f)
        for r,x in seen.items():
            print(len(x),*x,''.join(r[t] for t in tests),file=f)
        # Look for a pair tied on the bounded tests but split by one more
        # column from the family used in the proof.
        for k in range(1,5):
            context = (1,) + (12,)*k
            def result(x):
                return 'P' if guess(*plus(project(x),project(context))) else 'N'
            for x,h in reps.items():
                old = seen[row(x)]
                if result(h) != result(old):
                    for pos in (old,h,context):
                        print(len(pos),*pos,file=f)
                    print(result(old)+result(h),file=f)
                    return
        raise ValueError('no further separation found')


if __name__ == '__main__':
    out.mkdir(exist_ok=True)
    small()
    cover()
