"""Tests of the lemmas in Section 4 of the paper (the lower bound). The proofs there are by hand; this program tries all cases for small sizes.
usage: lemmas.py FILE, where FILE is the output of `search blocks ...`"""
import itertools
import sys

A = lambda k: tuple(1 + i % 2 for i in range(k))     # 1212...
B = lambda k: tuple(2 - i % 2 for i in range(k))     # 2121...
show = lambda w: ''.join('.123'[t] for t in w)

def press(line, side):
    """the word of a line after a slide to its left or right end"""
    t = [x for x in line if x]
    if side == 'R':
        t.reverse()
    out, i = [], 0
    while i < len(t):
        if i + 1 < len(t) and t[i] == t[i + 1]:
            out.append(t[i] + 1)
            i += 2
        else:
            out.append(t[i])
            i += 1
    return tuple(out[::-1] if side == 'R' else out)

def fair(w, n):
    """a word that a line of n cells can have after a slide along it, with tiles at most 3 and at most one 3"""
    eq = [w[i] for i in range(len(w) - 1) if w[i] == w[i + 1]]
    return 1 not in eq and not (len(w) == n and eq) and w.count(3) <= 1 and all(t <= 3 for t in w)

def steps(w, n):
    """words after one more move: perhaps a new 1 at an end, then a slide"""
    starts = {w} | ({(1,) + w, w + (1,)} if len(w) < n else set())
    return {x for s in starts for side in 'LR' for x in [press(s, side)] if fair(x, n)}

def words_before(n):
    """for each word: all words from which it can be reached in a block of slides along the line"""
    words = [w for k in range(n + 1) for w in itertools.product((1, 2, 3), repeat=k) if fair(w, n)]
    nxt = {w: steps(w, n) for w in words}
    def before(final):
        found, todo = {final}, [final]
        back = {}
        for w in words:
            for x in nxt[w]:
                back.setdefault(x, []).append(w)
        while todo:
            for w in back.get(todo.pop(), []):
                if w not in found:
                    found.add(w)
                    todo.append(w)
        return found
    return before, nxt

def minus_ends(f):
    """f without none, one or both of its end 1s"""
    out = {f}
    if f[0] == 1:
        out.add(f[1:])
    if f[-1] == 1:
        out |= {w[:-1] for w in out}
    return out

def pattern(n, p, three=None):
    """a full line 1212... (p = 0) or 2121... (p = 1), perhaps with the 2 in cell `three` replaced by a 3"""
    w = A(n) if p == 0 else B(n)
    return w if three is None else w[:three] + (3,) + w[three + 1:]

def test_words():
    """Lemma 5 (columns, and rows without a 3) and the words of row 0 in Section 4.4"""
    for n in range(4, 10):
        before = words_before(n)[0]
        for f in {A(k) for k in range(4, n + 1)} | {B(k) for k in range(3, n + 1)}:
            assert before(f) == minus_ends(f), (n, f)
        if n % 2 == 0:
            for p in (0, 1):
                for i in range(n):
                    if pattern(n, p)[i] == 2:
                        f = pattern(n, p, i)
                        assert before(f) == minus_ends(f), (n, f)
        if n % 2 == 0 and n >= 6:
            C = B(n - 3)
            assert before(A(n - 2) + (3, 2)) == {A(n - 2) + (3, 2), C + (3, 2), C + (3, 1), C + (3,), C + (2, 2)}
            nxt = words_before(n)[1]
            assert nxt[C + (3,)] & before(A(n - 2) + (3, 2)) == {C + (3,), C + (3, 1)}
    print('words of a line in a block of parallel slides: as stated, all lengths 4 to 9')

def types(m, top):
    """the types of a column of even length m (Section 4.2), as tuples from the top"""
    t, w = (A(m), B(m - 1)) if top else (B(m), B(m - 1))
    return [t] + [w[:i] + (0,) + w[i:] for i in range(m)] + [(1, 1) + w[1:], w[:-1] + (1, 1)]

def test_types():
    """a column that a vertical slide turns into its pattern, or into the pattern without the end 1, has one of the types"""
    for m in (4, 6, 8):
        for top in (True, False):
            good = {A(m) if top else B(m), B(m - 1)}
            have = {c for c in itertools.product((0, 1, 2), repeat=m) if press(c, 'L') in good or press(c, 'R') in good}
            assert have == set(types(m, top)), (m, top)
    print('types of columns: complete for the lengths 4, 6, 8')

def test_lemma_m():
    """Lemma M: two disjoint pairs of neighbouring typed columns; P packed to one side; F = all rows that could be in F"""
    total = 0
    for m in (4, 6, 8):
        for gap in (0, 1, 2):                                  # number of other columns between the two pairs
            pos = [0, 1, 2 + gap, 3 + gap]
            for first in (True, False):
                tops = [first == (q % 2 == 0) for q in pos]
                E = [A(m) if t else B(m) for t in tops]
                for cols in itertools.product(*(types(m, t) for t in tops)):
                    drops = [None] + [(q, r) for q in range(4) for r in range(m) if cols[q][r] == 1]
                    for side in 'LR':
                        for d in drops:
                            P = [tuple(0 if d == (q, r) else cols[q][r] for q in range(4)) for r in range(m)]
                            ok = True
                            for row in P:
                                row = row if side == 'L' else row[::-1]
                                empty = [x == 0 for x in row]
                                if empty != sorted(empty):
                                    ok = False
                                    break
                                row = row if side == 'L' else row[::-1]
                                if row[0] == row[1] == 1 or row[2] == row[3] == 1 or (gap == 0 and row[1] == row[2] == 1):
                                    ok = False
                                    break
                            if not ok:
                                continue
                            total += 1
                            full = [r for r in range(m) if 0 not in P[r]]
                            agree = [r for r in full if all(P[r][q] == E[q][r] for q in range(4))]
                            differ = [r for r in full if all(P[r][q] != E[q][r] for q in range(4))]
                            assert not (differ and len(agree) + len(differ) >= 2), (m, gap, side, d, cols)
    print(f'Lemma M: {total} positions of four columns with 4, 6 or 8 rows, no exception')

def smallest(P):
    rows = [show(r) for r in P]
    v = []
    for a in (rows, rows[::-1]):
        v += ['/'.join(a), '/'.join(r[::-1] for r in a)]
    return min(v)

def families(m, n, three):
    """the positions P in the table of Section 4.3 (three) and P1, P2 of Section 4.5 (checkerboard, m odd)"""
    out = []
    def add(name, p, cells, change=()):
        P = [list(pattern(n, (r + p) % 2)) for r in range(m)]
        for r, c, t in change:
            P[r][c] = t
        for r, c in cells:
            P[r][c] = 0
        out.append((name, tuple(map(tuple, P))))
    if three:
        for c in range(1, n - 2, 2):
            add('II', 1, [(0, n - 1)], [(0, c, 2)])
        for extra in ([], [(m - 1, n - 1)]):
            add('III', 0, [(1, n - 2), (1, n - 1)] + extra, [(0, n - 2, 3)])
        for name, change in [('IV', [(0, n - 1, 3)]), ('V', [(0, n - 2, 3), (0, n - 1, 2)])]:
            for extra in [(1, n - 2)] + [(r, n - 1) for r in range(2, m, 2)]:
                add(name, 1, [(1, n - 1), extra], change)
    elif m % 2 == 1:
        for r in range(2, m - 2, 2):
            add('P1', 1, [(0, n - 1), (r, n - 1), (m - 1, n - 1)])
        add('P2', 1, [(1, n - 1), (m - 1, n - 1)])
    return out

def test_blocks(name):
    """the positions before the last block that were found by exhaustive search are those in the paper"""
    lines = open(name).read().splitlines()
    i = count = 0
    while i < len(lines):
        head = lines[i].split()
        i += 1
        if not head or head[0] != 'blocks':
            continue
        m, n = map(int, head[1].split('x'))
        found = set()
        while i < len(lines) and lines[i].startswith('  '):
            found.add(lines[i].strip())
            i += 1
        assert found == {smallest(P) for _, P in families(m, n, 'checkerboard' not in head[2])}, head
        assert ' 0 before the block of horizontal slides' in ' '.join(head)
        count += 1
    assert count
    print(f'positions before the last block: the search gives exactly the families of the paper, {count} searches')

def test_before():
    """Sections 4.4 and 4.5: the position X' before the first slide of the block of horizontal slides.
    Only the word of each row after this slide is restricted, and P' = X' without one 1 must look like a position after a vertical slide."""
    survivors = {}
    for m, n, three in [(6, 6, True), (6, 8, True), (8, 6, True), (7, 4, False), (7, 6, False), (9, 4, False)]:
        before = words_before(n)[0]
        cache = {}
        for name, P in families(m, n, three):
            if name == 'II':
                continue
            finals = [tuple(x for x in row if x) for row in P]
            for side in 'LR':
                opts = []
                for f in finals:
                    if (f, side) not in cache:
                        good = before(f)
                        lines = [w for w in itertools.product((0, 1, 2, 3), repeat=n) if press(w, side) in good]
                        cache[f, side] = [(w, None) for w in lines] + [(w[:c] + (0,) + w[c + 1:], c) for w in lines for c in range(n) if w[c] == 1]
                    opts.append(cache[f, side])
                for up in (True, False):
                    rows = []
                    def go(r, drop):
                        if r == m:
                            if drop is None:
                                return
                            for c in range(n):
                                col = [w[c] for w in rows]
                                if 0 not in col and any(x == y for x, y in zip(col, col[1:])):
                                    return
                            survivors.setdefault((name, m, n), set()).add((side, 'up' if up else 'down', drop, tuple(rows)))
                            return
                        for w, c in opts[r]:
                            if c is not None and drop is not None:
                                continue
                            if r and any((x == y == 1) or (x < y and x == 0 if up else y == 0 and x > 0) for x, y in zip(rows[-1], w)):
                                continue
                            rows.append(w)
                            go(r + 1, drop if c is None else (r, c))
                            rows.pop()
                    go(0, None)
    for (name, m, n), s in sorted(survivors.items()):
        for side, packed, drop, rows in sorted(s):
            print(f"  left over: {name}, {m} x {n}, first slide {side}, P' packed {packed}, drop {drop}, P' = {'/'.join(map(show, rows))}")
            # the one pattern that the paper excludes with the second drop
            assert name == 'III' and side == 'R' and packed == 'down' and drop == (0, n - 4)
            assert rows[0] == (0,) + B(n - 5) + (0, 2, 0, 3) and rows[1] == B(n - 4) + (0, 1, 0, 1)
    print("positions before the block of horizontal slides: nothing left except this pattern, which has no room for the second drop")

if __name__ == '__main__':
    test_words()
    test_types()
    test_lemma_m()
    test_blocks(sys.argv[1])
    test_before()
