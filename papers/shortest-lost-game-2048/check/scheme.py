"""The upper bounds: the games of Section 3 of the paper.
Every game is played by the rules in game.py, and after every move of the tables the board is compared with the table in the paper."""
import os
import re
import sys
from game import play, lost, text, parse

A = lambda k: [1 + i % 2 for i in range(k)]     # 1212...
B = lambda k: [2 - i % 2 for i in range(k)]     # 2121...
O = lambda k: [0] * k
MIRROR = {'L': 'R', 'R': 'L', 'D': 'D'}

class Game:
    def __init__(self, m, n):
        self.m, self.n, self.moves, self.expect = m, n, [], {}
    def add(self, *moves):
        self.moves += moves
    def want(self, **rows):
        """the rows stated in the paper after the moves so far; r3=... is row 3; missing cells on the right are empty"""
        d = self.expect.setdefault(len(self.moves), {})
        d.update({int(k[1:]): v + O(self.n - len(v)) for k, v in rows.items()})
    def check(self):
        board = None
        for k, board in enumerate(play(self.m, self.n, self.moves), 1):
            for r, row in self.expect.get(k, {}).items():
                assert board[r] == row, (self.m, self.n, k, r, board[r], row)
        assert lost(board)
        return len(self.moves), board

def fill(g, r, below, first=0):
    """Step 1: a full row r over the full row r+1, which is `below`. The moves are for below = 2121..., otherwise they are mirrored."""
    n = g.n
    mv = [(r, 0, 'R'), (r, 0, 'R')] + [(r - 1, 0, 'D'), (r - 1, 0, 'D'), (r, 1, 'R')] * (n // 2 - 1) + [(r - 1, 0, 'D')]
    if below == A(n):
        mv = [(a, n - 1 - c, MIRROR[d]) for a, c, d in mv]
    g.add(*mv[first:])
    new = A(n) if below == B(n) else B(n)
    g.want(**{f'r{r}': new})
    return new

START = parse('(2,2)D (2,2)D (3,0)L (2,4)D (2,4)D (3,2)L (1,1)D (1,1)D (2,2)L (1,3)D (1,3)D (2,4)L (0,2)D (0,2)D (1,0)L (0,4)L (0,2)R (0,3)L')

def widen(n, a):
    """Step 4, S(a) -> S(a+2): moves and rows 0..3 after each of them"""
    s = n - a
    if s >= 4:
        return [
            ((0, a + 1, 'R'), O(s + 1) + A(a - 1), O(s + 2) + A(a - 2), O(s) + B(a), O(s) + A(a)),
            ((0, 0, 'R'), O(s + 1) + [2] + B(a - 2), O(s + 2) + A(a - 2), O(s) + B(a), O(s) + A(a)),
            ((0, 0, 'D'), O(s + 2) + B(a - 2), O(s + 1) + B(a - 1), O(s) + B(a), [1] + O(s - 1) + A(a)),
            ((2, 2, 'D'), O(s + 2) + B(a - 2), O(s + 1) + B(a - 1), O(s) + B(a), [1, 0, 1] + O(s - 3) + A(a)),
            ((2, 2, 'D'), O(s + 2) + B(a - 2), O(s + 1) + B(a - 1), O(s) + B(a), [1, 0, 2] + O(s - 3) + A(a)),
            ((1, 4, 'L'), B(a - 2), A(a), B(a), A(a + 2)),
            ((1, a + 2, 'L'), B(a - 2), A(a + 1), B(a), A(a + 2)),
            ((1, n - 2, 'L'), B(a - 2), A(a) + [2], B(a), A(a + 2)),
            ((0, a - 1, 'D'), B(a - 2) + [0, 1], A(a), B(a + 1), A(a + 2)),
            ((0, a - 2, 'R'), O(s + 1) + B(a - 1), O(s) + A(a), O(s - 1) + B(a + 1), O(s - 2) + A(a + 2)),
            ((0, 1, 'L'), A(a), A(a), B(a + 1), A(a + 2)),
            ((2, a + 2, 'L'), A(a), A(a), B(a + 2), A(a + 2))]
    return [
        ((0, a - 2, 'R'), O(3) + A(a - 1), O(4) + A(a - 2), O(2) + B(a), O(2) + A(a)),
        ((0, 1, 'R'), O(3) + [2] + B(a - 2), O(4) + A(a - 2), O(2) + B(a), O(2) + A(a)),
        ((1, 0, 'D'), O(4) + B(a - 2), O(3) + B(a - 1), O(2) + B(a), [1, 0] + A(a)),
        ((0, 0, 'D'), O(4) + B(a - 2), O(3) + B(a - 1), O(2) + B(a), [2, 0] + A(a)),
        ((1, 1, 'R'), O(4) + B(a - 2), O(2) + A(a), O(2) + B(a), [0] + B(a + 1)),
        ((3, 0, 'L'), B(a - 2), A(a), B(a), A(n)),
        ((1, a + 1, 'L'), B(a - 2), A(a + 1), B(a), A(n)),
        ((1, a + 1, 'L'), B(a - 2), A(a) + [2], B(a), A(n)),
        ((0, a - 1, 'D'), B(a - 2) + [0, 1], A(a), B(a + 1), A(n)),
        ((1, a + 1, 'D'), B(a - 2) + [0, 1], A(a), B(n), A(n)),
        ((0, a - 2, 'R'), O(3) + B(a - 1), O(2) + A(a), B(n), A(n)),
        ((0, 2, 'L'), A(a), A(a), B(n), A(n))]

def even_board(m, n):
    """3mn/2 + 3 drops, m and n even and at least 6"""
    g = Game(m, n)
    b = m - 1
    fill(g, b, B(n))
    del g.expect[len(g.moves)]
    g.moves.pop()                                            # the bottom row without its corner
    g.want(**{f'r{b}': [0] + B(n - 1)})
    g.add((b - 1, 0, 'D'), (b - 1, 0, 'D'), (b - 2, 0, 'D'), (b - 2, 0, 'D'), (b - 3, 0, 'D'), (b - 2, 0, 'D'))
    g.want(**{f'r{b}': [3] + B(n - 1), f'r{b - 1}': [2]})
    row = fill(g, b - 1, A(n), first=2)
    for r in range(b - 2, 3, -1):
        row = fill(g, r, row)
    assert row == B(n)
    full = {f'r{r}': B(n) if r % 2 == 0 else A(n) for r in range(4, b)} | {f'r{b}': [3] + B(n - 1)}
    g.want(r0=[], r1=[], r2=[], r3=[], **full)
    g.add(*START)
    for a in range(4, n - 1, 2):
        g.want(r0=A(a - 2), r1=A(a - 2), r2=B(a), r3=A(a), **full)       # S(a)
        for mv, *rows in widen(n, a):
            g.add(mv)
            g.want(**{f'r{i}': w for i, w in enumerate(rows)}, **full)
    g.want(r0=A(n - 2), r1=A(n - 2), r2=B(n), r3=A(n), **full)           # S(n)
    # Step 5: columns 0 and 1 from the top; the other columns are full and do not change after the first move
    rest = [[1 + (r + c + 1) % 2 for c in range(2, n)] for r in range(m)]
    for mv, c0, c1 in [
            ((0, n - 2, 'R'), [0, 0] + B(m - 3) + [3], [1, 0] + A(m - 2)),
            ((1, 1, 'U'), B(m - 3) + [3, 0, 0], B(m - 1) + [0]),
            ((m - 2, 0, 'D'), [0] + B(m - 3) + [3, 1], [0] + B(m - 1)),
            ((0, 1, 'U'), B(m - 3) + [3, 1, 0], A(m)),
            ((m - 1, 0, 'U'), B(m - 3) + [3, 2, 0], A(m)),
            ((m - 1, 0, ''), B(m - 3) + [3, 2, 1], A(m))]:
        g.add(mv)
        g.want(**{f'r{r}': [c0[r], c1[r]] + rest[r] for r in range(m)})
    k, board = g.check()
    assert k == 3 * m * n // 2 + 3
    return g, board

def four_columns(m):
    """6m + 2 drops on m x 4, every m >= 3"""
    g = Game(m, 4)
    row = A(4) if m % 2 == 0 else B(4)                       # chosen so that row 2 becomes 1212
    for r in range(m - 1, 1, -1):
        row = fill(g, r, row)
    assert row == A(4)
    g.add(*[(1, 2, 'L')] * 3, *[(0, 2, 'L')] * 3)
    g.want(r0=[2, 1], r1=[2, 1], r2=A(4))
    d = lambda s: [int(x) for x in s]
    for mv, r0, r1 in [((0, 2, 'R'), '0022', '0021'), ((0, 0, 'L'), '1300', '2100'), ((0, 2, 'R'), '0131', '0021'), ((0, 0, 'L'), '2310', '2100'),
                       ((0, 3, 'R'), '0232', '0021'), ((0, 0, 'L'), '1232', '2100'), ((1, 3, 'D'), '1202', '2131'), ((0, 2, ''), '1212', '2131')]:
        g.add(mv)
        g.want(r0=d(r0), r1=d(r1), r2=A(4), **{f'r{r}': A(4) if r % 2 == 0 else B(4) for r in range(3, m)})
    k, board = g.check()
    assert k == 6 * m + 2
    return g, board

# Shortest games on small boards, found by search (3 x 4 and 5 x 5: by an earlier program, the others by search.cpp)
SMALL = {
    (2, 3): '(0,0)R (0,0)L (0,1)R (0,0)D (0,0)R (0,0)L (0,1)U (1,2)U (1,2)',
    (2, 4): '(0,0)R (0,0)L (0,1)R (0,0)L (0,3)L (0,3)D (0,0)U (1,0)D (0,1)U (1,2)D (0,3)D (0,3)',
    (2, 5): '(0,0)R (0,0)L (0,1)R (0,0)L (0,3)L (0,3)D (0,0)U (0,4)D (0,0)U (1,1)D (0,2)L (0,4)U (1,3)D (0,4)D (0,4)',
    (3, 3): '(0,0)R (0,0)L (0,1)R (0,0)D (0,0)R (0,0)L (0,1)R (1,0)L (1,1)R (0,0)L (1,1)U (1,2)D (0,2)',
    (3, 4): '(0,1)D (0,0)L (1,0)R (0,0)U (2,0)R (2,0)L (1,1)R (1,2)U (2,0)L (1,1)R (2,0)L (2,2)L (0,2)R (1,0)L (0,3)D (0,3)L (0,3)L (0,3)R (1,0)D (0,1)',
    (3, 5): '(0,0)R (0,0)L (0,1)R (0,0)L (0,3)L (0,3)D (0,0)U (0,4)D (0,0)D (0,1)U (2,1)D (0,0)L (0,1)U (1,3)D (0,3)U (2,2)U (2,2)R (0,0)L (2,3)R (1,0)U (1,0)D (0,0)',
    (3, 6): '(0,0)R (0,0)L (0,1)R (0,0)L (0,3)L (0,3)L (0,3)L (0,3)R (0,0)L (0,4)D (0,0)U (0,5)D (0,0)R (0,0)R (0,0)U (1,1)D (0,2)D (0,2)D (0,2)U (2,3)R '
            '(2,0)R (2,0)R (2,0)R (2,0)R (1,1)U (1,0)U (1,0)D (0,0)U (2,2)',
    (5, 5): '(0,2)D (3,0)L (0,4)U (1,0)L (1,4)U (1,1)U (1,4)D (1,0)R (0,4)U (3,0)R (3,0)R (1,0)L (0,2)R (0,0)R (4,4)D (0,2)U (2,0)L (2,2)D (3,3)R (0,0)R '
            '(0,0)L (1,2)L (0,3)L (1,2)U (1,4)U (1,4)D (0,4)U (2,4)D (0,2)U (3,4)U (1,3)R (4,0)L (4,3)L (3,4)L (4,4)L (2,4)R (4,0)L (3,4)D (0,4)U (4,4)',
    (5, 6): '(0,0)R (0,0)L (0,1)R (0,0)L (0,3)L (0,3)L (0,3)L (0,3)R (0,0)L (0,4)L (0,4)D (0,0)U (0,5)D (0,3)U (1,4)U (2,3)D (0,0)L (0,1)L (0,1)R (0,0)L '
            '(1,0)R (2,0)L (2,2)L (3,2)R (0,0)L (1,2)U (3,2)D (0,1)U (4,3)L (4,3)L (1,4)D (0,4)D (0,4)D (2,3)R (0,0)L (3,4)R (0,0)R (0,0)U (1,0)D (0,0)D (0,2)U (2,0)L (4,5)U (3,4)R (4,0)L (3,5)R (4,0)R (4,0)',
}

def table(m, n):
    """the game on m x 4 as in the README: rows and columns counted from 1, tiles 2, 4, 8, a dot for an empty cell"""
    moves = four_columns(m)[0].moves
    out = []
    for k, ((r, c, d), board) in enumerate(zip(moves, play(m, n, moves)), 1):
        rows = ' / '.join(''.join('.248'[t] for t in row) for row in board)
        out.append(f"| {k} | {r + 1}, {c + 1} | {dict(L='left', R='right', D='down').get(d, 'none possible')} | `{rows}` |")
    return '\n'.join(out)

if __name__ == '__main__':
    if len(sys.argv) > 1:                                    # scheme.py 8 10: print one game
        m, n = map(int, sys.argv[1:3])
        moves = parse(SMALL[m, n]) if (m, n) in SMALL else (four_columns(m) if n == 4 else even_board(m, n))[0].moves
        for k, ((r, c, d), board) in enumerate(zip(moves, play(m, n, moves)), 1):
            print(f'{k:3d}  ({r},{c}){d or " "}  {text(board)}')
        sys.exit()
    print('Small boards, tiles written 1, 2, 3 for 2, 4, 8')
    for (m, n), s in SMALL.items():
        moves = parse(s)
        *_, board = play(m, n, moves)
        assert lost(board)
        print(f'  {m} x {n}: lost after {len(moves)} drops, {text(board)}')
    sizes = [(m, n) for m in range(6, 31, 2) for n in range(6, 31, 2)]
    for m, n in sizes:
        even_board(m, n)
    print(f'Even boards: {len(sizes)} boards from 6 x 6 to 30 x 30, every move legal, every table row as printed, lost after 3mn/2 + 3 drops')
    for m, n in [(6, 6), (8, 8)]:
        g, board = even_board(m, n)
        print(f'  {m} x {n}: {len(g.moves)} drops, {text(board)}')
    for m in range(3, 61):
        four_columns(m)
    print('m x 4 boards: m = 3, ..., 60, every table row as printed, lost after 6m + 2 drops')
    for m in (3, 4, 5):
        g, board = four_columns(m)
        print(f'  {m} x 4: {len(g.moves)} drops, {text(board)}')
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, '..', 'README.md'), encoding='utf-8') as f:
        assert table(4, 4) in f.read()
    print('README: the game on the 4 x 4 board is the one played here')
    with open(os.path.join(here, '..', 'paper', 'paper.tex'), encoding='utf-8') as f:
        tex = f.read()
    game = tex[tex.index(r'\mv01D\ \mv00L'):]
    game = re.findall(r'\\mv(\d)(\d)([LRUD])|\((\d),(\d)\)', game[:game.index(r'\end{array}')])
    assert [(int(a or d), int(b or e), c) for a, b, c, d, e in game] == parse(SMALL[3, 4])
    print('paper: the game with 20 drops on the 3 x 4 board is the one played here')
