"""Independent NoGo engine for the audit. Literal rules only; written from scratch.

Board: list of equal-length strings over '.XO'. Black = X = Left.
A position is legal iff every maximal connected monochromatic set touches a vacancy.
"""
import sys
from functools import lru_cache

sys.setrecursionlimit(100000)


class Board:
    def __init__(self, rows):
        self.n = n = len(rows)
        assert all(len(r) == n for r in rows), "not square"
        assert set("".join(rows)) <= set(".XO")
        self.rows = rows
        cell = lambda r, c: rows[r][c]
        # original groups
        gid = {}
        groups = []  # (color, set of cells)
        for r in range(n):
            for c in range(n):
                ch = cell(r, c)
                if ch == "." or (r, c) in gid:
                    continue
                g = len(groups)
                stack = [(r, c)]
                gid[(r, c)] = g
                mem = []
                while stack:
                    p = stack.pop()
                    mem.append(p)
                    for q in self.nbr(p):
                        if q not in gid and cell(*q) == ch:
                            gid[q] = g
                            stack.append(q)
                groups.append((ch, mem))
        self.gid = gid
        self.groups = groups
        self.vac = [(r, c) for r in range(n) for c in range(n) if cell(r, c) == "."]
        self.vidx = {p: i for i, p in enumerate(self.vac)}
        V = len(self.vac)
        self.V = V
        self.G = len(groups)
        # adjacency: for each vacancy, adjacent groups and adjacent vacancies
        self.vg = [sorted({gid[q] for q in self.nbr(p) if q in gid}) for p in self.vac]
        self.vv = [sorted({self.vidx[q] for q in self.nbr(p) if q in self.vidx}) for p in self.vac]
        self.gcol = [g[0] for g in groups]
        # group -> adjacent vacancies
        self.gv = [set() for _ in groups]
        for i, gs in enumerate(self.vg):
            for g in gs:
                self.gv[g].add(i)
        self.counts = {ch: sum(r.count(ch) for r in rows) for ch in "XO."}

    def nbr(self, p):
        r, c = p
        n = self.n
        if r > 0:
            yield (r - 1, c)
        if r + 1 < n:
            yield (r + 1, c)
        if c > 0:
            yield (r, c - 1)
        if c + 1 < n:
            yield (r, c + 1)

    def legal(self, xm, om):
        """Exact legality of original board plus X at vacancies in xm, O in om (bitmasks)."""
        assert xm & om == 0
        G, V = self.G, self.V
        parent = list(range(G + V))

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        def union(a, b):
            a, b = find(a), find(b)
            if a != b:
                parent[a] = b

        col = {}
        for i in range(V):
            if xm >> i & 1:
                col[i] = "X"
            elif om >> i & 1:
                col[i] = "O"
        for i, ch in col.items():
            for g in self.vg[i]:
                if self.gcol[g] == ch:
                    union(G + i, g)
            for j in self.vv[i]:
                if col.get(j) == ch:
                    union(G + i, G + j)
        alive = set()
        for i in range(V):
            if i in col:
                continue
            for g in self.vg[i]:
                alive.add(find(g))
            for j in self.vv[i]:
                if j in col:
                    alive.add(find(G + j))
        for g in range(G):
            if find(g) not in alive:
                return False
        for i in col:
            if find(G + i) not in alive:
                return False
        return True


def outcome_zero(board, e):
    """Return (left_first_wins, right_first_wins) for board - u_e, u_e = 2^-e canonical.
    Target state k in {-1 (zero), 0..e}. -u_k: Left option -u_{k-1} (k>=1), Right option 0 (k>=0).
    """
    V = board.V
    bits = [1 << i for i in range(V)]
    legal_cache = {}

    def legal(x, o):
        key = (x, o)
        r = legal_cache.get(key)
        if r is None:
            r = board.legal(x, o)
            legal_cache[key] = r
        return r

    @lru_cache(maxsize=None)
    def wins(x, o, k, left):
        # does the player to move win?
        full = x | o
        if left:
            if k >= 1 and not wins(x, o, k - 1, False):
                return True
            for b in bits:
                if not full & b and legal(x | b, o) and not wins(x | b, o, k, False):
                    return True
            return False
        else:
            if k >= 0 and not wins(x, o, -1, True):
                return True
            for b in bits:
                if not full & b and legal(x, o | b) and not wins(x, o | b, k, True):
                    return True
            return False

    assert legal(0, 0), "initial board illegal"
    lw = wins(0, 0, e, True)
    rw = wins(0, 0, e, False)
    return lw, rw, wins.cache_info().currsize


def reach_check(board):
    """Replay alternating Black-first history from empty, row-major in each color."""
    rows = board.rows
    n = board.n
    xs = [(r, c) for r in range(n) for c in range(n) if rows[r][c] == "X"]
    os_ = [(r, c) for r in range(n) for c in range(n) if rows[r][c] == "O"]
    assert len(xs) == len(os_), "unbalanced"
    # Independent simple flood-fill legality on full grid, incremental where cheap.
    grid = [["."] * n for _ in range(n)]

    def ok():
        seen = [[False] * n for _ in range(n)]
        for r in range(n):
            for c in range(n):
                ch = grid[r][c]
                if ch == "." or seen[r][c]:
                    continue
                stack = [(r, c)]
                seen[r][c] = True
                lib = False
                while stack:
                    p = stack.pop()
                    for q in board.nbr(p):
                        v = grid[q[0]][q[1]]
                        if v == ".":
                            lib = True
                        elif v == ch and not seen[q[0]][q[1]]:
                            seen[q[0]][q[1]] = True
                            stack.append(q)
                if not lib:
                    return False
        return True

    # Full check after every move is O(n^4); for big boards check every move locally.
    def ok_local(p):
        # groups whose liberty status can change: the placed stone's group and adjacent groups
        cand = [p] + [q for q in board.nbr(p) if grid[q[0]][q[1]] != "."]
        for s in cand:
            ch = grid[s[0]][s[1]]
            seen = {s}
            stack = [s]
            lib = False
            while stack and not lib:
                a = stack.pop()
                for q in board.nbr(a):
                    v = grid[q[0]][q[1]]
                    if v == ".":
                        lib = True
                        break
                    if v == ch and q not in seen:
                        seen.add(q)
                        stack.append(q)
            if not lib:
                return False
        return True

    for a, b in zip(xs, os_):
        grid[a[0]][a[1]] = "X"
        if not ok_local(a):
            return False, ("X", a)
        grid[b[0]][b[1]] = "O"
        if not ok_local(b):
            return False, ("O", b)
    assert ["".join(r) for r in grid] == rows
    return ok(), None
