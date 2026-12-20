"""Independent NoGo engine: legality by explicit liberty flood fill; exact canonical forms."""
import sys
from functools import lru_cache
import cgt
sys.setrecursionlimit(1000000)

class Board:
    def __init__(self, rows):
        assert len(set(map(len, rows))) == 1
        self.rows = rows; self.H = len(rows); self.W = len(rows[0])
        self.cells = {(r, c): rows[r][c] for r in range(self.H) for c in range(self.W)}
        self.nb = {p: [q for q in ((p[0]+1,p[1]),(p[0]-1,p[1]),(p[0],p[1]+1),(p[0],p[1]-1)) if q in self.cells]
                   for p in self.cells}
        self.vac = [p for p, v in self.cells.items() if v == '.']
    def color(self, p, st):
        v = self.cells[p]
        return st.get(p, '.') if v == '.' else v
    def group_live(self, p, st):
        col = self.color(p, st); seen = {p}; todo = [p]
        while todo:
            q = todo.pop()
            for n in self.nb[q]:
                cn = self.color(n, st)
                if cn == '.': return True
                if cn == col and n not in seen: seen.add(n); todo.append(n)
        return False
    def legal_position(self, st):
        seen = set()
        for p in self.cells:
            if self.color(p, st) != '.' and p not in seen:
                col = self.color(p, st); grp = {p}; todo = [p]; live = False
                while todo:
                    q = todo.pop()
                    for n in self.nb[q]:
                        cn = self.color(n, st)
                        if cn == '.': live = True
                        elif cn == col and n not in grp: grp.add(n); todo.append(n)
                seen |= grp
                if not live: return False
        return True
    def legal_move(self, st, p, col):
        if self.color(p, st) != '.': return False
        st2 = dict(st); st2[p] = col
        if not self.group_live(p, st2): return False
        for n in self.nb[p]:
            cn = self.color(n, st2)
            if cn not in ('.', col) and not self.group_live(n, st2): return False
        return True

def value(board, vac=None, init=None):
    """Canonical form of the NoGo position restricted to moves on `vac` (default all vacancies)."""
    vac = list(board.vac if vac is None else vac)
    base = dict(init or {})
    memo = {}
    def rec(key):
        if key in memo: return memo[key]
        st = dict(base); st.update(key)
        L = []; R = []
        for p in vac:
            if p in st: continue
            for col, lst in (('X', L), ('O', R)):
                if board.legal_move(st, p, col):
                    lst.append(rec(key | {(p, col)}))
        g = cgt.canon(L, R); memo[key] = g; return g
    g = rec(frozenset())
    return g, len(memo)
