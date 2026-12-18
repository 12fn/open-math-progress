"""Model of the A290187 puzzle (three-colour Tower of Hanoi, 3n discs).

Colours 0=red, 1=blue, 2=white; rods 0,1,2 (OEIS rods 1,2,3).
A *level* is the triple of discs of one size.  An arrangement of a level is a
triple of tuples (bottom->top) of colours, one tuple per rod: 60 arrangements.
State of the puzzle with n sizes = (x_1,...,x_n), x_s = arrangement of size s
(1 = smallest).  Every tuple of arrangements is a legal position (equal sizes
may stack in any order; on each rod sizes are weakly decreasing bottom->top).

Move of a size-s disc from rod i to rod j (i != j): it must be the top size-s
disc on rod i, and there must be no smaller disc on rod i (above it) nor on
rod j (it may not sit on a smaller disc) -- i.e. every smaller level is
entirely on the third rod k = 3-i-j.  It may sit on equal or larger discs.
"""
import itertools

def _gen():
    start = ((0,), (1,), (2,))
    seen = {start: 0}; order = [start]; q = [start]
    while q:
        a = q.pop(0)
        for i in range(3):
            if not a[i]: continue
            for j in range(3):
                if i == j: continue
                l = list(a); l[i] = a[i][:-1]; l[j] = a[j] + (a[i][-1],)
                b = tuple(l)
                if b not in seen:
                    seen[b] = len(order); order.append(b); q.append(b)
    return order, seen

ARR, IDX = _gen()
assert len(ARR) == 60
A0 = IDX[((0,), (1,), (2,))]          # red|blue|white
AG = IDX[((2,), (0,), (1,))]          # white|red|blue  (red->rod2, blue->rod3, white->rod1)
PAIRS = [(i, j) for i in range(3) for j in range(3) if i != j]

def move(a, i, j):
    """arrangement index after moving top disc of rod i to rod j, or -1"""
    t = ARR[a]
    if not t[i]: return -1
    l = list(t); l[i] = t[i][:-1]; l[j] = t[j] + (t[i][-1],)
    return IDX[tuple(l)]

MV = [[move(a, i, j) for (i, j) in PAIRS] for a in range(60)]
def conc(a):
    t = ARR[a]
    for k in range(3):
        if len(t[k]) == 3: return k
    return -1
CONC = [conc(a) for a in range(60)]
TOWER = {k: [a for a in range(60) if CONC[a] == k] for k in range(3)}   # 6 each

def neighbours(x):
    """x: tuple of arrangement indices (x[0] = smallest size). yields (y, s, i, j)"""
    k = None
    for s in range(len(x)):
        for p, (i, j) in enumerate(PAIRS):
            if k is not None and (i == k or j == k): continue
            b = MV[x[s]][p]
            if b >= 0:
                yield x[:s] + (b,) + x[s+1:], s, i, j
        c = CONC[x[s]]
        if c < 0 or (k is not None and c != k): break
        k = c

def arr_name(a):
    return "|".join("".join("RBW"[c] for c in r) or "-" for r in ARR[a])

def write_table(path):
    with open(path, "w") as f:
        f.write("60 %d %d\n" % (A0, AG))
        for a in range(60):
            f.write(" ".join(map(str, MV[a])) + " %d\n" % CONC[a])

if __name__ == "__main__":
    import sys
    write_table(sys.argv[1])
    for a in range(60): print(a, arr_name(a), CONC[a])
