"""Explicit solution of the A290187 puzzle with 12*2^n - 8n - 10 moves (n >= 2),
and an independent replay checker working on explicit stacks of (size, colour) discs.

Rods 0,1,2 (OEIS: 1,2,3).  A move is a pair (i, j): top disc of rod i goes to rod j.
"""
import sys

def mov(j, a, b):
    """Mov_j(a->b): transfer the 3j smallest discs, all on rod a, to rod b.  3*2^j - 3 moves."""
    if j == 0: return
    c = 3 - a - b
    yield from mov(j - 1, a, c)
    for _ in range(3): yield (a, b)
    yield from mov(j - 1, c, b)

def gather(j, k, x, y):
    """Gather_j(k,x,y): from a position in which each rod holds j discs of sizes 1..j (one colour per
    rod) to all 3j discs on rod k.  g_j = 6*2^j - 4j - 6 moves."""
    if j == 0: return
    yield from gather(j - 1, y, k, x)
    yield (x, k)
    yield from mov(j - 1, y, x)
    yield (y, k)
    yield from mov(j - 1, x, k)

def solution(n):
    """Sol_n for n >= 1 (optimal for n >= 2)."""
    m = n - 1
    yield from gather(m, 0, 1, 2)
    yield (2, 1)
    yield from mov(m, 0, 1)
    yield (0, 2)
    yield from mov(m, 1, 2)
    yield (1, 0); yield (1, 0)
    yield from mov(m, 2, 0)
    yield (2, 1)
    yield from mov(m, 0, 1)
    yield (0, 2)
    back = list(gather(m, 1, 2, 0))          # Gather from the goal position onto rod 1 ...
    for (i, j) in reversed(back): yield (j, i)   # ... reversed

def replay(n, moves):
    """Independent checker: explicit stacks.  Returns number of moves; raises on illegal move or wrong end."""
    rods = [[(s, c) for s in range(n, 0, -1)] for c in range(3)]      # rod c: colour c, sizes n..1 bottom->top
    cnt = 0
    for (i, j) in moves:
        assert i != j and rods[i], "empty source at move %d" % cnt
        d = rods[i].pop()
        assert not rods[j] or rods[j][-1][0] >= d[0], "larger on smaller at move %d" % cnt
        rods[j].append(d); cnt += 1
    goal = [[(s, (r - 1) % 3) for s in range(n, 0, -1)] for r in range(3)]   # red->rod 2, blue->rod 3, white->rod 1
    assert rods == goal, "wrong final position"
    return cnt

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    for n in range(1, N + 1):
        L = replay(n, solution(n)); f = 12 * 2**n - 8 * n - 10
        print("n=%2d  replayed length %7d   12*2^n-8n-10 = %7d   %s" % (n, L, f, "OK" if L == f else ("(n=1: 6 moves, optimum is 5)" if n == 1 else "MISMATCH")))
        assert L == f or n == 1
    if len(sys.argv) > 2:
        print(" ".join("%d%d" % (i + 1, j + 1) for i, j in solution(int(sys.argv[2]))))
