"""Replays the jumps in lists/icosahedron.txt and lists/dodecahedron.txt with exact numbers.

usage: python3 replay.py              both solids, short
       python3 replay.py icosahedron  every jump, and the positions at the end

A number a + b*p, where p is the golden ratio, is stored as the pair (a, b) of whole numbers. A jump over y takes x to
2y - x, so only whole numbers are added and doubled. At the end every grasshopper must stand at v0 + p^3 (v - v0), where
v is its own start and v0 is the start of grasshopper 0. Here p^3 = 1 + 2p = 2 + sqrt 5."""
import os
import sys

VALUE = {"0": (0, 0), "1": (1, 0), "-1": (-1, 0), "p": (0, 1), "-p": (0, -1), "q": (-1, 1), "-q": (1, -1)}


def read(name):
    start, jumps = [], []
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "lists", name + ".txt"), encoding="utf-8") as f:
        for line in f:
            w = line.split()
            if w and w[0] == "vertex":
                assert int(w[1]) == len(start)
                start.append([VALUE[c] for c in w[2:5]])
            elif w and w[0] == "jump":
                jumps.append((int(w[1]), int(w[2])))
    return start, jumps


def show(x):
    def number(c):
        a, b = c
        s = f"{a}" if a or not b else ""
        if b:
            s += ("+" if b > 0 and s else "-" if b < 0 else "") + (f"{abs(b)}p" if abs(b) != 1 else "p")
        return s
    return "(" + ", ".join(number(c) for c in x) + ")"


def jump(x, y):
    return [(2 * c - a, 2 * d - b) for (a, b), (c, d) in zip(x, y)]


def target(v, v0):
    """v0 + (1 + 2p)(v - v0); note (1 + 2p)(a + bp) = (a + 2b) + (2a + 3b)p, because p^2 = p + 1."""
    out = []
    for (a, b), (c, d) in zip(v, v0):
        a, b = a - c, b - d
        out.append((c + a + 2 * b, d + 2 * a + 3 * b))
    return out


def replay(name, talk):
    start, jumps = read(name)
    now = [list(x) for x in start]
    for n, (i, j) in enumerate(jumps, 1):
        new = jump(now[i], now[j])
        if talk:
            print(f"{n:3}. {i} jumps over {j}: {show(now[i])} -> {show(new)}")
        now[i] = new
    good = all(now[i] == target(v, start[0]) for i, v in enumerate(start))
    if talk:
        for i, x in enumerate(now):
            print(f"grasshopper {i}: start {show(start[i])}, end {show(x)}")
    print(f"{name}: {len(jumps)} jumps,", "the end is the start enlarged by 2 + sqrt 5 = 4.236... about vertex 0" if good
          else "WRONG: the end is not the enlarged solid")
    return good


if __name__ == "__main__":
    names = sys.argv[1:] or ["icosahedron", "dodecahedron"]
    if not set(names) <= {"icosahedron", "dodecahedron"}:
        sys.exit(__doc__)
    sys.exit(0 if all([replay(n, bool(sys.argv[1:])) for n in names]) else 1)
