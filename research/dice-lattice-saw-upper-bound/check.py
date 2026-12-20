#!/usr/bin/env python3
"""A proof checker. Standard-library Python with arbitrary-precision integers.
No dependency on the state generator, pruning, or rounding programs.
"""
import sys

origin = (0, 0)
back = (-1, 0)
last_face = {origin, back, (-1, 1)}
around = [(1, 0), (0, 1), (-1, 1), back, (0, -1), (1, -1)]

def read_slots():
    # Walk each hexagonal ring, starting at its rightmost point.
    pts = []
    for r in range(1, 7):
        x, y = r, 0
        for dx, dy in around[2:]+around[:2]:
            for _ in range(r):
                pts.append((x, y))
                x += dx
                y += dy
    return pts

def fan():
    # Cut each unit coordinate square along the NW-SE diagonal.
    pairs = []
    for i in (-1, 0):
        for j in (-1, 0):
            for apex in [(i, j), (i+1, j+1)]:
                f = {apex, (i+1, j), (i, j+1)}
                if origin in f and f != last_face:
                    for u in f - {origin, back}:
                        v, = f - {origin, u}
                        pairs.append((u, v))
    def order(move):
        (a,b), (c,d) = move
        return (around.index((a,b)), b*c-a*d)
    return sorted(pairs, key=order)

def require(cond, message):
    if not cond:
        raise ValueError(message)

def verify(lines, numerator):
    pts = read_slots()
    moves = fan()
    require(len(moves) == len(set(moves)) == 9, "fan")
    require(numerator > 10**6, "threshold")
    memory = [set()]
    weights = [0]
    children = [[]]
    for i, line in enumerate(lines, 1):
        parts = line.split()
        require(len(parts) == 11, f"row {i} format")
        mask = int(parts[0], 16)
        w, *row = map(int, parts[1:])
        require(0 < mask < 1 << len(pts), f"row {i} mask")
        seen = set()
        while mask:
            bit = mask & (-mask)
            seen.add(pts[bit.bit_length()-1])
            mask -= bit
        require(back in seen and w > 0, f"row {i} invariant")
        memory.append(seen)
        weights.append(w)
        children.append(row)
    require(len(memory)>1 and memory[1] == {back}, "initial memory")
    # Subtract one from the squared numerator to certify strictness.
    limit = numerator**2 - 1
    for i in range(1, len(memory)):
        known = memory[i] | {origin}
        total = 0
        for ((a,b), (c,d)), k in zip(moves, children[i], strict=True):
            if (a,b) in known:
                require(k == 0, f"row {i} blocked")
            else:
                require(1 <= k < len(memory), f"row {i} missing child")
                # Physical images of (0,0), (-1,0), (-1,1) in the child
                # must be destination, old tip, third corner respectively.
                for x, y in memory[k]:
                    require(((x+1)*a+y*c, (x+1)*b+y*d) in known,
                            f"row {i} invents an obstacle on entry to {k}")
                total += weights[k]   # count choices, even with equal k
        require(total * 10**12 <= limit * weights[i], f"row {i} weight")
    return len(weights)-1

if __name__ == "__main__":
    try:
        with open(sys.argv[1], encoding='ascii') as f:
            n = verify(f, int(sys.argv[2]))
        print(f"PASS {n} rows, mu < {int(sys.argv[2])}/1000000")
    except (ValueError, OSError, IndexError) as exc:
        sys.exit(f"REJECT {exc}")
