"""Example generator. The proof in Latin.lean does not depend on this file."""
from itertools import combinations_with_replacement
import json


def tableaux(shape):
    """Assign one cell at a time, starting with the shortest row."""
    occupied = [set() for _ in range(shape[0])]
    grid = [[] for _ in shape]

    def fill(i):
        if i < 0:
            yield [row.copy() for row in grid]
            return
        c = len(grid[i])
        if c == shape[i]:
            yield from fill(i - 1)
            return
        for x in range(1, shape[i] + 1):
            if x not in grid[i] and x not in occupied[c]:
                grid[i].append(x)
                occupied[c].add(x)
                yield from fill(i)
                occupied[c].remove(x)
                grid[i].pop()

    yield from fill(len(shape) - 1)


def inject(tableau, singleton=False):
    """Paper injection, with the topmost eligible root at each step."""
    rows = [[1] + [0 if x == 1 else x for x in row] for row in tableau]
    for j in range(len(rows), 1, -1):
        ones = {row.index(1): i for i, row in enumerate(rows) if row[0] != 1}
        for root, row in enumerate(rows):
            if row[0] != 1:
                continue
            i = root
            path = []
            while i is not None and len(rows[i]) > j:
                path.append(i)
                i = ones.get(rows[i].index(j))
            if i is None:
                for r in path:
                    a, b = rows[r].index(1), rows[r].index(j)
                    rows[r][a], rows[r][b] = j, 1
                break
        else:
            raise ValueError("no eligible root")
    if singleton:
        rows.append([0])
    return [[x + 1 for x in row] for row in rows]


def records():
    for h in range(1, 5):
        for ascending in combinations_with_replacement(range(1, 5), h):
            shape = ascending[::-1]
            yield [shape, [[t, inject(t, True)] for t in tableaux(shape)]]


if __name__ == "__main__":
    print("[")
    sep = ""
    for shape, pairs in records():
        print(sep + "[" + json.dumps(shape) + ", [")
        print(",\n".join(json.dumps(p, separators=(",", ":")) for p in pairs))
        print("]]", end="")
        sep = ",\n"
    print("\n]")
