"""Check each literal square without the constructor. See proof.md for soundness."""
from pathlib import Path
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def graph(rows):
    """Find the exact conflict graph when forced colors and group separation allow."""
    n = len(rows)
    require(n > 0 and all(len(row) == n and set(row) <= set(".XO") for row in rows),
            "geometry")
    b = "".join(rows)
    require(b.count("X") == b.count("O"), "counts")

    def near(p):
        if p >= n:
            yield p-n
        if p+n < n*n:
            yield p+n
        if p % n:
            yield p-1
        if (p+1) % n:
            yield p+1

    group = {}
    liberties = {}
    holes = set()
    for p, c in enumerate(b):
        if c == ".":
            holes.add(p)
        elif p not in group:
            group[p] = p
            libs = set()
            stack = [p]
            while stack:
                for q in near(stack.pop()):
                    if b[q] == ".":
                        libs.add(q)
                    elif b[q] == c and q not in group:
                        group[q] = p
                        stack.append(q)
            require(libs, "dead group")
            liberties[p] = libs

    play = {}
    merged = {}
    taken = set()
    for p in holes:
        touches = {group[q] for q in near(p) if q in group}
        adjacent = set(near(p)) & holes
        for c in "XO":
            # Can a single stone be added? Check capture, then suicide.
            if any(b[g] != c and liberties[g] == {p} for g in touches):
                continue
            friends = {g for g in touches if b[g] == c}
            reach = adjacent.union(*(liberties[g] for g in friends)) - {p}
            if not reach:
                continue
            require(p not in play, "ambiguous color")
            require(not (friends & taken), "moves share a friendly group")
            taken.update(friends)
            play[p] = c
            merged[p] = reach
    require(all(play.get(q) != c for p,c in play.items() for q in near(p)),
            "adjacent like-colored moves")
    # A merged group cannot lose all its liberties. An old group with no
    # possible friendly extension must also have a remaining liberty.
    forbids = [v | {p} for p,v in merged.items()]
    forbids.extend(v for g,v in liberties.items() if g not in taken)
    active = [a for a in forbids if a <= play.keys()]
    edges = {frozenset(a) for a in active if len(a) == 2}
    adj = {p: set() for p in play}
    for p,q in edges:
        adj[p].add(q)
        adj[q].add(p)
    for a in active:
        require(any(not adj[p].isdisjoint(a) for p in a), "higher-order conflict")
    return play, adj, len(holes)


def identify(rows, e):
    """Recognize a colored graph up to isomorphism. No coordinates are assumed."""
    colors, adj, nempty = graph(rows)
    left = set(colors)

    def take(p, c, degree):
        require(p in left and colors[p] == c and len(adj[p]) == degree, "bad vertex")
        left.remove(p)
        return p

    def follow(p, c, degree):
        candidates = [q for q in adj[p] if q in left and colors[q] == c and len(adj[q]) == degree]
        require(len(candidates) == 1, "missing or ambiguous edge")
        return take(candidates[0], c, degree)

    if e == 0:
        require(len(left) == 1, "wrong unit game")
        take(next(iter(left)), "X", 0)
    else:
        # Half. Its black leaf is unique, the two ends of -P_n have
        # opposite colors but the black one has a white neighbor.
        roots = [p for p in left if colors[p] == "X" and len(adj[p]) == 1
                 and colors[next(iter(adj[p]))] == "X"]
        require(len(roots) == 1, "no half")
        b = follow(take(roots[0], "X", 1), "X", 2)
        follow(b, "O", 1)
        if e > 1:
            start = [p for p in left if colors[p] == "O" and len(adj[p]) == 1]
            require(len(start) == 1, "no chain")
            a = take(start[0], "O", 1)
            for i in range(1, e):
                b = follow(a, "O", 3)
                follow(b, "X", 1)
                c = follow(b, "O", 2)
                d = follow(c, "X", 1 if i == e-1 else 2)
                if i < e-1:
                    a = follow(d, "O", 2)
    require(not left, "extra moves")
    return f"e={e}  side={len(rows)}  vacancies={nempty}  moves={len(colors)}  edges={sum(map(len,adj.values()))//2}"


if __name__ == "__main__":
    for path in sorted(Path("cert").glob("e*.json"), key=lambda p: int(p.stem[1:])):
        e = int(path.stem[1:])
        print(identify(json.loads(path.read_text()), e))
