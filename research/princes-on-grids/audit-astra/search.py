"""Independent finite searches. No access to construction or witness data."""
from itertools import combinations, permutations
from math import comb, perm
from random import Random


def layers(N, n):
    """For each start, BFS in the grid graph. Masks at levels 0 through D."""
    V, D = n*N, n+N-2
    adj = []
    for v in range(V):
        row, col = divmod(v, N)
        adj.append({a*N+b for a, b in ((row, col+1), (row, col-1),
                                        (row+1, col), (row-1, col))
                    if 0 <= a < n and 0 <= b < N})
    result = []
    for v in range(V):
        masks = []
        frontier = {v}
        seen = set()
        for _ in range(D+1):
            masks.append(sum(1 << w for w in frontier))
            seen.update(frontier)
            frontier = {z for w in frontier for z in adj[w]} - seen
        assert len(seen) == V and not frontier
        result.append(masks)
    return result


def enumerate_all(N, n):
    V, D = n*N, n+N-2
    masks = layers(N, n)
    counts = []
    for k in range(D+1):
        seen, maximum, full = 0, 0, 0
        for radii in combinations(range(1, D+1), k):
            for vertices in permutations(range(V), k):
                covered = 0
                for value, vertex in zip(radii, vertices):
                    covered |= masks[vertex][value]
                seen += 1
                maximum = max(maximum, covered.bit_count())
                full += covered.bit_count() == V
        assert seen == comb(D, k)*perm(V, k)
        counts.append((seen, maximum, full))
    print(f"ENUM {N} {n} by k=0..{D} (placements, max targets, solutions) {counts}")
    assert sum(z for _, _, z in counts) == 0


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def solve(N, n):
    """SAT search with positive cover clauses and pairwise negative conflicts.
    Split on the first true variable of a shortest unsatisfied cover clause.
    """
    masks = layers(N, n)
    V, D = n*N, n+N-2
    variables, hits = [], []
    by_center, by_value, cover = [0]*V, [0]*(D+1), [0]*V
    for center in range(V):
        for value in range(1, D+1):
            targets = masks[center][value]
            if not targets:   # always deletable
                continue
            bit = 1 << len(variables)
            variables.append((center, value))
            hits.append(targets)
            by_center[center] |= bit
            by_value[value] |= bit
            for w in indices(targets):
                cover[w] |= bit
    block = [by_center[u] | by_value[r] for u, r in variables]
    nodes = 0

    class Restart(Exception):
        pass

    def branch(missing, available):
        nonlocal nodes
        nodes += 1
        if limit is not None and nodes > limit:
            raise Restart
        if missing == 0:
            return []
        clause = min((cover[w] & available for w in indices(missing)),
                     key=int.bit_count)
        if not clause:
            return None
        choices = sorted(indices(clause),
                         key=lambda i: ((missing & hits[i]).bit_count(), rank[i]),
                         reverse=True)
        for i in choices:
            sub = branch(missing & ~hits[i], available & ~block[i])
            if sub is not None:
                return [i] + sub
            available &= ~(1 << i)  # earlier choices now false
        return None

    # Vary only the tie order for quick witness discovery. A cut-off never
    # returns UNSAT. The final attempt has no node limit.
    rank = list(reversed(range(len(variables))))
    random = Random(1000*N + n)
    for attempt in range(51):
        limit = nodes + 1500 if attempt < 50 else None
        try:
            result = branch((1 << V)-1, (1 << len(variables))-1)
            break
        except Restart:
            random.shuffle(rank)
    if result is None:
        return None, nodes
    return [(variables[i][1], *divmod(variables[i][0], N)) for i in result], nodes


if __name__ == "__main__":
    from verify import direct
    assert __debug__
    for width in (2, 4):
        enumerate_all(width, 2)
    positives, negatives = 0, []
    for width in range(2, 18):
        for height in range(2, width+1):
            witness, visits = solve(width, height)
            if witness is None:
                negatives.append((width, height))
                print(f"UNSAT {width} {height} nodes={visits}")
            else:
                assert not direct(width, height, witness)[0]
                positives += 1
                print(f"SAT {width} {height} nodes={visits} (label,row,col) {witness}")
    assert positives == 134 and negatives == [(2, 2), (4, 2)]
    print(f"Small searches passed. SAT={positives} UNSAT={negatives}")
