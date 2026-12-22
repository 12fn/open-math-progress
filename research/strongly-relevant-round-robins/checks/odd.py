"""Exclude too many isolated appearances by working backwards from final scores."""
from itertools import combinations, combinations_with_replacement, product


def layouts(n, k, free):
    # Record labels are in time order. Intervals are inclusive.
    if len(free) < 2*k+1:
        return
    if not k:
        yield (), sorted(free)
        return
    for lo in sorted(free):
        for hi in range(lo+1, min(n, lo+(n-1)//2)):
            if hi not in free:
                break
            for rest, gaps in layouts(n, k-1, free-set(range(lo, hi+1))):
                yield ((lo, hi),)+rest, gaps


def possible(i, records, final, pending, distinct):
    # pending holds the union of required suffixes from later records.
    n = len(final)
    lo, hi = records[i]
    active = {v for edge in pending if i in edge for v in edge}
    if distinct and active:
        return False
    need = final[i]-lo-sum(w == i for w, l in pending)
    losses = hi-final[i]-sum(l == i for w, l in pending)
    if min(need, losses) < 0:
        return False
    others = set(range(n)) - active - {i}
    for beat in combinations(others, need):
        for lost in combinations(others-set(beat), losses):
            edges = pending + [(i,j) for j in beat] + [(j,i) for j in lost]
            low, high = list(final), list(final)
            for w,l in edges:
                low[w] -= 1
                high[l] += 1
            if min(low) < 0 or max(high) >= n:
                continue
            if any(j != t and low[j] <= b and high[j] >= a
                   for t,(a,b) in enumerate(records[:i+1]) for j in range(n)):
                continue
            if i == 0 or possible(i-1, records, final, edges, distinct):
                return True
    return False


def verify(n):
    count = 0
    for k in (1,2,3):
        for blocks, gaps in layouts(n, k, set(range(n))):
            total = n-k-len(gaps)
            if total < max(2,n-4):
                continue
            distinct = n <= 7 and total == max(2,n-4)
            for rest in combinations_with_replacement(gaps, n-k):
                for last in product(*(range(a,b+1) for a,b in blocks)):
                    scores = last+rest
                    if 2*sum(scores) != n*(n-1):
                        continue
                    ordered = sorted(scores)
                    if any(2*sum(ordered[:r]) < r*(r-1) for r in range(2,n)):
                        continue
                    count += 1
                    if possible(k-1, blocks, scores, [], distinct):
                        raise ValueError((n, blocks, scores, distinct))
    assert count == {5:4,7:26,9:56,11:114,13:200}[n]
    print('n', n, 'candidate score lists with timed intervals', count, 'all excluded')


def examples(n):
    # Core players 2..n-1. Player 0 is A, player 1 is B.
    core = range(2, n)
    games = [(i, j) for i in core for j in core if 0 < (j-i)%(n-2) <= (n-3)//2]
    if n <= 7:
        for i in core:
            if n == 7 and i == 2:
                games.append((i,1))
            else:
                games.extend([(i,0),(1,i)])
        if n == 7:
            games.append((0,2))
        games.append((1,0))
    else:
        games.append((1,0))
        special = [(i,0) for i in core] + [(1,i) for i in core]
        games.extend(sorted(special,key=lambda pair: max(pair)<n//2))
    assert len(games) == n*(n-1)//2 == len({frozenset(g) for g in games})
    scores, left = [0]*n, [n-1]*n
    matches = appearances = 0
    for w,l in games:
        bad = sum(all(i==j or scores[i]>scores[j]+left[j] or
                      scores[j]>scores[i]+left[i] for j in range(n)) for i in (w,l))
        matches += bool(bad)
        appearances += bad
        scores[w] += 1
        left[w] -= 1
        left[l] -= 1
    assert (matches, appearances) == {5:(1,2),7:(2,3)}.get(n,(n-5,n-5))


if __name__ == '__main__':
    for size in (5,7,9,11,13):
        verify(size)
        examples(size)
    print('Odd lower-bound examples passed')
