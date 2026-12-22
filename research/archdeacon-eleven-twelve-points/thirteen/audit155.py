#!/usr/bin/env python3
"""Check a positive control for the even-five-set filter."""

from itertools import combinations
from pathlib import Path

N = 12


def folded():
    result = []
    for vertex in range(N):
        neighbors = [(vertex + shift) % N for shift in range(1, N)]
        right = [neighbor for neighbor in neighbors if (vertex + neighbor) % N < N // 2]
        left = [neighbor for neighbor in neighbors if (vertex + neighbor) % N >= N // 2]
        result.append(right + left[::-1])
    return result


def nonplanar(rows, quad):
    signs = []
    for vertex in quad:
        cycle = [neighbor for neighbor in rows[vertex] if neighbor in quad]
        start = cycle.index(min(cycle))
        cycle = cycle[start:] + cycle[:start]
        signs.append(cycle[1] < cycle[2])
    return signs not in ([True, False, True, False], [False, True, False, True])


def normalized(rows):
    best = None
    for root, row in enumerate(rows):
        for ordered in (row, row[::-1]):
            for start in range(N - 1):
                inverse = [root] + ordered[start:] + ordered[:start]
                names = {old: new for new, old in enumerate(inverse)}
                image = []
                forward = ordered is row
                for old in inverse:
                    cycle = [names[v] for v in rows[old]]
                    if not forward:
                        cycle.reverse()
                    first = cycle.index(min(cycle))
                    image.extend(cycle[first:] + cycle[:first])
                if best is None or image < best:
                    best = image
    return best


def packed(rows, score):
    canonical = normalized(rows)
    values = [canonical[i * (N-1) + j] for i in range(1, N) for j in range(1, N-1)]
    return bytes([score] + [a | (b << 4) for a, b in zip(values[::2], values[1::2])])


def main():
    rows = folded()
    a, b = rows[0].index(3), rows[0].index(4)
    if abs(a-b) != 1:
        raise RuntimeError('Plant labels must be adjacent in the row')
    rows[0][a], rows[0][b] = rows[0][b], rows[0][a]
    bad = {quad for quad in combinations(range(N), 4) if nonplanar(rows, quad)}
    witness = next((five for five in combinations(range(N), 5)
                    if sum(quad in bad for quad in combinations(five, 4)) % 2 == 0), None)
    if len(bad) != 155 or witness is None:
        raise RuntimeError('Expected a score-155 plant with an even-scoring five-set')
    target = packed(rows, len(bad))
    for bucket in range(512):
        path = Path('table12wide') / f'{bucket}.bin'
        data = path.read_bytes()
        if any(data[i:i+len(target)] == target for i in range(0, len(data), len(target))):
            print(f'Score-155 parity plant recovered in class bucket {bucket}. Even five-set {witness}.')
            return
    raise RuntimeError('Score-155 parity plant missing from the filtered census')


if __name__ == '__main__':
    main()
