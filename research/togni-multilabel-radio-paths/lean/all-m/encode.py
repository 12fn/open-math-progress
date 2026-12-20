"""Reconstruct the packed certificate literals and compare them with the Lean sources.

This optional provenance check plays no role in the formal proof.
"""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def states(k):
    with (ROOT.parents[1] / "cert" / f"k{k}_bottom.cert").open() as src:
        next(src)
        next(src)
        for line in src:
            *columns, value = map(int, line.split())
            yield columns, value


def pack(values, width):
    return sum(x << (i * width) for i, x in enumerate(values))


def literals(name):
    return [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", (ROOT / name).read_text())]


def four():
    # Place larger buckets first, finding the smallest free translation.
    buckets = [[] for _ in range(503)]
    for columns, value in states(4):
        key = pack(columns, 10)
        buckets[key % 503].append((key, value))
    offsets = [0] * 503
    table = {}
    for i, bucket in sorted(enumerate(buckets), key=lambda item: -len(item[1])):
        shift = next(d for d in range(2053)
                     if all((key+d) % 2053 not in table for key, _ in bucket))
        offsets[i] = shift
        for key, value in bucket:
            table[(key+shift) % 2053] = value
    assert len(table) == 1189
    assert literals("Certificate.lean") == [
        pack(offsets, 12), pack((table.get(j, 0) for j in range(2053)), 7)]
    print("k = 4 matched all 1189 potential entries")


def profile(position, column):
    # Store six bits per row, one for each future column, earliest first.
    rows = [y for y in range(19) if column >> y & 1]
    def blocked(y):
        duration = max([0] + [position + 1 - abs(y-z) for z in rows])
        return (1 << duration) - 1
    return pack(map(blocked, range(19)), 6)


def layers(x):
    # The Lean checker uses one 19-bit field per future column.
    return sum(((x >> (6*y+d)) & 1) << (19*d+y)
               for y in range(19) for d in range(6))


def six():
    effects, potential = {}, {}
    for columns, value in states(6):
        x = 0
        for i, c in enumerate(columns):
            if (i, c) not in effects:
                effects[i, c] = profile(i, c)
            x |= effects[i, c]
        potential[x] = max(potential.get(x, 0), value)

    # index[y][k] contains all representatives blocking row y at most k steps.
    index = [[0]*7 for _ in range(19)]
    reps = []

    def duration(x, y):
        return (x >> (6*y) & 63).bit_count()

    def subsets(x):
        bits = -1
        for y in range(19):
            bits &= index[y][duration(x, y)]
            if not bits:
                break
        return bits

    # For equal potentials, proper subsets occur first in numerical order.
    for x in sorted(potential, key=lambda t: (-potential[t], t)):
        if subsets(x):
            continue
        bit = 1 << len(reps)
        reps.append(x)
        for y in range(19):
            for k in range(duration(x, y), 7):
                index[y][k] |= bit

    weights = [25]*13 + [24, 21, 16, 9, 4, 1]
    columns = {}
    for i, c in effects:
        if i == 5:
            rows = [y for y in range(19) if c >> y & 1]
            columns[c] = (sum(1 << (6*y) for y in rows), sum(weights[y] for y in rows))

    shift_mask = pack([31]*19, 6)

    def successors(x):
        for c, (mask, cost) in columns.items():
            if mask & x:
                continue
            updated = ((x >> 1) & shift_mask) | effects[5, c]
            bits = subsets(updated)
            choices = []
            while bits:
                z = reps[(bits & -bits).bit_length()-1]
                if potential[z] + 131 < potential[x] + 8*cost:
                    break
                choices.append(z)
                bits &= bits-1
            yield c, choices

    # Breadth-first numbering. Prefer known targets, then smaller branching.
    options = {x: list(successors(x)) for x in reps}
    queue, ids, links = [0], {0: 0}, []
    for x in queue:
        word = 0
        for c, choices in options[x]:
            z = min(choices, key=lambda t: (t not in ids, len(options[t])))
            if z not in ids:
                ids[z] = len(queue)
                queue.append(z)
            word |= ids[z] << (13*(c % 493))
        links.append(word)
    words = [(layers(x) << 9) + potential[x] for x in queue]
    words.extend([0]*(8192-len(words)))
    blocks = [pack(words[j:j+64], 123) for j in range(0, 8192, 64)]
    bans = pack((layers(effects[5, 1 << y]) for y in range(19)), 114)
    assert literals("TableSix.lean") == blocks + [bans, pack(weights, 5)] + links
    print(f"k = 6 matched {len(queue)} representatives from {len(potential)} profiles"
          f" with {sum(map(len, options.values()))} transitions")


if __name__ == "__main__":
    four()
    six()
