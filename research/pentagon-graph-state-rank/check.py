"""Independent verifier. Python 3.10+, standard library, integer arithmetic."""
from itertools import product
import json
from math import prod
import sys


def require(condition, why):
    if not condition:
        raise ValueError(why)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def integral(obj):
    if type(obj) in (str, int):
        return True
    if type(obj) is list:
        return all(map(integral, obj))
    return type(obj) is dict and all(map(integral, obj.values()))


def check(cert):
    require(integral(cert) and type(cert) is dict, "wrong JSON types")
    require(set(cert) == {"terms", "decoder8", "masks", "demand", "capacity"}, "keys")

    # Construct the integer vector by applying the five controlled signs.
    state = dict.fromkeys(product(range(2), repeat=5), 1)
    for u, v in [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]:
        for bits in state:
            if bits[u] and bits[v]:
                state[bits] *= -1
    factors = {'0': (1, 0), '1': (0, 1), '+': (1, 1), '-': (1, -1)}
    terms = cert['terms']
    require(type(terms) is list and len(terms) == 6, "term count")
    for term in terms:
        require(type(term) is list and len(term) == 2, "term shape")
        w, s = term
        require(type(w) is int and w and type(s) is str and len(s) == 5
                and set(s) <= factors.keys(), "factor encoding")
    for bits, value in state.items():
        actual = sum(w * prod(factors[s[i]][bits[i]] for i in range(5)) for w, s in terms)
        require(actual == value, f"upper amplitude at {bits}")

    # Independently transform each flattening, then multiply by the supplied
    # integer matrix. Rows indexed by the listed even strings and their antipodes.
    ev = ['000', '011', '110', '101']
    od = ['111', '100', '001', '010']
    require(all(int(a, 2) ^ int(b, 2) == 7 for a, b in zip(ev, od)), "antipodes")
    require(sorted(ev + od) == [f"{i:03b}" for i in range(8)] and
            all(x.count('1') % 2 == 0 for x in ev), "parity")
    matrix = cert['decoder8']
    require(type(matrix) is list and len(matrix) == 4 and
            all(type(r) is list and len(r) == 4 and all(type(x) is int for x in r)
                for r in matrix), "decoder shape")
    for shift in range(5):
        rows = {s: [0]*4 for s in ev + od}
        for bits, value in state.items():
            left, middle, right, d, e = bits[shift:] + bits[:shift]
            for b in range(2):
                rows[f'{left}{b}{right}'][2*d+e] += -value if b and middle else value
        for j, s in enumerate(ev + od):
            for k, r in enumerate(matrix):
                entry = sum(x*y for x, y in zip(r, rows[s]))
                require(entry == 8 * int(j == k), f"decoder shift {shift} row {s} output {k}")

    # Generate the nonempty Cartesian supports from lists of allowed bits.
    options = {'0': '0', '1': '1', '*': '01'}
    masks = cert['masks']
    require(type(masks) is dict and len(masks) == 27, "mask count")
    local = []
    for symbols in product(options, repeat=3):
        key = ''.join(symbols)
        points = set(map(''.join, product(*(options[x] for x in symbols))))
        fixed = [len({s[k] for s in points}) == 1 for k in range(3)]
        score = sum(fixed) + fixed[1]
        good = [int(s in points) for s in ev]
        bad = [int(s in points) for s in od]
        require(masks.get(key) == [good, bad, score], "support " + key)
        if not sum(bad):
            require(sum(good) == 1 and score == 4, "zero odd support")
        local.append((sum(bad), score))

    # When N <= 2 the uncovered-row proof forces at most N odd entries
    # per remaining column. With N >= 3 no constraint on such entries is needed.
    floors = [min(cost for count, cost in local if count <= m) for m in (0, 1, 2, 4)]
    require(floors == [4, 2, 1, 0], "local floors")
    bounds = [4*n + (5-n)*floors[min(n, 3)] for n in range(6)]
    require(cert['demand'] == bounds, "demand")

    def total(axes):
        return sum((axes[i] == 'Z') + 2*(axes[(i+1)%5] == 'X') +
                   (axes[(i+2)%5] == 'Z') for i in range(5))

    cap = 5 * max(map(total, product('ZX?', repeat=5)))
    require(cap == cert['capacity'], "capacity")
    require(5 * min(bounds) > cap, "no contradiction")
    print("PASS: 32 amplitudes, 5 decoded cuts, 27 supports, 243 axis patterns")
    print(f"triple bounds {bounds}, global demand {5*min(bounds)} > capacity {cap}")


if __name__ == '__main__':
    try:
        if len(sys.argv) == 2 and sys.argv[1] == '-':
            data = json.load(sys.stdin, object_pairs_hook=unique)
        else:
            require(len(sys.argv) <= 2, "usage: python3 check.py [file|-]")
            with open(sys.argv[1] if len(sys.argv) == 2 else 'certificate.json') as stream:
                data = json.load(stream, object_pairs_hook=unique)
        check(data)
    except (ValueError, OSError) as exc:
        sys.exit(f"REJECT: {exc}")
