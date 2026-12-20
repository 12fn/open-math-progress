"""Standalone exact verifier by counting matchings connected to TWO given ones.

No input besides the five certificates. Standard Python 3. See proof.md.
"""
import sys
from hashlib import sha256
from math import factorial
from pathlib import Path

# OEIS b-file prefix fingerprints for provenance only. See compare_oeis.py.
archives = {
    "A264614": (13, 55, "21d9da511b535c0fd53d3e354868f0b452d8af249285ead8fca03b236f8d43a2"),
    "A264615": (12, 48, "eab76226e95fdcaba2d0cdbcd8cff0a2aa08d8ef4cabc8c3b91bfe5f356c8188"),
    "A264616": (14, 49, "27fe5fc04b1920db180d7f15b1c21a3c0f9d6c77541ba4c607bc5d1a6347c121"),
    "A264617": (13, 43, "7776689ecdc9df039bea4dc4cf72219997ebba71703312d3f10f5ba648be92ea"),
}


def require(p, message):
    if not p:
        raise ValueError(message)


def parse(path):
    tables = {}
    for name, (end, count, digest) in archives.items():
        lines = (path / (name + ".txt")).read_text("ascii").splitlines()
        require(len(lines) == 64, name + " row count")
        tables[name] = {}
        prefix = []
        for n, line in enumerate(lines, 1):
            label, *values = map(int, line.split())
            require(n == label and min(values) >= 0, (name, n, "labels or signs"))
            tables[name][n] = values
            if n <= end:
                prefix.extend(values)
        normalized = ''.join(f"{k} {x}\n" for k, x in enumerate(prefix, 1))
        require(len(prefix) == count and sha256(normalized.encode()).hexdigest() == digest,
                name + " published prefix")
    types = {}
    with (path / "cycles.tsv").open(encoding="ascii") as f:
        require(next(f) == "n\tlengths\tunsigned\tsigned\n", "cycle header")
        for line in f:
            n, parts, u, s = line.strip().split("\t")
            key = tuple(map(int, parts.split(",")))
            require(sum(key) == int(n) and key not in types, ("cycle key", line))
            types[key] = (int(u), int(s))
    return tables, types


def profiles(n, low=2):
    """Generate partitions without singletons once each, smallest part first."""
    if n >= low:
        yield (n,)
    for a in range(low, n//2+1):
        for tail in profiles(n-a, a):
            yield (a,) + tail


def insert(tail, x):
    return tuple(sorted(tail + (x,)))


def connected(p, previous):
    """Count possible third matchings. Distinguish a vertex on the shortest cycle."""
    a = p[0]
    rest = p[1:]
    # Same component, same parity (signed model only).
    u = 0
    s = (a-1) * previous[insert(rest, a-1)][1]
    # Same component, opposite parity, neither immediate neighbor.
    for l in range(1, a-1):
        t, v, _ = previous[insert(insert(rest, l), a-1-l)]
        u += t
        s += v
    # Different component. Iterate through separate instances, even of equal size.
    for i, b in enumerate(rest):
        t, v, _ = previous[insert(rest[:i] + rest[i+1:], a+b-1)]
        u += b*t
        s += (2*b)*v
    z = 1
    for j, x in enumerate(p):
        z *= x * (p[:j].count(x)+1)
    return u, s, z


def next_layer(n, prev):
    if n == 1:
        return {(1,): (1, 1, 1)}
    layer = {}
    for t, (u, s, z) in prev.items():
        # At a singleton, every vertex of another component of allowed
        # color can be used and all contractions leave the same type t.
        layer[(1,)+t] = (u*(n-1), s*(2*n-2), z*(1+t.count(1)))
    for p in profiles(n):
        layer[p] = connected(p, prev)
    return layer


def verify(path):
    tables, types = parse(path)
    layer = {}
    checked = 0
    terms = 0
    extra = 0
    for n in range(1, 65):
        layer = next_layer(n, layer)
        u3, s3 = [0]*(n//2+1), [0]*(n//2+1)
        u4, s4 = [0]*((n+1)//3+1), [0]*((n+1)//3+1)
        for p, (bip, general, z) in layer.items():
            u, r = divmod(n*bip, z)
            s, t = divmod(n*general, z << (len(p)-1))
            require(r == t == 0, ("inexact scaling", p))
            if n <= 30:
                require(types.pop(p, None) == (u,s), ("cycle count", p))
                checked += 1
            d = sum(x//2 for x in p)
            e = sum(x//3 for x in p) + (1+sum(x%3 == 2 for x in p))//2
            u3[d] += u
            u4[e] += u
            s3[d] += s
            s4[e] += s
        for name, row, mult in (("A264614", u3, 1), ("A264615", s3, 2),
                                ("A264616", u4, 1), ("A264617", s4, 2)):
            require(sum(row) == factorial(n-1)*mult**(n-1), ("mass", name, n))
            require(tables[name][n] == row, ("row mismatch", name, n))
            terms += len(row)
            if n > archives[name][0]:
                extra += len(row)
        if n % 10 == 0:
            print(f"checked through {n}", flush=True)
    require(not types, "extraneous cycle data")
    print(f"PASS through n=64. {terms} distance entries ({extra} past prefixes), "
          f"{checked} pairs of cycle counts through n=30.")


if __name__ == "__main__":
    try:
        verify(Path(sys.argv[1] if len(sys.argv) > 1 else "certificates"))
    except ValueError as e:
        sys.exit(f"REJECT {e}")
