"""Offline checks of the Petersen graph certificates. Standard library + graph.cpp."""
import argparse
import ctypes as ct
import hashlib
import json
import os
import random
from collections import Counter
from dataclasses import dataclass
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT = HERE.parent / "cert"
SEED = 0xA57A2026
lib = ct.CDLL(os.environ["ASTRA_LIBRARY"])
inspect_gp = lib.inspect_gp
inspect_gp.argtypes = [ct.c_int, ct.c_int, ct.c_char_p, ct.c_size_t, ct.POINTER(ct.c_int)]
inspect_gp.restype = ct.c_int
Witness = ct.c_int * 7
STATUS = {0: "valid", 1: "improper", 2: "path", 4: "cycle", 6: "path+cycle"}


class Reject(ValueError):
    def __init__(self, test, detail):
        self.test = test
        super().__init__(f"{test} | {detail}")


def require(ok, test, detail):
    if not ok:
        raise Reject(test, detail)


def unique(pairs):
    d = {}
    for key, value in pairs:
        require(key not in d, "duplicate", key)
        d[key] = value
    return d


def graph(k, w):
    out = Witness()
    r = inspect_gp(len(w)//3, k, w, len(w), out)
    require(r in STATUS, "graph-input", (k, len(w), r))
    return r, tuple(out)


def describe(result):
    r, witness = result
    if not r:
        return STATUS[r]
    path = witness[:3 if r == 1 else 5]
    names = "-".join("uv"[x%2] + str(x//2) for x in path)
    a, b = witness[5:7]
    colours = (a, a) if r == 1 else (a, b, a, b)
    return f"{STATUS[r]} {names} {colours}"


def verify_graph(k, n, w):
    require(len(w) == 3*n, "size", (k, n, len(w)))
    res = graph(k, w)
    if res[0]:
        raise Reject(STATUS[res[0]], (k, n, describe(res)))


@dataclass
class Certificate:
    k: int
    a: int
    start: int
    words: dict[int, bytes]

    @property
    def bases(self):
        return range(self.start, self.start + self.a)

    @property
    def A(self):
        return self.words[self.a]

    def assemble(self, n):
        if n < self.start:
            return self.words[n]
        x, r = divmod(n - self.start, self.a)
        return self.words[self.start + r] + self.A*x


def first(k):
    return max(4, 2*k+1)


def parse(data, k):
    obj = json.loads(data, object_pairs_hook=unique)
    require(type(obj) is dict and set(obj) == {"k", "a", "N0", "W"}, "fields", k)
    require(all(type(obj[t]) is int for t in ("k", "a", "N0")), "integer", k)
    a, start, entries = obj["a"], obj["N0"], obj["W"]
    require(obj["k"] == k and k > 0, "k", (k, obj["k"]))
    require(a >= first(k) and start >= 8*k, "bounds", (k, a, start))
    require(type(entries) is dict and len(entries) == start+a-first(k), "count", k)
    words = {}
    for n in range(first(k), start+a):
        require(str(n) in entries, "index", (k, n))
        w = entries[str(n)]
        require(type(w) is list and len(w) == n, "length", (k, n))
        flat = bytearray()
        for i, t in enumerate(w):
            require(type(t) is list and len(t) == 3, "triple", (k, n, i))
            require(all(type(c) is int and 0 <= c <= 4 for c in t), "palette", (k, n, i, t))
            flat.extend(t)
        words[n] = bytes(flat)
    return Certificate(k, a, start, words)


def validate(data, k):
    cert = parse(data, k)
    for n, w in cert.words.items():
        verify_graph(k, n, w)
    residues = set()
    for b in cert.bases:
        residues.add(b % cert.a)
        for i in range(8*k):
            j = i % cert.a
            require(cert.words[b][3*i:3*i+3] == cert.A[3*j:3*j+3], "prefix", (k, b, i))
    require(residues == set(range(cert.a)), "residues", k)
    return cert


@cache
def walks(k):
    """Non-reversing walks on integer indices. Encode an edge by the byte
    offset of its colour relative to the start. No quotient graph is used."""
    paths = {2: [], 4: []}
    ends = []

    def grow(previous, vertex, labels):
        d = len(labels)
        if d in paths:
            paths[d].append(labels)
        if d == 4:
            ends.append((vertex[0], vertex[1] == start_layer))
            return
        i, layer = vertex
        jump = (1, k)[layer]
        choices = [((i, 1-layer), 3*i+1),
                   ((i-jump, layer), 3*(i-jump) + 2*layer),
                   ((i+jump, layer), 3*i + 2*layer)]
        for endpoint, colour_slot in choices:
            if endpoint != previous:
                grow(vertex, endpoint, labels + (colour_slot,))

    for start_layer in (0, 1):
        grow(None, (0, start_layer), ())
    for d, shapes in paths.items():
        require(len(shapes) == 6*2**(d-1), "walk-count", (k, d))
        require(all(abs(e//3) <= d*k for s in shapes for e in s), "radius", k)
    return paths[2], paths[4], ends


def lifted_status(k, w):
    """Visit both starting layers at every phase in the periodic lift."""
    twos, fours, _ = walks(k)
    m = len(w)
    for s in range(0, m, 3):
        for i, j in twos:
            if w[(s+i) % m] == w[(s+j) % m]:
                return "improper"
    for s in range(0, m, 3):
        for i, j, t, u in fours:
            if w[(s+i) % m] == w[(s+t) % m] and w[(s+j) % m] == w[(s+u) % m]:
                return "alternating"
    return "valid"


def seam_test(cert):
    """Compare actual cyclic windows at every left endpoint, including the last."""
    k, a = cert.k, cert.a
    pad = 3 * 8*k
    width = pad + 3
    count = both = 0
    for b in cert.bases:
        B = cert.words[b]
        for x in range(6):
            n = b+a*x
            word = cert.assemble(n)
            require(word == B + cert.A*x, "assembly", (k, b, x))
            ring = word + word[:pad]
            refB = B + B[:pad]
            refA = cert.A * (x + (8*k+a-1)//a)
            for i in range(n):
                if i < b:
                    expect = refB[3*i:3*i+width]
                    if x and i+8*k >= n:
                        both += 1
                else:
                    j = i-b
                    expect = refA[3*j:3*j+width]
                require(len(expect) == width and ring[3*i:3*i+width] == expect,
                        "window", (k, b, x, i))
                count += 1
    return count, both


def sample(cert, rng):
    k, a, t = cert.k, cert.a, cert.start
    # Also check a contiguous interval, so chance cannot miss a short residue.
    ns = set(range(first(k), 5001))
    small = rng.sample(range(first(k), t), 6)
    boundary = [h+rng.randrange(-2, 3) for h in (t, t+a, t+2*a, t+4*a)]
    large = (rng.sample(range(5001, 50001), 8)
             + rng.sample(range(100000, 300001), 3)
             + [rng.randint(1000000, 2000000)])
    ns.update(small + boundary + large)
    print(f"  sample k={k} small={small} boundary={boundary} large={large}", flush=True)
    for n in sorted(ns):
        verify_graph(k, n, cert.assemble(n))
    return len(ns), sum(ns), max(ns)


def mixed_blocks(cert):
    """Stress the broader intuition of README line 20, beyond Lemma 3."""
    trials = 0
    for b in cert.bases:
        for d in cert.bases:
            for x in (0, 1, 3, 4):
                verify_graph(cert.k, b+cert.a*x+d,
                             cert.words[b] + cert.A*x + cert.words[d])
                trials += 1
    return trials


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--cert-dir", type=Path, default=CERT)
    p.add_argument("--seed", type=int, default=SEED)
    args = p.parse_args()
    print(f"seed={args.seed}, fixed interval from 2k+1 to 5000 for 16..30")
    rng = random.Random(args.seed)
    total = Counter()
    biggest = 0
    for k in range(1, 31):
        data = (args.cert_dir / f"cert_k{k}.json").read_bytes()
        cert = validate(data, k)
        for n, w in cert.words.items():
            require(lifted_status(k, w) == "valid", "lift", (k, n))
        entries = len(cert.words)
        size = sum(cert.words)
        print(f"k={k} a={cert.a} N0={cert.start} W={first(k)}..{max(cert.words)} "
              f"words={entries} letters={size} prefixes={len(cert.bases)} "
              f"sha256={hashlib.sha256(data).hexdigest()}")
        total.update(all_words=entries, all_letters=size)
        if 16 <= k <= 30:
            require(cert.a == 2*k+1 and cert.start == 5*cert.a, "claimed-parameters", k)
            windows, both = seam_test(cert)
            mixed = mixed_blocks(cert)
            graphs, n_sum, largest = sample(cert, rng)
            biggest = max(biggest, largest)
            total.update(words=entries, letters=size, prefixes=len(cert.bases),
                         windows=windows, both_seams=both, mixed=mixed, sample_graphs=graphs,
                         sample_edges=3*n_sum, sample_centres_and_pairs=6*n_sum)
    print("PASS", dict(total), "max_n", biggest)


if __name__ == "__main__":
    main()
