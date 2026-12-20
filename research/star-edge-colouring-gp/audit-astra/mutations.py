"""Negative and positive controls. The original files are read only."""
import json
from collections import Counter
from itertools import product
from referee import (CERT, Reject, STATUS, describe, graph, lifted_status,
                     parse, require, validate, walks)


def negative(data, expected, test):
    try:
        validate(data, 16)
    except Reject as e:
        require(e.test == expected, "wrong diagnostic", (test, expected, str(e)))
        print(f"REJECT {test} -> {e}")
        return
    raise RuntimeError(f"false acceptance of {test}")


def controls():
    raw = (CERT / "cert_k16.json").read_bytes()
    cert = validate(raw, 16)
    negative(b'{"a":33,' + raw[1:], "duplicate", "duplicate JSON key")
    for name, value, rule in (("k", 17, "k"), ("N0", 127, "bounds"),
                              ("a", 32, "bounds"), ("a", 33.0, "integer")):
        obj = json.loads(raw)
        obj[name] = value
        negative(json.dumps(obj), rule, f"{name}={value}")
    for n in (33, 164, 165, 197):
        obj = json.loads(raw)
        del obj["W"][str(n)]
        negative(json.dumps(obj), "count", f"remove W{n}")
    obj = json.loads(raw)
    obj["W"]["0197"] = obj["W"].pop("197")
    negative(json.dumps(obj), "index", "noncanonical key")
    obj = json.loads(raw)
    obj["W"]["197"].pop()
    negative(json.dumps(obj), "length", "short W197")
    obj = json.loads(raw)
    obj["W"]["33"][0].append(2)
    negative(json.dumps(obj), "triple", "long letter")
    for c in (-1, 5, True, 0.0):
        obj = json.loads(raw)
        obj["W"]["34"][0][0] = c
        negative(json.dumps(obj), "palette", f"colour {c!r}")

    # Invalid but still proper colourings must reach the star test.
    obj = json.loads(raw)
    obj["W"]["166"][128][0] = 0
    negative(json.dumps(obj), "path", "R128 just after required prefix")
    obj = json.loads(raw)
    for i, colour in zip((4, 20, 36, 52), (4, 0, 4, 0)):
        obj["W"]["64"][i][2] = colour
    negative(json.dumps(obj), "cycle", "inner C4 only")
    obj = json.loads(raw)
    obj["W"]["33"][0][0] = obj["W"]["33"][-1][0]
    negative(json.dumps(obj), "improper", "equal rim edges across zero")

    for b, i, slot, colour, expected in [(167, 30, 0, 0, 2), (171, 1, 1, 4, 1),
                                          (178, 127, 0, 1, 0)]:
        obj = json.loads(raw)
        obj["W"][str(b)][i][slot] = colour
        data = json.dumps(obj)
        negative(data, "prefix", f"W{b}[{i}][{slot}]={colour}")
        B = parse(data, 16).words[b]
        require(graph(16, B)[0] == 0 and lifted_status(16, B) == "valid", "standalone", b)
        for order, w in (("BA", B + cert.A), ("AB", cert.A + B)):
            z = graph(16, w)
            require(z[0] == expected, "bad seam control", (b, order, describe(z)))
            require(lifted_status(16, w) == {0:"valid", 1:"improper", 2:"alternating"}[expected],
                    "bad lift control", (b, order))
            print(f"  bypass prefix W{b} {order} n={len(w)//3} -> {describe(z)}")
    obj = json.loads(raw)
    for w in obj["W"].values():
        for t in w:
            t[:] = [(c+2)%5 for c in t]
    validate(json.dumps(obj), 16)
    print("ACCEPT simultaneous permutation of the palette")


def predictions(k, w):
    """Predict which individual replacements violate properness or alternation
    by solving equality constraints on integer walks, independently of graph.cpp.
    The starting word has already passed. Bits index possible new colours."""
    m = len(w)
    clash = [0]*m
    path, cycle = [0]*m, [0]*m
    twos, fours, ends = walks(k)
    shapes = [(e, cycle if same and dx % (m//3) == 0 else path)
              for e, (dx, same) in zip(fours, ends, strict=True)]
    for s in range(0, m, 3):
        for x, y in twos:
            i, j = (s+x)%m, (s+y)%m
            clash[i] |= 1 << w[j]
            clash[j] |= 1 << w[i]
        for (x, y, z, t), abab in shapes:
            i, j, h, l = (s+x)%m, (s+y)%m, (s+z)%m, (s+t)%m
            # A proper bicoloured path or cycle needs four different edges.
            # Non-reversing walks in a simple graph can only repeat edge 1
            # as edge 4 (a triangle return). That cannot be such a witness.
            if i == l:
                continue
            if w[i] == w[h]:
                abab[j] |= 1 << w[l]
                abab[l] |= 1 << w[j]
            if w[j] == w[l]:
                abab[i] |= 1 << w[h]
                abab[h] |= 1 << w[i]
    return clash, path, cycle


def sweep(cert):
    """Change every byte to each of the other four colours. The unchanged
    words, schema and lengths have already passed. Recheck affected clauses."""
    k, a = cert.k, cert.a
    counts = Counter()
    for n, w in cert.words.items():
        clash, path, cycle = predictions(k, w)
        buf = bytearray(w)
        for i, old in enumerate(w):
            for c in range(5):
                if old == c:
                    continue
                buf[i] = c
                mutated = bytes(buf)
                outcome, detail = graph(k, mutated)
                bit = 1 << c
                expected = (2 if path[i] & bit else 0) | (4 if cycle[i] & bit else 0)
                if clash[i] & bit:
                    expected = 1
                if outcome != expected:
                    raise RuntimeError((k, n, i, c, expected, describe((outcome, detail))))
                if outcome:
                    counts[STATUS[outcome]] += 1
                    continue
                # Prefix condition checked separately. Replacing a byte of
                # W_a also changes the reference for every B.
                A = mutated if n == a else cert.A
                ref = (A * ((8*k + a - 1)//a))[:24*k]
                affected = cert.bases if n == a else [n] if n in cert.bases else []
                failed = any((mutated if n == b else cert.words[b])[:24*k] != ref
                             for b in affected)
                counts["prefix" if failed else "valid"] += 1
            buf[i] = old
    require(sum(counts.values()) == 12*sum(cert.words), "missed mutation", k)
    return counts


def exception():
    # In any proper colouring the three outer triangle edges have distinct
    # colours. Fix them by colour symmetry. Try all 5^6 remaining assignments.
    histogram = Counter()
    for rest in product(range(5), repeat=6):
        w = bytes((0, *rest[0:2], 1, *rest[2:4], 2, *rest[4:6]))
        code, _ = graph(1, w)
        require((code == 0) == (lifted_status(1, w) == "valid"), "prism disagreement", w)
        histogram[STATUS[code]] += 1
    require(not histogram["valid"] and sum(histogram.values()) == 5**6, "GP(3,1)", histogram)
    print("GP(3,1) after fixing outer triangle to 0,1,2", dict(histogram), "valid=0")


def main():
    controls()
    exception()
    total = Counter()
    for k in range(16, 31):
        counts = sweep(validate((CERT / f"cert_k{k}.json").read_bytes(), k))
        print(f"k={k} single changes={sum(counts.values())}", dict(counts))
        total.update(counts)
    print(f"PASS single changes={sum(total.values())}", dict(total), "graph/lift disagreements=0")


if __name__ == "__main__":
    main()
