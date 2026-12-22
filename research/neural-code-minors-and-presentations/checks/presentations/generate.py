"""Emit explicit truth tables. Each bit represents one neuron."""
import json
from itertools import product


def rows():
    for n in range(2, 6):
        words = range(1 << n)
        for labels in product(range(3), repeat=n):
            # Labels 0,1,2 denote outside B, in B-A, in A.
            if 1 not in labels or 2 not in labels:
                continue
            a = sum(1 << i for i, label in enumerate(labels) if label == 2)
            b = sum(1 << i for i, label in enumerate(labels) if label)
            j = 1 << labels.index(1)
            f = [3 if x & b == b else 1 if x & a == a else 0 for x in words]
            h = [x if x & a == a else x & ~j for x in words]
            yield [n, a, b, f, h]


if __name__ == "__main__":
    print("[", ",\n".join(map(json.dumps, rows())), "]", sep="\n")
