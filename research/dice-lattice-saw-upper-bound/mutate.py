#!/usr/bin/env python3
"""Submit whole altered certificates to the independent verifier, in memory."""
from check import verify

def test(path, p):
    with open(path, encoding="ascii") as source:
        lines = source.readlines()
    n = verify(lines, p)
    print(path, "intact", n, "PASS")
    def reject(row, field, replacement, reason):
        data = lines.copy()
        old = data[row-1].split()
        old[field] = str(replacement)
        data[row-1] = ' '.join(old)+'\n'
        try:
            verify(data, p)
        except ValueError as exc:
            if reason not in str(exc):
                raise
            print("  rejected", str(exc))
            return
        raise RuntimeError("corruption accepted")
    reject(1, 0, "0xc", "initial memory")
    reject(1, 1, 1, "row 1 weight")
    reject(1, 2, 0, "missing child")
    # Send the first straight step to a state reached by turning left.
    reject(1, 2, lines[0].split()[4], "invents an obstacle")
    reject(n, 1, 0, "invariant")
    # Preserve all formats and positive weights. Make an additional memory
    # claim in the child of the very first move.
    k = int(lines[0].split()[2])
    reject(k, 0, hex(int(lines[k-1].split()[0],16) | 1), "invents an obstacle")

if __name__ == "__main__":
    test("small.cert", 2799798)
    test("large.cert", 2794375)
