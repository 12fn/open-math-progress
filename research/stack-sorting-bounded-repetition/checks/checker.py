"""Standalone replay. No dependencies on the generator, proof or scout files."""
import gzip
import sys
from itertools import combinations
from pathlib import Path


class Rejection(ValueError):
    pass


def packed(n):
    """Append an old rank or insert a new rank, shifting larger ranks up."""
    if n == 0:
        yield ()
        return
    for p in packed(n - 1):
        k = max(p, default=0)
        for t in range(1, k + 1):
            yield p + (t,)
        for t in range(1, k + 2):
            yield tuple(v + int(v >= t) for v in p) + (t,)


def run(w, m):
    """Definition 2.1, top on the left. Reinspect the input after each pop."""
    output, stack = [], []
    for x in w:
        while stack:
            y = stack[0]
            if y > x:
                break
            if y == x:
                size = 0
                for value in stack:
                    if value != y:
                        break
                    size += 1
                if size < m:
                    break
                if size != m:
                    raise Rejection("illegal stack")
            output.append(stack.pop(0))
        stack.insert(0, x)
    return output + stack


def avoids(w, m):
    # combinations picks increasing positions, including across gaps.
    for a, c, b in combinations(w, 3):
        if b < a < c:
            return False
    for seq in combinations(w, m + 2):
        if seq[-1] < seq[0] and len(set(seq[:-1])) == 1:
            return False
    return True


def encode(seq):
    return "".join(map(str, seq)) or "-"


def check(folder):
    cases = 0
    with gzip.open(folder / "passes.tsv.gz", "rb") as data, (folder / "counts.tsv").open("rb") as table:
        if table.readline() != b"n\tm\twords\tsortable\n":
            raise Rejection("header")
        for n in range(8):
            words = sorted(packed(n))
            if len(set(words)) != len(words):
                raise Rejection("duplicate generated word")
            counts = [0] * (n + 1)
            for w in words:
                line = data.readline()
                if not line.endswith(b"\n"):
                    raise Rejection("missing or incomplete line")
                fields = line[:-1].decode("ascii").split("\t")
                if len(fields) != n + 3 or fields[0] != encode(w):
                    raise Rejection(f"word or row shape at {w}")
                if len(fields[1]) != n + 1:
                    raise Rejection(f"bit string length at {w}")
                for m in range(1, n + 2):
                    output = run(w, m)
                    if fields[m + 1] != encode(output):
                        raise Rejection(f"pass output at {w}, m={m}")
                    if sorted(output) != sorted(w):
                        raise Rejection(f"multiplicity at {w}, m={m}")
                    ok = all(u <= v for u, v in zip(output, output[1:]))
                    if avoids(w, m) != ok:
                        raise Rejection(f"theorem mismatch at {w}, m={m}")
                    if fields[1][m - 1] != str(int(ok)):
                        raise Rejection(f"decision at {w}, m={m}")
                    cases += 1
                    counts[m - 1] += int(ok)
            for m, c in enumerate(counts, 1):
                expected = f"{n}\t{m}\t{len(words)}\t{c}\n".encode("ascii")
                if table.readline() != expected:
                    raise Rejection(f"count at n={n}, m={m}")
        if data.read(1) or table.read(1):
            raise Rejection("extra data")
    return cases


if __name__ == "__main__":
    try:
        total = check(Path(sys.argv[1]))
    except (OSError, EOFError, ValueError) as error:
        sys.exit("REJECT " + str(error))
    print(f"ACCEPT {total} word/capacity pairs")
