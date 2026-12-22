"""Optional: look up the counts for n = 3 to 12 in the public catalogues.

Written by the AI session that built this page. It needs files that are not
included here. Put these into one folder, with their original names:

  from https://zenodo.org/records/1245517
      LamanGraphs3-10.zip, Realizations3-10.zip, LamanGraphs12.zip (311 MB),
      Realizations12.zip
  from https://zenodo.org/records/21488870
      RealizationNumbersPlaneCollectionV14.zip, ...V16, V18, V20, V22, V24.zip

The SHA-256 checksums are in PRIOR_WORK.md. Files that are missing are skipped.
Usage: python3 check_catalogue.py FOLDER       (standard library only)

For each n the program reads one graph on 2n vertices, finds n moving vertices
that form a cycle and have one neighbour each, all different, among the other n,
and checks that those other n carry the expected base graph. For n up to 6 the
base is built up from an edge by adding vertices of degree two, which gives
2^(n-2) placements. For larger n it is the graph listed for n vertices in Table 8
of Grasegger, Koutschan and Tsigaridas (arXiv:1710.08237). Its number is taken
from that table. The published counts themselves are not recomputed.
"""
import re
import sys
import zipfile
from itertools import combinations
from pathlib import Path

SMALL = {3: 4, 4: 380, 5: 100585, 6: 43595363}     # position in the graph list
# n: line in the file, code and number of the base in Table 8, vertex map
LARGE = {
    7: (526810, 1269995, 56, (0, 1, 2, 3, 5, 4, 6)),
    8: (2951470, 170989214, 136, (0, 1, 2, 3, 5, 4, 6, 7)),
    9: (159135, 11177989553, 344, (0, 1, 3, 5, 2, 4, 6, 7, 8)),
    10: (644, 4778440734593, 880, (0, 1, 3, 2, 4, 5, 6, 7, 8, 9)),
    11: (18, 18120782205838348, 2288, (0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10)),
    12: (21, 252590061719913632, 6180, (0, 1, 2, 3, 5, 4, 8, 9, 10, 11, 7, 6)),
}


def edges(code, N):
    """Upper triangle row by row, most significant bit first."""
    pairs = list(combinations(range(N), 2))
    assert code < 1 << len(pairs)
    return {e for k, e in enumerate(reversed(pairs)) if code >> k & 1}


def is_cycle(E, V):
    if len(E) != len(V) or any(sum(v in e for e in E) != 2 for v in V):
        return False
    seen = {min(V)}
    while True:
        more = {v for e in E if seen & set(e) for v in e} - seen
        if not more:
            return seen == set(V)
        seen |= more


def splits(E, N):
    """All choices of the moving vertices, with the edges among the pins."""
    for M in combinations(range(N), N // 2):
        M = set(M)
        cross = [e for e in E if len(M & set(e)) == 1]
        if len(cross) == N // 2 and len({v for e in cross for v in e}) == N \
                and is_cycle([e for e in E if M >= set(e)], M):
            yield {e for e in E if not M & set(e)}, set(range(N)) - M


def two_step(E, V):
    """True if deleting vertices of degree two leads to a single edge."""
    E, V = set(E), set(V)
    while len(V) > 2:
        v = next((v for v in V if sum(v in e for e in E) == 2), None)
        if v is None:
            return False
        V.remove(v)
        E = {e for e in E if v not in e}
    return len(E) == 1


def member(folder, archive, name):
    path = Path(folder) / archive
    if not path.exists():
        return None
    z = zipfile.ZipFile(path)
    return z.open(next(m for m in z.namelist() if m.endswith(name)))


def nth_number(f, k):
    """The k-th entry of a comma-separated list, reading in blocks."""
    tail, seen = b"", 0
    while block := f.read(1 << 24):
        parts = (tail + block).split(b",")
        tail = parts.pop()
        if seen + len(parts) >= k:
            return int(re.search(rb"\d+", parts[k - seen - 1])[0])
        seen += len(parts)
    return int(re.search(rb"\d+", tail)[0]) if seen + 1 == k else None


def main(folder):
    done = 0
    for n, pos in SMALL.items():
        s = "3-10" if n < 6 else "12"
        g = member(folder, f"LamanGraphs{s}.zip", f"LamanGraphs{2 * n}.txt")
        c = member(folder, f"Realizations{s}.zip", f"Realizations{2 * n}.txt")
        if g is None or c is None:
            print(f"n = {n}: SKIPPED, file missing")
            continue
        E, total = edges(nth_number(g, pos), 2 * n), nth_number(c, pos)
        assert len(E) == 4 * n - 3 and any(two_step(*x) for x in splits(E, 2 * n))
        done += report(n, total, 2 ** (n - 2))
    for n, (line, code, base, image) in LARGE.items():
        name = f"RealizationNumbersPlaneCollectionV{2 * n}"
        f = member(folder, name + ".zip", name + ".txt")
        if f is None:
            print(f"n = {n}: SKIPPED, file missing")
            continue
        row = next(x for k, x in enumerate(f, 1) if k == line)
        graph, total = map(int, re.findall(rb"\d+", row))
        E = edges(graph, 2 * n)
        # In these six records the moving vertices come first.
        rim = [e for e in E if e[1] < n]
        cross = [e for e in E if e[0] < n <= e[1]]
        assert is_cycle(rim, set(range(n)))
        assert len(cross) == n and len({v for e in cross for v in e}) == 2 * n
        pins = {tuple(sorted((image[u - n], image[v - n]))) for u, v in E if u >= n}
        assert pins == edges(code, n)
        done += report(n, total, base)
    print(done, "of 10 cases checked")


def report(n, total, base):
    assert total == base * (2 ** (n + 1) - 4)
    print(f"n = {n}: {total} / {base} = {total // base}")
    return 1


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Usage: python3 check_catalogue.py FOLDER   (without -O)")
    main(sys.argv[1])
