"""Produce optional small-word certificates via decomposition at maxima."""
import gzip
import sys
from itertools import product
from pathlib import Path


def split_at_max(word, m):
    """Return the block formula's output and the recursive yes/no criterion.

    Split at every single maximum, so an empty gap simply does nothing.
    All letters and words here are ASCII digits and strings.
    """
    if not word:
        return "", True
    top = max(word)
    parts = word.split(top)
    pieces = []
    last_max = None
    ok = True
    for i, gap in enumerate(parts):
        if i > m:
            pieces.append(top)
        if gap:
            out, within = split_at_max(gap, m)
            pieces.append(out)
            if i > m or not within or (last_max is not None and last_max > min(gap)):
                ok = False
            last_max = max(gap)
    pieces.append(top * min(m, len(parts) - 1))
    return "".join(pieces), ok


def generate(folder):
    folder.mkdir(parents=True, exist_ok=True)
    rows = bytearray()
    counts = ["n\tm\twords\tsortable"]
    for n in range(8):
        total = 0
        tally = [0] * (n + 1)
        for seq in product("1234567"[:n], repeat=n):
            if n and len(set(seq)) != int(max(seq)):
                continue
            word = "".join(seq)
            total += 1
            answers, outputs = "", []
            for m in range(1, n + 2):
                out, ok = split_at_max(word, m)
                answers += "1" if ok else "0"
                outputs.append(out or "-")
                tally[m - 1] += int(ok)
            rows.extend(("\t".join([word or "-", answers, *outputs]) + "\n").encode("ascii"))
        for m, count in enumerate(tally, 1):
            counts.append(f"{n}\t{m}\t{total}\t{count}")
    (folder / "passes.tsv.gz").write_bytes(gzip.compress(bytes(rows), mtime=0))
    (folder / "counts.tsv").write_text("\n".join(counts) + "\n", encoding="ascii")


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
