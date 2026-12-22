"""Damage the witness files and the counts, and confirm that the checks reject them."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import tempfile

from count import DIFFERENT, count, is_table_2
from verify import HERE, verify


def accepted(n, r, bound, lines):
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, f"witnesses-{n}-{r}.txt").write_text("".join(lines))
        try:
            with redirect_stdout(StringIO()):
                verify(n, r, bound, folder)
        except ValueError as reason:
            return str(reason)
    return True


def change(line, position, function):
    values = [int(t) for t in line.split()]
    values[position] = function(values[position])
    return " ".join(map(str, values)) + "\n"


for n, r, bound in ((8, 2, 2060), (9, 3, 11862)):
    good = (HERE / f"witnesses-{n}-{r}.txt").read_text().splitlines(keepends=True)
    if accepted(n, r, bound, good) is not True:
        raise RuntimeError("rejected the published file")
    middle = len(good) // 2
    damaged = {
        "a line is missing": good[:-1],
        "a line is repeated in place of another": good[:-1] + good[:1],
        "a line is repeated at the end": good + good[:1],
        "a coordinate has the wrong sign": [change(good[0], 1, lambda t: -t)] + good[1:],
        "a coordinate is zero": good[:middle] + [change(good[middle], 3, lambda t: 0)] + good[middle+1:],
        "a bounding entry has the wrong sign": good[:-1] + [change(good[-1], n, lambda t: -t)],
        "a line belongs to another split": good[:middle] + [change(good[middle], 0, lambda t: 2**n - 1 - t)] + good[middle+1:],
        "a coordinate is missing": [good[0].rsplit(" ", 1)[0] + "\n"] + good[1:],
    }
    for name, lines in damaged.items():
        reason = accepted(n, r, bound, lines)
        if reason is True:
            raise RuntimeError(f"accepted a damaged file: {name}")
        print(f"({n},{r}) rejected, {name}: {reason}")

table = {(n, r): count(n, r) for n in range(2, 11) for r in range(1, 6)} | DIFFERENT
if not is_table_2(table):
    raise RuntimeError("table not recognized")
for cell in table:
    if is_table_2(table | {cell: table[cell] + 1}):
        raise RuntimeError(f"accepted a changed table entry {cell}")
print("Rejected each of the 45 table entries when changed by one.")
