"""Run after compiling ./check_lower. Use ./scope python3 mutate.py."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sys import executable


def rejects(name, command, expected):
    r = run(command, capture_output=True, text=True)
    if r.returncode != 1 or expected not in r.stderr:
        raise RuntimeError(f"{name}: unexpected result {r.returncode}\n{r.stderr}")
    print("rejected", name)


with TemporaryDirectory(dir=".") as d:
    bad = Path(d)/"changed.txt"
    tiles = Path("cert/tiles.txt").read_text().splitlines(keepends=True)
    bad.write_text("99 99 " + tiles[0].split(maxsplit=2)[2] + "".join(tiles[1:]))
    rejects("altered cell", [executable, "check_tiles.py", bad], "wrong shape")
    bad.write_text(tiles[1]+"".join(tiles[1:]))
    rejects("overlap of legal copies", [executable, "check_tiles.py", bad],
            "coverage mismatch")
    gallery = Path("cert/all.txt").read_text().splitlines(keepends=True)
    bad.write_text("".join(gallery[:135]+gallery[:135]+gallery[270:]))
    rejects("duplicate tiling", [executable, "check_tiles.py", "cert/tiles.txt", bad],
            "repeated tiling")

    rows = Path("cert/frontiers.txt").read_text().splitlines(keepends=True)
    def reject_row(label, changed):
        bad.write_text("".join(changed))
        rejects(label, ["./check_lower",bad], "transcript mismatch")
    reject_row("omitted board", rows[1:])
    for i, field in [(2,"tiling count"), (3,"profile count"), (-1,"digest")]:
        j=next(k for k,row in enumerate(rows) if len(row.split())>6)
        fields=rows[j].split()
        fields[i]=("1" if fields[i][0]=="0" else "0")+fields[i][1:]
        reject_row("altered "+field, rows[:j]+[" ".join(fields)+"\n"]+rows[j+1:])

    second = Path("cert/cross.txt").read_text().splitlines(keepends=True)
    bad.write_text(second[0]+"".join(second[:-1]))
    rejects("replaced cross-check board", [executable,"check_index.py",bad],
            "wrong parameters in second computation")
