"""Compare the text certificates, displayed data and the byte literals used by Lean."""
from pathlib import Path
import re


def check(orbit, words):
    def pack(ns):
        return int.from_bytes(bytes(ns), "little")

    prose = Path("proof.md").read_text()
    for s in (orbit, words):
        if "```text\n"+s+"```" not in prose:
            raise ValueError("proof data mismatch")
    table = [list(map(int, line.split())) for line in orbit.splitlines()]
    encoded = [pack(column) for column in zip(*table, strict=True)]
    source = Path("lean/Certificate.lean").read_text()
    actual = [int(re.search("def "+key+r" := entry (0x[0-9a-f]+)", source)[1],16)
              for key in ("x","a","b")]
    if actual != encoded:
        raise ValueError("orbit literal mismatch")
    errors = [pack(map(int, line.split()[1:])) for line in words.splitlines()]
    flag = Path("lean/Flag.lean").read_text()
    if errors != [int(s,16) for s in re.findall(r"certify _ _ _ (0x[0-9a-f]+)",flag)]:
        raise ValueError("word literal mismatch")


if __name__ == "__main__":
    o = Path("orbits.txt").read_text()
    w = Path("words.txt").read_text()
    check(o, w)
    for x,y in [(o.replace("2 63 29","2 62 29"), w), (o,w.replace("90 98","88 98"))]:
        try:
            check(x,y)
        except ValueError:
            continue
        raise RuntimeError("changed data accepted")
    print("PASS proof, text files, Lean literals and two negative controls")
