"""Render literal Lean lists from the independent boundary files."""
from pathlib import Path
import sys

def lean_text():
    out = ["import Piles", "", "namespace Piles", "",
           "set_option maxRecDepth 100000", "set_option maxHeartbeats 8000000", ""]
    for n, length in [(24,376),(26,442)]:
        header, *moves = map(int, (Path(__file__).resolve().parents[1] / f"certs/{n}.txt").read_text().split())
        if header != n:
            raise ValueError("wrong certificate header")
        out.append(f"def moves{n} : List Nat := [")
        for i in range(0,len(moves),20):
            out.append("  " + ", ".join(map(str, moves[i:i+20])) + ("," if i+20 < len(moves) else "]"))
        out.extend(["", f"theorem optimal{n} : Optimal {n} {length} := by",
                    f"  apply sufficient {n} {length} moves{n}",
                    "  · decide +kernel", "  · decide +kernel", "  · decide +kernel",
                    "", f"#print axioms optimal{n}", ""])
    out.append("end Piles")
    return "\n".join(out)+"\n"

if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        if lean_text() != Path(__file__).with_name("Cases.lean").read_text():
            sys.exit("Lean data and certificates differ")
        print("Lean file matches both certificates")
    else:
        print(lean_text(),end="")
