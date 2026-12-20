"""Run at project root. Compare the Lean numerical input to openings.txt."""
import ast
from pathlib import Path
source = Path("lean/Sieve.lean").read_text()
data = source.split("def claims : List Row := ", 1)[1].split("theorem checkedMex", 1)[0]
rows = []
for line in Path("openings.txt").read_text().splitlines()[65:]:
    n, a, *options = map(int, line.split())
    rows.append((n, a, options))
if [n for n, _, _ in rows] != list(range(66, 77)) or ast.literal_eval(data) != rows:
    raise ValueError("mismatch with Lean claims")
print("OK Lean claims match openings.txt")
