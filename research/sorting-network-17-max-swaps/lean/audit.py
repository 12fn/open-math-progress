"""Check the concrete Lean constants against both source and certificate files."""
import ast
import json
from pathlib import Path

root = Path(__file__).resolve().parent.parent
s = (root / "lean/Data17.lean").read_text()
gates = ast.literal_eval(s.split("def sorter : List Gate := ")[1].split("\n\n")[0])
if [list(pair) for pair in gates] != json.loads((root / "sources/Sort_LS_17_71_12.json").read_text())["nw"]:
    raise ValueError("Lean sorter differs from paper's witness file")
witness = s.split("def witness : Input := fun i => (")[1].split(" : List Wire")[0]
if ast.literal_eval(witness) != list(map(int,(root/"cert/witness.txt").read_text().split())):
    raise ValueError("Lean witness differs")

# Parse the generated expressions using a restricted integer grammar.
def plane(expr):
    if isinstance(expr, ast.Constant) and type(expr.value) is int:
        return expr.value
    if isinstance(expr, ast.BinOp):
        if isinstance(expr.op, ast.BitOr):
            return plane(expr.left) | plane(expr.right)
        if isinstance(expr.op, ast.LShift):
            return plane(expr.left) << plane(expr.right)
    raise ValueError("unrecognized constant")

out = bytearray(131072)
for b in range(8):
    expr = s.split(f"def plane{b} : Nat :=\n")[1].split("\n\n")[0].strip()
    mask = plane(ast.parse(expr.replace("|||","|").replace("<<<","<<"), mode="eval").body)
    for j, byte in enumerate(mask.to_bytes(len(out)//8, "little")):
        for k in range(8):
            out[8*j+k] |= ((byte >> k) & 1) << b
if out != (root / "cert/potential.bin").read_bytes():
    raise ValueError("Lean bit planes differ from labels")
if "def labels := [plane0, plane1, plane2, plane3, plane4, plane5, plane6, plane7]" not in s.splitlines():
    raise ValueError("plane order")
print("OK: Lean gates, witness and bit planes match")
