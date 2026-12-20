"""Optional regenerator of the numerical witness, not part of the Lean checker.
Run from the task root with PYTHONPATH=. python3 lean/table.py.
"""
import inventory as inv
from math import factorial
from pathlib import Path

parts = inv.partitions
tab = inv.networks()
lines = ['import Mathlib.Data.Nat.Basic', '', 'namespace LevelSeven', '',
         '-- Indexed by h, then counts of 8-, 4-, 2- and 1-cycles.',
         'def witness : Nat → List (List (List (List Nat)))']
for h in range(8):
    data = {}
    for a in parts(h):
        for (b, _), c in tab[a].items():
            data[b] = data.get(b, 0) + c * inv.z(b) * factorial(h) / inv.z(a)
    def slice_at(b, order):
        if order == 0:
            return inv.natural(data.get(b, 0))
        return [slice_at((order,)*i + b, order//2)
                for i in range(1+(14-2*h-sum(b))//order)]
    lines.append(f'  | {h} => ' + str(slice_at((), 8)).replace('], [', '],\n    ['))
lines.append('  | _ => []\n\nend LevelSeven\n')
Path('lean/Table.lean').write_text('\n'.join(lines))
