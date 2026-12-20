"""Transcribe the network and lower witness, transpose labels to bit planes."""
from pathlib import Path
import json
root = Path(__file__).resolve().parent.parent
network = json.loads((root / 'sources/Sort_LS_17_71_12.json').read_text())["nw"]
witness = (root / "cert/witness.txt").read_text().split()
labels = (root / "cert/potential.bin").read_bytes()
assert len(labels) == 131072
out = ['import Checker', '', 'namespace Sort17', '',
       'def sorter : List Gate := [']
out.extend('  ' + ', '.join(f'({a},{b})' for a,b in network[i:i+6]) +
           (',' if i+6 < len(network) else ']') for i in range(0,len(network),6))
out += ['', 'def witness : Input := fun i => (['+', '.join(witness)+'] : List Wire)[i.val]!', '']

def literal(x, length):
    if x == 0:
        return '0'
    if length <= 2048:
        return hex(x)
    n = length//2
    return '(' + literal(x & ((1<<n)-1),n) + ' |||\n  (' + literal(x>>n,n) + ' <<< '+str(n)+'))'

for b in range(8):
    plane = int(''.join(str((x>>b)&1) for x in labels[::-1]),2)
    out += [f'def plane{b} : Nat :=', '  '+literal(plane,len(labels)), '']
out += ['def labels := ['+', '.join('plane'+str(i) for i in range(8))+']', '', 'end Sort17', '']
(root / 'lean/Data17.lean').write_text('\n'.join(out))
