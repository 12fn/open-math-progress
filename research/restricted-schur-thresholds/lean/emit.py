from pathlib import Path
import json
def conv(x):
    b,*xs=x
    if b==2:
        return f'(.fork {xs[0]}\n{conv(xs[1])}\n{conv(xs[2])})'
    c=['false','true'][b]
    if isinstance(xs[-1],list):
        return f'(.force {c} {xs[:-1]}\n{conv(xs[-1])})'
    return f'(.leaf {c} {xs})'
base=Path(__file__).resolve().parent
for f in sorted((base.parent/'cert').glob('*-*.json')):
    l,k=f.stem.split('-')
    tag=l+k
    (base/f'Case{tag}.lean').write_text(f'''import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def witness : Tree :=
{conv(json.loads(f.read_text()))}

theorem case{tag} : Forces false {k} {l} (N {k} {l}) :=
  certified witness (by decide +kernel)
#print axioms case{tag}
end Schur
''')

# Corrupt a genuine conflict by changing the colour at one leaf.
bad = json.loads((base.parent / 'cert/3-3.json').read_text())
leaf = bad
while isinstance(leaf[-1], list):
    leaf = leaf[-1]
leaf[0] ^= 1
(base / 'Negative.lean').write_text(f'''import Checker
namespace Schur
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
private def damaged : Tree :=
{conv(bad)}

theorem rejects : verify 3 3 (N 3 3) damaged 2 0 = false := by decide +kernel
#print axioms rejects
end Schur
''')
