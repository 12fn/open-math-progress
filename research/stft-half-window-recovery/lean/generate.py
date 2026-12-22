"""Generate data only. Lean checks all identities from scratch."""
from pathlib import Path
from fractions import Fraction
from math import lcm
import json
base = Path(__file__).resolve().parent
data = json.loads((base.parent / 'checks' / 'certificate.json').read_text())
x = data['x']
it = iter(data['upper'])
I = range(16)
h = [[0]*16 for i in I]
for i in I:
    for j in range(i,16):
        h[i][j] = h[j][i] = next(it)
a = [[Fraction(100000*x[i]*x[j]+h[i][j]-500*(i==j)) for j in I] for i in I]
cols, weights = [], []
for k in I:
    v = [row[k]/a[k][k] for row in a]
    m = lcm(*(t.denominator for t in v))
    cols.append([int(m*t) for t in v])
    weights.append(a[k][k]/m**2)
    a = [[a[i][j]-v[i]*v[j]*a[k][k] for j in I] for i in I]
c = lcm(*(t.denominator for t in weights))
def vec(v):
    return '!['+', '.join(map(str,v))+']'
def mat(a):
    return '!['+',\n  '.join(map(vec,a))+']'
(base/'Data.lean').write_text(f"""import Mathlib.Data.Fin.VecNotation
namespace ST
abbrev Idx := Fin 16
def center : Idx → ℤ := {vec(x)}
def H : Idx → Idx → ℤ := {mat(h)}
def U : Idx → Idx → ℤ := {mat(list(zip(*cols)))}
def C : ℤ := {c}
def D : Idx → ℤ := {vec([int(t*c) for t in weights])}
end ST
""")
