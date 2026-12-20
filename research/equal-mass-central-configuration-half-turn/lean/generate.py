"""Transcribe the data to Lean definitions. Run inside lean/."""
import json
import sys
from pathlib import Path
data=json.loads(Path('../witness.json').read_text())

def pairs(xs):
    return '!['+', '.join('('+str(x)+')' for x in xs)+']'

def vector(xs):
    return '(fun (i : I) => if i.2 then '+pairs(xs[1::2])+' i.1 else '+pairs(xs[::2])+' i.1)'

out = '''import Model
namespace Half
set_option maxHeartbeats 0
set_option maxRecDepth 10000
'''
out += 'def pInt : I → ℤ := '+vector(data['center'])+'\n'
out += 'def wInt : P → I → ℤ := ![\n'+',\n'.join(vector([a for t in zip(row[:7],row[7:]) for a in t]) for row in data['recip'])+']\n'
out += 'def bInt : Mat ℤ := fun i => if i.2 then ![\n'+',\n'.join(vector(row) for row in data['inverse'][1::2])+'] i.1 else ![\n'+',\n'.join(vector(row) for row in data['inverse'][::2])+'] i.1\n'
for name,params,args in [('Frame','','pInt'),('Gap','∀ a b, ','pInt a b'),('Point','∀ i, ','pInt wInt i'),('Pair','∀ a j, ','pInt wInt a j'),('Mat','∀ i k, ','pInt wInt bInt i k')]:
    out+=f'theorem checked{name} : {params}test{name} {args} := by\n  unfold test{name}\n  decide +kernel\n'
out+='end Half\n'
if sys.argv[1:] == ["--check"]:
    if Path("Data.lean").read_text() != out:
        raise ValueError("Data.lean does not match witness.json")
else:
    Path("Data.lean").write_text(out)
