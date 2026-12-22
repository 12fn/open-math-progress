import json
from pathlib import Path
s=Path('lean/Frame.lean').read_text()
s=s[:s.index('def subX')] + '''def subX (n x y : Nat) := (x+n-y)%n

''' +s[s.index('def sub ('):s.index('def simple')]
s=s.replace('namespace Fr','namespace UnitFrame').replace('n ≥ 25','n ≥ 5').replace('n+5','n+1').replace('x/n+1','x/n+5').replace('E.length == 24','E.length == 4')
s+='end UnitFrame\n'
Path('lean/UnitFrame.lean').write_text(s)
for p in Path('seeds').glob('U*.json'):
    n=int(p.stem[1:])
    d=json.loads(p.read_text())
    B=[(r,[x+n*j for x,j in b]) for r,b in zip(d['rows'],d['blocks'])]
    E=[[z+n*j for j in range(5)] for z in d['Z']]
    Path('lean/'+p.stem+'.lean').write_text(f'''import UnitFrame
namespace U{n}
open UnitFrame
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def B : List Entry := {B}
def E : List Block := {E}
''' + ''.join(f'theorem test{a} : {a} {n} B E = true := by decide +kernel\n#print axioms test{a}\n' for a in ['shape','rows','balance'])+f'end U{n}\n')
