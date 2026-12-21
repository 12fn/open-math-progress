"""Render small JSON cases as Lean literals. Run from the task root."""
from pathlib import Path
import json
def word(w):
    return (mask(i for i,c in enumerate(w) if c in 'XY'),mask(i for i,c in enumerate(w) if c in 'YZ'))
def mask(s):return sum(2**i for i in s)
def theorem(name,statement):
    print(f'theorem {name} : {statement} = true := by decide +kernel')
    print('#print axioms',name)
print(Path('lean/Cuts.lean').read_text())
print('open Audit\nset_option maxHeartbeats 10000000')
graphs={8:[(0,1),(1,2),(2,3),(3,4),(0,4)]}
for line in Path('graphs.txt').read_text().splitlines():
    n,i,g,*edges=line.split()
    if n=='7':graphs[int(i)]=[(int(a),int(b)) for a,b in edges]
cuts=json.loads(Path('cuts.json').read_text())
for i in (8,42,44):
    E=graphs[i]
    case=cuts[str(i)]
    rows=[(mask(s),word(w)) for group in case['groups'].values() for w,s in group]
    theorem(f'table{i}',f'counts {5 if i==8 else 7} {E} {case["v"]} {"false" if i==8 else "true"} {rows}')
for i,(S,w,z) in enumerate(json.loads(Path('heptagon.json').read_text())):
    E=[(i,(i+1)%7) for i in range(7)]
    theorem(f'ring{i}',f'(only 7 {E} {(mask(S),word(w))} && only 7 {E} {(mask(set(range(1,7))-set(S))+1,word(z))})')
for i,(j,C) in json.loads(Path('leaves.json').read_text()).items():
    E=graphs[int(i)]
    V=[a for a in range(7) if a not in [0,j]]
    F=[(V.index(a),V.index(b)) for a,b in E if a in V and b in V]
    flip=mask(V.index(a+b-j) for a,b in E if j in (a,b) and 0 not in (a,b))
    theorem('leaf'+i,f'core {F} {flip} {list(map(word,C))}')
for line in Path('graphs.txt').read_text().splitlines():
    n,i,g,*edges=line.split()
    if n!='9':continue
    E=[(int(a),int(b)) for a,b in edges]
    case=cuts[i]
    groups=case['groups']
    rows=[(mask(s),word(w)) for group in groups.values() for w,s in group]
    v=case['v']
    bound=case['lower']
    theorem('nine'+i,f'score9 {E} {v} {rows} {bound}')
