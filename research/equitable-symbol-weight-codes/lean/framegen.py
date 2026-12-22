import json
from pathlib import Path
for p in Path('seeds').glob('T*.json'):
    n=int(p.stem[1:])
    d=json.loads(p.read_text())
    def add(x,y):
        if n==27:return sum((x//k+y//k)%3*k for k in (1,3,9))
        if n in (39,51):return (x+y)%(n//3)+n//3*((x//(n//3)+y//(n//3))%3)
        return (x+y)%n
    B=[(r,[x+n*j for x,j in b]) for r,b in zip(d['rows'],d['blocks'])]
    if 'perms' in d:
        E=[[n*j+(d['replacement'] if 'replacement' in d and (u,v)==(0,1) else add(perm[(u*j+v)%5],d['lastshift'] if 'lastshift' in d and u==0 and v>=3 else d['Z'][u])) for j,perm in enumerate(d['perms'])] for u in range(5) for v in range(5) if u+v]
    else:
        E=[[add(d['S'][a*(u*j+v)%5],d['Z'][u])+n*j for j,a in enumerate(d['coef'])] for u in range(5) for v in range(5) if u+v]
    Path('lean/'+p.stem+'.lean').write_text(f'''import Frame
namespace T{n}
open Fr
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def B : List Entry := {B}
def E : List Block := {E}
''' + ''.join(f'theorem test{a} : {a} {n} B E = true := by decide +kernel\n#print axioms test{a}\n' for a in ['shape','rows','balance','simple'])+f'end T{n}\n')
