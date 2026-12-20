import sys
from pathlib import Path
from collections import deque

def emit(n):
    lines = Path(f'cert/{n}.txt').read_text().splitlines()
    assert int(lines[0]) == n
    m = n*3//2
    ns = [[] for _ in range(n)]
    for line in lines[1:1+m]:
        x,y = map(int,line.split())
        ns[x].append(y)
        ns[y].append(x)
    dist = {0:0}
    q = deque([0])
    while q:
        x = q.popleft()
        for y in ns[x]:
            if y not in dist:
                dist[y] = dist[x]+1
                q.append(y)
    data = [list(map(int,line.split())) for line in lines[1+m:]]
    defs = f"def nbr : Fin {n} → List (Fin {n}) := fun i =>\n  match i.val with\n"
    for i,row in enumerate(ns):
        defs += f"  | {i} => {sorted(row)}\n"
    defs += "  | _ => []\n\n"
    defs += f"def rank : Fin {n} → Nat := fun i => {list(map(dist.get,range(n)))}[i.val]!\n\n"
    defs += f"def rest : List (List (Fin {n})) :=\n  ["+',\n   '.join(map(str,data))+']\n'
    templ = Path('lean/template').read_text()
    path = Path(f'lean/Order{n}.lean')
    expected = templ.replace('DATA',defs).replace('ORDER',str(n))
    if '--check' in sys.argv:
        if expected != path.read_text():
            raise SystemExit('Lean input mismatch')
        print('Lean source matches certificate')
    else:
        path.write_text(expected)
emit(34)
