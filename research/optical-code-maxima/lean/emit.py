"""Plain JSON to proof terms. Generated terms must pass Lean's kernel."""
from pathlib import Path
import json, sys
k = int(sys.argv[1])
vs = list({6:range(173,180),7:range(163,168)}[k])
data = json.loads(Path(f'cert/upper{k}.json').read_text())
def seq(parts): return '[' + ','.join(parts) + ']'
def tup(*args): return '⟨' + ','.join(map(str,args)) + '⟩'
def nm(i): return f'n{k}_{i}'
with open(f'lean/Dag{k}.lean','w') as out:
    def w(s): print(s,file=out)
    w('import Linear\nnamespace OOC\nset_option maxRecDepth 8192')
    w(f'abbrev V{k} : List ℕ := {vs}')
    for i,(S,(kind,*args)) in enumerate(data):
        t = seq(tup(*q) for q in S)
        if kind=='branch':
            a,b,ps = args
            links = seq(tup(nm(j),p,[p.index(u) for u in range(k)]) for j,p in ps)
            suffix = f'{a} {b} {links}'
        else:
            cls = seq(tup(*c) for c in args[-1])
            suffix = (f'{args[0]} ' if kind=='small' else '') + cls
        w(f'def {nm(i)} : Ref {k} V{k} := {kind} {t} {suffix} (by decide +kernel)')
    w(f'theorem upper{k} : Bad {k} V{k} [] := {nm(len(data)-1)}.valid\nend OOC')
