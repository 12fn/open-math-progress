"""Untrusted generation of inputs to the Lean theorems, run from project root."""
from itertools import combinations, permutations
from pathlib import Path
import json
import sys
import math


def determinant(matrix):
    return sum(math.prod(row[j] for row,j in zip(matrix,perm))
               *(-1)**sum(i>j for i,j in combinations(perm,2))
               for perm in permutations(range(len(matrix))))


def dual(F):
    d = len(F)
    identity = [[int(i==j) for i in range(4)] for j in range(4)]
    mat = next(F+list(t) for t in combinations(identity,4-d)
               if determinant(F+list(t)))
    for j in range(4):
        v = [determinant(mat[:j]+[e]+mat[j+1:]) for e in identity]
        a = [x//math.gcd(*v) for x in v]
        mod = abs(sum(x*y for x,y in zip(a,mat[j]))) if j<d else 0
        yield f'⟨{tuple(a)}, {mod}⟩'


def ids(indices):
    return '['+', '.join('x'+str(i) for i in indices)+']'


def write(label, dep, lines, ns):
    text = (f'import {dep}\nset_option maxRecDepth 30000\nset_option maxHeartbeats 10000000\n'
            f'noncomputable section\nnamespace Nine.{ns}\n' +
            '\n'.join(lines) + f'\nend Nine.{ns}\n')
    path = Path('lean',label+'.lean')
    if '--check' in sys.argv:
        if path.read_text() != text:
            raise SystemExit(f'{path} differs')
        print(path, 'matches JSON data')
    else:
        path.write_text(text)


def generate(name):
    ns = name.capitalize()
    lines = []
    dep = 'Cover'
    put = lines.append
    def flush(label):
        nonlocal dep
        write(label,dep,lines,ns)
        dep = label
        lines.clear()
    obj = json.loads(Path('certificates',name+'.json').read_text())
    A = obj['columns']
    charts = obj['charts']
    for i,row in enumerate(A):
        put(f'def x{i} : L := ({tuple(row[:4])}, {row[-1]})')
    put(f'def config : List L := {ids(range(len(A)))}')
    for j,(F,B,h) in enumerate(charts):
        if j and j%55 == 0:
            flush(ns+'Data'+str(j//55))
        cuts = ', '.join(dual([A[i][:4] for i in F]))
        put(f'def c{j} : Chart := ⟨{ids(F)}, {ids(reversed(B))}, ⟨{tuple(h[:4])}, {h[-1]}⟩, [{cuts}]⟩')
        put(f'theorem ok{j} : valid config c{j} = true := by decide +kernel')
    flush(ns+'Data'+str(len(charts[::55])))
    part = 0
    R = {(i,j):(k,l) for i,j,k,l in obj['reductions']}
    def branch(U):
        nonlocal part
        def bad(x):
            return [y for y in sorted(U) if x!=y and tuple(sorted((x,y))) in R]
        def red(x,Y):
            rows = []
            for y in Y:
                k,l = R[tuple(sorted((x if x is not None else y,y)))]
                rows.append(f'(x{y}, x{k}, x{l})')
            return '['+', '.join(rows)+']'
        x = max(sorted(U),key=lambda v:len(bad(v)))
        if not bad(x):
            j = next(j for j,(F,B,h) in enumerate(charts) if U<=set(F+B))
            return f'(.leaf c{j} {red(None,charts[j][1])})',f'ok{j}'
        y = bad(x)
        left,p = branch(U-{x})
        right,q = branch(U-set(y))
        term = f'(.fork x{x} {red(x,y)}\n {left}\n {right})'
        proof = f'And.intro ({p}) ({q})'
        if len(term)>6900:
            part += 1
            put(f'def t{part} : Tree :=\n {term}')
            put(f'theorem l{part} : checkedLeaves config t{part} :=\n  {proof}')
            flush(ns+'Tree'+str(part))
            return f't{part}', f'l{part}'
        return term, proof
    tree,proof = branch(set(range(len(A))))
    put(f'def tree : Tree :=\n {tree}')
    put(f'theorem leaves : checkedLeaves config tree :=\n  {proof}')
    put('theorem tree_ok : covers config config tree = true := by decide +kernel')
    put('theorem normal_min {s : M} (h : within s config) (hn : Normal config s) :')
    put('    Minimum config s := cover_sound leaves tree_ok h hn')
    put('#print axioms normal_min')
    flush(ns)


if __name__ == '__main__':
    for name in ('comb','fork','split'):
        generate(name)
