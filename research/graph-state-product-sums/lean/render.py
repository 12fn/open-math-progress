"""Transcribe the five plain-text witnesses. Run in the lean subdirectory."""
from pathlib import Path

edges = {
    19: '01 25 34 02 14 35 03 12 45',
    586: '06 14 35 78 16 27 48 01 23 58 67 02 37 45 68',
    3718: '04 29 56 78 01 23 45 67 89 18 39 46 57 47 59 68 08 15 26 37 49'
}
def render(line):
    c,w = line.split()
    t = f'wt ({int(c)})'
    for i,b in reversed(list(enumerate(w))):
        if b=='-':t=f'neg {i} ({t})'
    for i,b in reversed(list(enumerate(w))):
        if b in '01': t=f"pin {i} {['false','true'][int(b)]} ({t})"
    return t

out = ['import CoreProof','open GraphSums GraphSums.Term',
       'set_option maxRecDepth 8192','set_option maxHeartbeats 10000000']
for k,n,r in [(19,6,12),(586,9,32),(3718,10,64),(586,9,48),(3718,10,96)]:
    suffix = '-single' if r in (48,96) else ''
    label = str(k) + ('Single' if suffix else '')
    es = ', '.join(f'({i},{j})' for i,j in edges[k].split())
    lines = Path(f'../certificates/{k}{suffix}.txt').read_text().splitlines()
    terms = ',\n  '.join(map(render,lines))
    if not suffix: out.append(f'\ndef graph{k} : List (Edge {n}) := [{es}]')
    out += [
            f'def terms{label} : List (Term {n}) := [\n  {terms}]',
            f'theorem class{label} : HasSum graph{k} {r} := by',
            f'  exact sound (ts := terms{label}) (es := graph{k}) (by decide +kernel)',
            f'#print axioms class{label}']
Path('Rows.lean').write_text('\n'.join(out)+'\n')
