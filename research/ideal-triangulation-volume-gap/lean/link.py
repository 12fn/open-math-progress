"""Exact text check for the formal arithmetic input."""
import csv,sys
from pathlib import Path
here=Path(__file__).resolve().parent
with (here.parent/'knots.tsv').open() as f:
    rs=list(csv.DictReader(f,delimiter='\t'))
def blocks():
    for i in range(0,len(rs),44):
        name=f'group{i//44}'
        yield f'def {name} : List Row := [\n'
        cells=[]
        for r in rs[i:i+44]:
            p=int(r['lower'])-1
            z=int(r['V_lo'].replace('.',''))
            u=int(r['upper'])
            cells.append(f"  /- {r['knot']} -/ ⟨{p},{z},{u}⟩")
        yield ',\n'.join(cells)+']\n'
        yield f'theorem {name}OK : ∀ r ∈ {name}, valid r := batch {name} (by decide +kernel)\n'
    yield '#print axioms group0OK\n#print axioms group62OK\nend VolumeGap\n'
s=''.join(blocks())
p=here/'Bounds.lean'
head=p.read_text().split('#print axioms batch\n')[0]+'#print axioms batch\n'
if sys.argv[1:]==['--emit']:p.write_text(head+s)
elif len(rs)!=2772 or p.read_text()!=head+s:raise ValueError('Lean input mismatch')
