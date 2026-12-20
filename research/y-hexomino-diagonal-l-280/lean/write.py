from pathlib import Path
def encode(line):
    a=list(map(int,line.split()))
    cells=set(zip(a[::2],a[1::2]))
    for switch in range(2):
        x0=min(x for x,y in cells);y0=min(y for x,y in cells)
        for bump in (1,3):
            for row in range(2):
                if cells=={(x0+i,y0+row) for i in range(5)}|{(x0+bump,y0+1-row)}:
                    return '(' + ','.join(map(str,[x0,y0])) + ',' + ','.join(str(bool(f)).lower() for f in (switch,row,bump==3)) + ')'
        cells={(y,x) for x,y in cells}
    raise ValueError(line)
s=Path('lean/template').read_text()
s=s.replace('TILES',',\n    '.join(map(encode,Path("panel.txt").read_text().splitlines()[1:])))

from sys import path, argv
path.insert(0,'.')
from verify_all import arithmetic
b=arithmetic()[1]
s=s.replace('CASES',',\n  '.join(str(sorted(v for u,v in b if u==w)) for w in range(41)))
target=Path('lean/Panel.lean')
if argv[1:]==['--check']:
    if target.read_bytes()!=s.encode():
        raise ValueError('Lean certificate mismatch')
    print('Checked literal placements and list of candidate dimensions in Lean')
else:
    target.write_text(s)
