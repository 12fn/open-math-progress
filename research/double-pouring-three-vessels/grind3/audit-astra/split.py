"""Join a scan of a band split by the residue modulo 3."""
import sys
from pathlib import Path
for k in sys.argv[1:]:
    rows=[list(map(int,Path('part'+k+'.'+str(r)).read_text().split())) for r in (1,2)]
    assert all(len(row)==3 and row[0]==int(k) for row in rows)
    Path('scan'+k+'.log').write_text(f'{k} {sum(r[1] for r in rows)} {sum(r[2] for r in rows)}\n')
