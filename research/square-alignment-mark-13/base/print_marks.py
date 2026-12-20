#!/usr/bin/env python3
"""Format the witness gallery and spectra from the ordered-pairs verifier."""
from contextlib import redirect_stdout
from io import StringIO
from verify_grid import DATA, ROOT, verify

print("""# Five square marks

The filled blocks are ones. The listed shifts attain the maximum off-center overlap.
Each pair gives the row and column offsets, positive down and right. Include its negative too.

The spectra follow Michel's distance order. In each row, the counts start at the
distance on the left and proceed in steps of one. They include both signs of all
shifts within the autocorrelation square except its center. The last count is for
zero overlap.
""")
for n in DATA:
    path = ROOT / f'{n}.grid'
    with redirect_stdout(StringIO()):
        hist = verify(n, path)
    rows = path.read_text().splitlines()
    _,p,s,q,m = DATA[n]
    points = {(r,c) for r,row in enumerate(rows) for c,v in enumerate(row) if v=='1'}
    worst = [(x,y) for x in range(n) for y in range(1-n,n)
             if (x,y)>(0,0) and sum((a+x,b+y) in points for a,b in points)==s]
    print(f'## Order {n}\n')
    print(f'[Grid](certificates/{n}.grid) · [Upper certificate](certificates/{n}.bound)\n')
    print(f'**Distance {q}** with weight {p} and maximum overlap {s} at {m} shifts.\n')
    print('    ┌' + '──'*n + '┐')
    for row in rows:
        print('    │'+row.replace('0','  ').replace('1','██')+'│')
    print('    └' + '──'*n + '┘')
    print('\n**Worst shifts up to negation**  ' + ', '.join(map(str,worst)) + '\n')
    print('    Distance   Counts')
    hist.reverse()
    for i in range(0,len(hist),10):
        print(f'    {q+i:>5}     '+''.join(f'{v:4}' for v in hist[i:i+10]))
    print()
