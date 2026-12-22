"""Cheap summary cross-check. Use check_coeff.py to check the actual polynomials."""
from math import comb
from pathlib import Path
import sys
rows=Path(sys.argv[1]).read_text().splitlines()
if len(rows)!=98: raise ValueError('wrong number of rows')
total=0
for n,row in enumerate(rows,3):
    j,p,digest=row.split()
    expected=2 if n==3 else comb(n+2,3)-(3*n-2)
    if int(j)!=n or int(p)!=expected: raise ValueError('bad count')
    total+=int(p)
    if n in (50,100): print(n,total)
