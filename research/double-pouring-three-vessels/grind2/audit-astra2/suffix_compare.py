"""Compare every used early obstruction set and dyadic ratio by exact length."""
from pathlib import Path
from fractions import Fraction
import subprocess,sys
from collections import defaultdict
sys.path.insert(0,'..')
from check_powers import reversals

bad={}
for line in Path('early.dat').read_text().splitlines():
    e,c,*r=map(int,line.split())
    bad[e,c]=set(r)
dyadic=defaultdict(set)
for line in Path('ratios.dat').read_text().splitlines():
    s,x,y=map(int,line.split())
    dyadic[s].add(Fraction(x,y))
for e in range(6,11):
    forbidden,ratios=reversals(e)
    if e>=9:
        command=['./forward']+['--ten']*(e==10)
        for row in subprocess.check_output(command,text=True).splitlines():
            c,*r=map(int,row.split())
            forbidden[c]=set(r)
    for s in range(1,e-1):assert ratios[s]==dyadic[s]
    for (i,c),f in bad.items():
        if i==e:
            assert f==forbidden[c]
            print('e',e,'C',c,'matched, forbidden',len(f),'allowed',(1<<(e-3))-len(f))
    print('all ratios matched through length',e-2,flush=True)
