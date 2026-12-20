"""Literal translation to Lean. Run from the project root. Writes to stdout."""
import re
from pathlib import Path
import sys
data = Path('data/MinCost26.xml').read_text()
def read(raw, tag):
    return [dict(re.findall(r'(\w+)="([^"]*)"',a)) for a in re.findall(r'<'+tag+r'\s+([^<>]*)/>',raw)]
prices = {}
for row in read(data,'cost'):
    p,h,a,r = (int(row[k]) for k in ('cost','team1','team2','slot'))
    if (r,h,a) in prices:
        raise ValueError("Duplicate cost")
    prices[r,h,a] = p
if len(prices)!=16900:
    raise ValueError("Wrong number of prices")
print('import Std\n\nnamespace MinCost26')
for r in range(25):
    print(f'def c{r} : List (List Nat) := [')
    print(',\n'.join('  '+str([prices[r,h,a] for a in range(26)]) for h in range(26))+']')
print('def costs : List (List (List Nat)) := ['+', '.join('c'+str(r) for r in range(25))+']')
for name,path in [('publicSchedule','data/MinCost26_SolALNS.xml'),('witness',sys.argv[1] if len(sys.argv)>1 else 'cert/schedule.xml')]:
    schedule=[[] for _ in range(25)]
    for row in read(Path(path).read_text(),'ScheduledMatch'):
        r,h,a=(int(row[k]) for k in ('slot','home','away'))
        if r not in range(25): raise ValueError('unpriced')
        schedule[r].append((h,a))
    print(f'def {name} : List (List (Nat × Nat)) := [')
    print(',\n'.join('  '+str(g) for g in schedule)+']')
print('end MinCost26')
