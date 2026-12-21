from pathlib import Path
from collections import Counter
from datetime import datetime,timezone
now=datetime.now(timezone.utc)
n=Counter();t=Counter();pr=Counter();rem=Counter();nodes=0
for line in open('estimates'):
 tag,cost=line.split()
 key=tag[:2]
 path=Path('logs',tag)
 if path.exists():
  k,f,a,b,h,j,seconds=path.read_text().split()
  assert k=='OK'
  t[key]+=float(seconds);pr[key]+=float(cost);n[key]+=int(b)-int(a);nodes+=int(j)
 else:rem[key]+=float(cost)
print(now.strftime('%H%M UTC'),sum(n.values()),'graphs',nodes,'nodes',round(sum(t.values())),'cpu s')
for k in ['g5','g6']:
 print(k,n[k],round(t[k]),round(pr[k]),round(t[k]/max(1.,pr[k]),3),'remaining base estimate',round(rem[k]))
print('Available CPU seconds',round((datetime.fromisoformat('2026-12-21T13:22:00+00:00')-now).total_seconds()*4),'Expected',round(sum(rem.values())))
print('pending',sorted(x.name for x in Path('logs').glob('*.tmp')))
