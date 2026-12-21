from collections import Counter
from pathlib import Path
from datetime import datetime,timezone
from certify import records
def show():
 now=datetime.now(timezone.utc)
 print(now.strftime('%H:%M UTC'))
 total=Counter();done=Counter();cpu=Counter();pred=Counter();left=Counter()
 cost={name:float(v) for name,v in map(str.split,open('estimates'))}
 for name,lo,hi in records():
  f=Path(name).name
  k=int(f[3:]);g=f[1]
  group=g+('sve' if k>=(40 if g=='5' else 4) else 'ix' if k>=20 else 'exact')
  total[group]+=hi-lo
  path=Path('logs',f+'-%04d'%lo)
  if path.exists():
   tag,p,a,b,h,c,t=path.read_text().split()
   if (tag,p,int(a),int(b))!=('OK',name,lo,hi):raise RuntimeError(path)
   done[group]+=hi-lo;cpu[group]+=float(t);pred[group]+=cost[path.name]
  else:left[group]+=cost[path.name]
 eta=0
 for group in sorted(total):
  ratio=cpu[group]/pred[group] if pred[group] else .75
  rem=left[group]*ratio
  eta+=rem
  print(group,done[group],total[group],round(cpu[group]),'CPU s,',round(ratio,3),'x base cost,',round(rem),'CPU s estimated left')
 print('Total',sum(done.values()),'of',sum(total.values()),'estimated wall time left %.2f h of %.2f h'%(eta/14400,(datetime.fromisoformat('2026-12-21T13:22:00+00:00')-now).total_seconds()/3600))
 print([p.name for p in Path('logs').glob('*.tmp')])
if __name__=='__main__':show()
