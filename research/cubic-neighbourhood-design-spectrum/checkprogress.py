from pathlib import Path
from collections import Counter
import time
from datetime import datetime,timezone
from certify import records
def check():
 groups=Counter()
 total=Counter()
 t=Counter()
 nodes=Counter()
 for path,lo,hi in records():
  job=path.split('/')[1]
  g=job[1]
  run='sve' if int(job[3:])>=(40 if g=='5' else 4) else 'ix' if g=='5' and int(job[3:])>=20 else 'exact'
  group=g+' '+run
  f=Path('logs',job+'-%04d'%lo)
  total[group]+=hi-lo
  if not f.exists():continue
  s=f.read_text().split()
  if s[:4]!=['OK',path,str(lo),str(hi)]:raise RuntimeError(f)
  groups[group]+=hi-lo
  t[group]+=float(s[-1])
  nodes[group]+=int(s[-2])
 print(datetime.now(timezone.utc).isoformat(),sum(groups.values()),'of',sum(total.values()),'graphs,',sum(nodes.values()),'nodes,',round(sum(t.values()),1),'CPU seconds')
 for group in sorted(total):print(group,groups[group],total[group],round(t[group],2))
 for f in Path('logs').glob('*.tmp'):
  print(f,round(time.time()-f.stat().st_mtime),f.read_text()[:16])
if __name__=='__main__':check()
