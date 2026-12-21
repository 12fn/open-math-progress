from pathlib import Path
from collections import defaultdict
from datetime import datetime,timezone
def progress():
 t=defaultdict(float);n=defaultdict(int);nodes=0
 for path in Path('logs').glob('g?-????-????'):
  ok,f,a,b,h,c,s=path.read_text().split()
  assert ok=='OK'
  n[f]+=int(b)-int(a);t[f]+=float(s);nodes+=int(c)
 print(datetime.now(timezone.utc).isoformat(),sum(n.values()),'graphs,',nodes,'nodes,',round(sum(t.values()),1),'CPU seconds')
 for key in sorted(n):
  print(key,n[key],round(t[key],2),round(1000*t[key]/n[key],1),'ms')
 print('pending',sorted(x.name for x in Path('logs').glob('*.tmp')))
if __name__=='__main__':progress()
