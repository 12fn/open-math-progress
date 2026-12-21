"""Work through the remaining files as CPUs finish their first assigned ranges."""
import datetime as dt
import os,sys,time
import subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
deadline=dt.datetime.fromisoformat(sys.argv[1]).timestamp()
workers=[int(p) for p in sys.argv[2:]]
files=sorted((p for p in Path('census').glob('g?-????') if int(p.name[3:])>=(40 if p.name[1]=='5' else 4)),reverse=True)
tasks=[]
for p in files:
 n=sum(1 for _ in p.open())
 for start in range(0,n,200):
  tasks.append((p,start,min(n,start+200)))
def worker(pid):
 while Path('/proc',str(pid)).exists() and time.time()<deadline:
  time.sleep(2)
 for path,start,end in tasks:
  if time.time()>deadline:break
  out=Path('logs',path.name+'-%04d'%start)
  if out.exists():continue
  tmp=Path(str(out)+'.skip.tmp')
  try:sink=tmp.open('x')
  except FileExistsError:continue
  if out.exists():
   sink.close()
   tmp.unlink()
   continue
  with sink:
   ret=subprocess.run(['./skip',path],stdout=sink,env=dict(os.environ,LO=str(start),HI=str(end)))
  if ret.returncode:
   print(tmp,ret.returncode,flush=True)
   os._exit(1)
  assert tmp.read_text().startswith('OK ')
  tmp.rename(out)
with ThreadPoolExecutor(len(workers)) as pool:
 list(pool.map(worker,workers))
