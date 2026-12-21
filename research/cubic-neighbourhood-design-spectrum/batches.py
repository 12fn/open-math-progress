import os,sys,subprocess,pathlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
exe,cpu,globs=sys.argv[1:4]
limit=int(sys.argv[4]) if len(sys.argv)>4 else 1000
def job(args):
 path,start,end=args
 tag=path.name+'-%04d'%start
 out=Path('logs',tag)
 if out.exists():return
 tmp=Path('logs',tag+'.'+exe+'.tmp')
 with tmp.open('x') as sink:
  p=subprocess.run(['./'+exe,path],env=dict(os.environ,LO=str(start),HI=str(end)),stdout=sink)
 if p.returncode!=0:
  print(tag,'ERROR',p.returncode,flush=True)
  os._exit(1)
 assert tmp.read_text().startswith('OK ')
 tmp.rename(out)
files=sorted({x for pat in globs.split(',') for x in Path('census').glob(pat) if int(x.name[3:])<limit})
todo=[]
for path in files:
 n=sum(1 for l in path.open())
 for i in range(0,n,200):
  todo.append((path,i,min(n,i+200)))
if os.getenv('REVERSE'):todo.reverse()
with ThreadPoolExecutor(int(cpu)) as pool:
 for _ in pool.map(job,todo):pass
