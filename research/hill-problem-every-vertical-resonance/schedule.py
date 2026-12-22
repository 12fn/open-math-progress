from quadrature import nodes,Q
from concurrent.futures import ThreadPoolExecutor
import subprocess,time,sys
from pathlib import Path
n=52
slabs=[(Q(a,16),Q(b,16)) for a,b in [(-1,1),(1,3),(3,5),(5,7),(7,8)]]+[(Q(105,100),Q(1075,1000))]
def args(i):
 l,h=slabs[i]
 for x in nodes(n):
  p=(h+l+(h-l)*x)/2
  yield f"0 124 {p.numerator} {p.denominator}"
def compute(i):
 r=list(args(i))
 s=Path('quad.txt').read_text()+'\n'.join(r)+'\n'
 d=subprocess.run(['./sample'],input=s,text=True,capture_output=True,check=True).stdout.splitlines()
 assert len(d)==n
 with open(f'data/{i}.txt','w') as f:
  for a,b in zip(r,d):print(a,b,file=f)
 print(i,round(time.monotonic()-start,1),flush=True)
if __name__=='__main__':
 start=time.monotonic()
 with ThreadPoolExecutor(3) as pool:
  list(pool.map(compute,list(map(int,sys.argv[1:])) or [3,2,5,0,1,4]))
