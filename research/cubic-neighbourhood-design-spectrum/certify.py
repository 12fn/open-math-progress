"""Assemble or verify the run index against the generated coverage files."""
from pathlib import Path
import sys
from collections import Counter
def require(b,message):
 if not b:raise SystemExit('ERROR '+str(message))
def sequence():
 for g,total in [(5,825840),(6,319821)]:
  for f in range((total+9999)//10000):
   yield f'census/g{g}-{f:04d}',min(total-f*10000,10000)
def records():
 for name,n in sequence():
  for a in range(0,n,200):
   yield name,a,min(a+200,n)
def verify(lines):
 counts=Counter()
 nodes=Counter()
 timings=Counter()
 files=iter(lines)
 for name,n in sequence():
  with open(name) as src:
   for lo in range(0,n,200):
    hi=min(lo+200,n)
    h=0
    for i in range(lo,hi):
     g=list(map(int,src.readline().split()))
     require(len(g)==28,(name,i))
     for x in g:h=((h^x)*1099511628211)&((1<<64)-1)
    row=next(files,'').split()
    key=['OK',name,str(lo),str(hi),f'{h:016x}']
    require(len(row)==7 and row[:5]==key,(key,row))
    count,elapsed=int(row[5]),float(row[6])
    require(count>=hi-lo and elapsed>=0,row)
    g=name[8]
    nodes[g]+=count;timings[g]+=elapsed;counts[g]+=hi-lo
   require(not src.read().strip(),name+' surplus')
 require(next(files,None)==None,'surplus records')
 for g in sorted(counts):print(g,counts[g],nodes[g],round(timings[g],3))
 print('total',sum(counts.values()),sum(nodes.values()),round(sum(timings.values()),3))
if __name__=='__main__':
 if len(sys.argv)==2 and sys.argv[1]=='build':
  paths=[Path('logs',name.split('/')[1]+f'-{lo:04d}') for name,lo,hi in records()]
  require(set(Path('logs').iterdir())==set(paths),'unexpected or missing batch logs')
  lines=[p.read_text() for p in paths]
  for row in lines:require(row.count('\n')==1 and row.endswith('\n'),row)
  verify(lines)
  Path('index.txt').write_text(''.join(lines))
 else:
  with open('index.txt') as src:verify(src)
