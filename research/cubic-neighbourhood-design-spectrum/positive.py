"""Stress the actual cover search with known decomposable degree-18 inputs."""
from pathlib import Path
from random import Random
from itertools import combinations
import sys,subprocess,tempfile
rng=Random(85194)
def need(cond):
 if not cond:raise RuntimeError('failed positive control')
def make(n):
 # The first case is a transversal design with one parallel class removed.
 if n==0:
  return [[7*i+(b+a*i)%7 for i in range(4)] for a in range(1,7) for b in range(7)]
 # Other cases are random unions of six pair-disjoint parallel classes.
 pts=set(range(28))
 while True:
  touched=[{u} for u in pts]
  blocks=[]
  for c in range(6):
   budget=300
   def complete(left):
    nonlocal budget
    if not left:return True
    if budget<=0:return False
    budget-=1
    v=max(left,key=lambda x:len(left&touched[x]))
    poss=list(combinations(left-touched[v],3))
    rng.shuffle(poss)
    for y,z,w in poss:
     if z in touched[y] or w in touched[y] or w in touched[z]:continue
     row=[v,y,z,w]
     if complete(left-set(row)):
      blocks.append(row)
      return True
     if budget<=0:break
    return False
   if not complete(pts):break
   for row in blocks[-7:]:
    for x in row:touched[x].update(row)
  else:return blocks

def masks(blocks):
 need(len(blocks)==42)
 h=[0]*28
 for row in blocks:
  need(len(set(row))==len(row)==4)
  for x in row:
   for y in row:
    if y==x:continue
    need(not (h[x]>>y&1))
    h[x]|=1<<y
 need(all(r.bit_count()==18 for r in h))
 return h

def control(src,suite,directory):
 d=Path(directory)
 cpp=Path(src+'.cpp').read_text()
 # Inject H directly. No changes to the pivot, tests or recursion.
 low=Path('lower.hpp').read_text().replace('auto h=H(g);','auto h=g;').replace('6.000001','(h[0]==0?6.000001:(h[0]=='+str(suite[0][0])+'?6.5:6.000001))')
 driver=Path('driver.hpp').read_text().replace('   validate(g);','')
 need('auto h=g;' in low and 'validate(g);' not in driver)
 cpp=cpp.replace('#include "lower.hpp"',low).replace('#include "driver.hpp"',driver)
 exe=d/src
 flags=['-mcpu=neoverse-v2','-msve-vector-bits=128'] if src=='sve' else ['-march=native']
 subprocess.run(['g++','-I.','-std=c++20','-O3','-fno-math-errno','-fno-trapping-math',*flags,'-x','c++','-','-o',exe],input=cpp,text=True,check=True)
 for j,h in enumerate(suite):
  data=d/'case'
  data.write_text(' '.join(map(str,h))+'\n')
  result=subprocess.run([exe,data],capture_output=True,text=True,timeout=120)
  lines=result.stdout.splitlines()
  if result.returncode!=1: print(src,j,result.returncode,result.stderr,result.stdout,flush=True)
  need(result.returncode==1 and len(lines)==44 and lines[0]=='FOUND')
  need(list(map(int,lines[1].split()))==h)
  need(masks([list(map(int,row.split())) for row in lines[2:]])==h)
  print(src,j,'PASS',flush=True)
if __name__=='__main__':
 suite=[masks(make(j)) for j in range(8)]
 with tempfile.TemporaryDirectory(dir='.') as directory:
  for src in sys.argv[1:] or ['exact','ix','skip']:
   control(src,suite,directory)
