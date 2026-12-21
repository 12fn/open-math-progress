"""Replay one full interval per census file, changing the solver implementation."""
from pathlib import Path
from subprocess import run
from concurrent.futures import ThreadPoolExecutor
from certify import sequence,require
import os
def check(job):
 num,(name,n)=job
 g=name[8]
 file_no=int(name.split('-')[1])
 is_vector=file_no>=(40 if g=='5' else 4)
 other='skip_plain' if is_vector else ('exact' if g=='5' and file_no>=20 else 'ix')
 lo=((17*num+11)%(n//200))*200
 hi=lo+200
 out=run(['./'+other,name],env=dict(os.environ,LO=str(lo),HI=str(hi)),capture_output=True,text=True,check=True)
 require(out.stdout.split()[:4]==['OK',name,str(lo),str(hi)],out.stdout)
 return out.stdout
def compare():
 idx={(s[1],s[2]):s for s in map(str.split,open('index.txt'))}
 with open('cross.log') as src:
  for num,(name,n) in enumerate(sequence()):
   lo=((17*num+11)%(n//200))*200
   row=src.readline().split()
   require(len(row)==7 and row[:6]==idx[name,str(lo)][:6],(name,lo,row))
  require(not src.read().strip(),'extra crosscheck lines')
 print('Matched input ranges, hashes, node totals and negative results for',num+1,'batches')
if __name__=='__main__':
 if not Path('cross.log').exists():
  jobs=list(enumerate(sequence()))
  with ThreadPoolExecutor(2) as pool, open('cross.log','x') as f:
   for row in pool.map(check,jobs):
    f.write(row);f.flush()
 if Path('index.txt').exists():compare()
