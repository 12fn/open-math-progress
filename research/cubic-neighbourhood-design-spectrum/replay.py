"""Replay from source into a fresh relative directory. Use ./run."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
from argparse import ArgumentParser
import os,sys
from certify import verify,sequence,require,records

def command(*args,**opts):
 return run(args,check=True,**opts)
def compile_one(name):
 flags=['-mcpu=neoverse-v2','-msve-vector-bits=128'] if name=='sve' else ['-march=native']
 command('g++','-std=c++20','-O3',*flags,'-fno-math-errno','-fno-trapping-math','../'+name+'.cpp','-o',name)
def census(g):
 with open('g'+g+'.log','w') as out:
  command('./gen',g,stderr=out)
 text=Path('g'+g+'.log').read_text()
 print(text.splitlines()[-2],flush=True)
def direct(g):
 data=command('./tally',g,capture_output=True,text=True).stdout
 print('labelled direct',data,end='',flush=True)
 return data.split()[1]
def orbit(g):
 paths=sorted(Path('census').glob('g'+g+'-????'))
 data=command('./mass',g,*paths,capture_output=True,text=True).stdout
 print('labelled orbit sum',data,end='',flush=True)
 return data.split()[2]
def cover(task):
 name,lo,hi=task
 f=int(name.split('-')[-1])
 if name.startswith('census/g5'):
  exe='exact' if f<20 else 'ix' if f<40 else last
 else:exe='exact' if f<4 else last
 # A subprocess with any nonzero status (including FOUND) fails the replay.
 data=command('./'+exe,name,env=dict(os.environ,LO=str(lo),HI=str(hi)),stdout=-1,text=True).stdout
 require(data.startswith('OK ') and data.count('\n')==1,data)
 return data

if __name__=='__main__':
 parser=ArgumentParser()
 parser.add_argument('mode',choices=['check','generate','full','solve'])
 parser.add_argument('output',help='new subdirectory name')
 parser.add_argument('--sve',action='store_true',help='Arm SVE2, 128-bit vector length only')
 args=parser.parse_args()
 require(Path(args.output).name==args.output,args.output)
 os.mkdir(args.output)
 os.chdir(args.output)
 os.environ.pop('LO',None)
 os.environ.pop('HI',None)
 os.symlink('../base','base')
 last='sve' if args.sve else 'skip'
 regen=args.mode in ['generate','full']
 solve=args.mode in ['solve','full']
 for prog in ['mass','ix']+(['gen','tally'] if regen else [])+(['exact',last] if solve else []):
  compile_one(prog)
 command('bash','../controls.sh')
 command('bash','../recheck.sh')
 print('controls passed',flush=True)
 with ThreadPoolExecutor(4) as pool:
  if regen:
   Path('census').mkdir()
   counts={g:pool.submit(direct,g) for g in '56'}
   list(pool.map(census,'56'))
   require(set(Path('census').glob('*'))=={Path(name) for name,n in sequence()},'partition')
   for name,n in sequence():command('cmp',name,'../'+name)
  else:
   os.symlink('../census','census')
  expected={'5':'78804289006192189440000','6':'519508123445735424000'}
  for g,answer in zip('56',pool.map(orbit,'56')):
   require(answer==expected[g],g)
   if regen:require(counts[g].result()==answer,g)
  print('coverage checks passed',flush=True)
  if args.mode!='generate':
   print('original index',flush=True)
   with open('../index.txt') as src:verify(src)
  if solve:
   with open('replay.txt','x') as out:
    for i,line in enumerate(pool.map(cover,records()),1):
     out.write(line)
     if i%100==0:out.flush();print(i,'batches',flush=True)
   print('replayed index',flush=True)
   with open('replay.txt') as src:verify(src)
 print(args.mode,'PASS')
