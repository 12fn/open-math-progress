import sys,subprocess
from options import options
from pathlib import Path

def build(v,s):
 path=Path(f'bases/{v}-{s}')
 if path.exists() or s*(v-1)<4: return True
 for scale in (1,5,25):
  for g,w,t in list(options(v,s))[:4]+([(1,0,0)] if v<40 else []):
   m=(s*(v-1)//4-t*(w-1)//4)//g
   steps=min(5000000,max(30000,m*2500))*scale
   seed=(v*1000+s)*scale
   out=subprocess.run(list(map(str,('./search',v,s,g,w,t,seed,steps,1))),stdout=subprocess.PIPE)
   if out.returncode==0 and build(w,t):
    path.write_bytes(f'{g} {w} {t}\n'.encode()+out.stdout)
    return True
 print('FAIL',v,s,flush=True)
 return False

if __name__=='__main__':
 for v in map(int,sys.argv[1:]):
  for s in range(v,2*v,2):
   if (v,s)!=(5,7):build(v,s)
