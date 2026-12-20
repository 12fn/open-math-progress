"""Select one derivation of four adjacent exports per remaining column."""
from flexible import *
import gen,re
from collections import defaultdict
from pathlib import Path
HIGH=725
LO=190
C=102
@lru_cache(None)
def flex(x,w):
 for L in [18,17,16,20,19,15,21,22,23,24,25,26,27]:
  for m in [8,9,10]:
   r=task(x,w,L,m,7)
   if r:return r
def term(r):
 x,w,L=r[:3];return 'low'+'BXS'[x]+str(w)
def generate():
 old={p:n for n,p in gen.finite(100).items()}
 for file in Path('.').glob('*UpperData*.lean'):
  for name,w,K,m in re.findall(r'theorem (\w+) : Band (\d+) (\d+) (\d+)',file.read_text()):
   old.setdefault(verify.here/f'bank/{w}_{m}_{-1 if K=="3" else -2}.gz',name)
 low={}
 paths={}
 bands=defaultdict(list)
 for p in (verify.here/'bank').glob('*.gz'):
  w,m,t=map(int,p.stem.split('_'))
  if t in (-1,-2):bands[(w,3 if t==-1 else 6)].append((m,p))
 for key,v in bands.items():v.sort()
 used=set();cols={}
 def need(x,w):
  r=flex(x,w)
  if r:low[x,w]=r
  return r
 for w in range(LO,746):
  r=need(0,w)
  assert r and r[2]<=26,w
 for c in reversed(range(C,HIGH)):
  M=(c+6)//3
  dp={}
  def prop(m,t,u):
   if m not in dp or dp[m][0]>t:dp[m]=(t,u)
  r=flex(1,c)
  if r:prop(r[2],0,[(r[2],1,(1,c))])
  for m in range(7,M+4):
   w=m+c
   p=gen.bank.get((m,1,c))
   if p and (not r or p in old):prop(m,0 if p in old else (2<<m),[(m,1,p)])
   for k,x in [(3,0),(6,2)]:
    if m-k-1 not in dp:continue
    cost,route=dp[m-k-1]
    if k==3 and w>=LO and m>=26:
     prop(m,cost,route+[(m,k,'run')]);continue
    if k==6 and m in dp and dp[m][0]<=cost:continue
    if m>=15:
     rr=flex(x,w)
     if rr and rr[2]<=m:
      prop(m,cost+(0 if (x,w) in low else (9 if x==0 else 18)),route+[(m,k,(x,w))])
    for l,f in bands[w,k]:
     if l>m:break
     price=0 if f in old or f in used else (2<<l)
     prop(m,cost+price,route+[(m,k,f)])
  assert all(m in dp for m in range(M,M+4)),(c,r and r[:4],sorted(dp))
  cols[c]=[]
  for m in range(M,M+4):
   z=[]
   for u,k,y in dp[m][1]:
    if isinstance(y,Path):
     if y not in old:used.add(y)
     nm=old.get(y,'small'+y.stem.replace('-','n'))
     paths[nm]=str(y.relative_to(verify.here))
    elif y=='run':nm='run'
    else:nm=term(need(*y))
    z.append((u,k,nm))
   cols[c].append(z)
 print(len(used),'new direct bank plays, vertex bound',sum(2<<int(f.stem.split('_')[1])for f in used), Counter(int(f.stem.split('_')[1])for f in used),flush=True)
 print('rows',Counter(r[0]for r in low.values()), Counter(r[2]for r in low.values()),flush=True)
 print('jump steps',sum(sum(1 for _,_,y in zs if y!='run')for col in cols.values()for zs in col))
 print('missing X',[c for c in range(C,HIGH)if not flex(1,c)])
 print('large direct',[f.name for f in used if int(f.stem.split('_')[1])>12])
 json.dump(dict(rows=list(low.values()),files=paths,cols=cols),open('selected.json','w'))
if __name__=='__main__':generate()
