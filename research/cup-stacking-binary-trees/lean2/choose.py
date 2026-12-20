"""Select a small set of aggregate records. All tables are rechecked by Lean."""
from row_gen import *
import json
def candidates(x,w,ls,ms):
 for L in ls:
  if x==1 and not (su.upper(L,-1) and su.upper(L,1)):continue
  if x==2 and not su.cap(L,0):continue
  for m in ms:
   row=pt.test(w+L if x==1 else w,L,m,x,su.cap if x==2 else su.upper)
   if row:yield [x,w]+row
def pick(x,w,opt,don):
 best=None;score=10**8
 for row in opt:
  L,m=row[2:4]
  s={(L*2-1+i%2,m,t) for i,(_,k,r) in enumerate(row[-1]) for t in [k,k+bool(r)]}
  val=sum(1<<n for _,n,_ in s-don)
  if val<score:best=(row,s);score=val
  if not val:break
 if best:don.update(best[1]);return best[0]
def generate(C=725,end=2700):
 ms=(9,10,11,12)
 donor=set();rows=[]
 for x,a,b,ls in ((0,C+21,4*end//3+20,[24,25,23,26,22,27,28,29,21,30]),
                   (1,C,end,[25,24,26,23,27,22,28,29,21,30])):
  bad=[]
  for w in range(b,a-1,-1):
   data=pick(x,w,candidates(x,w,ls,ms),donor)
   if data:rows.append(data)
   else:bad.append(w)
  print(x,len(rows),'donors',len(donor),sum(2<<m for _,m,_ in donor),'levels',Counter(r[2]for r in rows if r[0]==x),'gaps',len(bad),bad[:10],flush=True)
 old={r[1]:r[2] for r in rows if r[0]==0}
 xs={r[1]:r[2] for r in rows if r[0]==1}
 ss={}
 used=Counter();bad=[];top={}
 for c in range(end,C-1,-1):
  M=(c+6)//3
  dp={xs[c]:(0,[])} if c in xs else {}
  for m in range(21,M+4):
   if m in dp:continue
   w=m+c
   if m-4 in dp and old.get(w,10000)<=m:
    v,path=dp[m-4];dp[m]=(v,path+[(w,3)])
   if m-7 in dp and (m-4 not in dp or dp[m-7][0]<dp[m][0] if m in dp else True):
    if w not in ss:ss[w]=next(candidates(2,w,[25,26,27,21],ms),None)
    if ss[w] and ss[w][2]<=m:
     v,path=dp[m-7];cost=0 if used[w,6] else 1
     if m not in dp or dp[m][0]>v+cost:dp[m]=(v+cost,path+[(w,6)])
  if not all(m in dp for m in range(M,M+4)):bad.append(c);continue
  for m in range(M,M+4):used.update(dp[m][1])
  top[c]=M
 print('bad',len(bad),bad[:20],'used',Counter(k for w,k in used if used[w,k]),flush=True)
 for w,k in sorted(used):
  if k==6 and used[w,k]:
   rows.append(pick(2,w,[ss[w]],donor))
 print('all donors',len(donor),sum(2<<m for _,m,_ in donor),flush=True)
 print(Counter((r[0],r[2]) for r in rows),flush=True)
 json.dump(dict(rows=rows,top=top),open('chosen.json','w'))
if __name__=='__main__':generate()
