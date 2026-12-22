import json
from database_knotinfo import link_list
rows={r['name']:r for r in link_list()[1:]}
knots=['12n_'+i for i in open('knots').read().split()]
def best(pd):
 n=len(pd); u=[None]*(2*n+1)
 orient=sum((b%(2*n)+1==d)<<i for i,(a,b,c,d) in enumerate(pd))
 u=[[] for _ in u]
 for mask in range(1<<n):
  if mask==orient:continue
  for i,(a,b,c,d) in enumerate(pd):
   if mask>>i&1:b,d=d,b
   u[a].append(b);u[b].append(a);u[c].append(d);u[d].append(c)
  s=set(range(1,2*n+1));cc=0
  while s:
   cc+=1;y=x=s.pop();prev=0
   while True:
    a,b=u[y];z=b if a==prev else a
    if z==x:break
    s.remove(z);prev,y=y,z
  yield n+1-cc,mask
  for z in u:z.clear()
if __name__=='__main__':
 for name in knots:
  r=rows[name];p=json.loads(r['pd_notation'])
  print(name,min(best(p)))
