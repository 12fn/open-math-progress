from more import *
ans=upper.copy()
for name in ds:
 if name in ans or name in json.load(open('low2.json')):continue
 d,V,H,D,r,n,k=inv(name)
 print(name,flush=True)
 P=None
 if n==2*k+1:
  for b in range(2,13 if n==3 else 4):
   for v in itertools.product(range(-b,b+1),repeat=n):
    if max(map(abs,v))<b or next((i for i in v if i),0)<0 or math.gcd(*v)!=1:continue
    x=M([v])
    H,U=x.transpose().hnf(transform=True)
    B=M(U.tolist()[1:]);W=B*V*B.transpose()
    if all((W*t-W.transpose()).det()==t**k for t in [1,-1,0]+list(range(2,k+2))):
     P=B;break
   if P is not None:break
 else:
  P=pair(V,k,2 if n<=7 else 1,100)
 if P is not None:
  print('found',d['smooth_four_genus'],k,flush=True);ans[name]=P.tolist()
 json.dump(ans,open('best.json','w'),default=int)
