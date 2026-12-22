from more import *
A=json.load(open('best.json'))
A['L11n254{0}']=[[-1,-1,-1,1,2,-1,1,-1,2],[-1,0,0,0,0,0,0,0,0]]
for name in ds:
 if name in A:continue
 d,V,H,D,r,n,k=inv(name)
 if k==1:A[name]=[];continue
 P=pair(V,k-1,1,40)
 if P==None:
  print(name,'n',n,'rank',k-1,d['smooth_four_genus'],flush=True)
  continue
 A[name]=P.tolist()
json.dump(A,open('allupper.json','w'),default=int)
