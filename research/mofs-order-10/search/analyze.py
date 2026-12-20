from transpose import *
def dot(x,y):
 return sum(a*b for a,b in zip(x,y))
def add(x,y,d):return [2*a+d*b for a,b in zip(x,y)]
best=0
for l,s in find():
 t=[(i,j) for i,j in l if i<j]
 if len(t)<2:continue
 used={j for v in t for j in v}
 rest=sorted(set(range(17))-used)
 for i,j,d in product(rest,rest,[-1,1]):
  if i==j:continue
  a=add(X[i],X[j],d);b=[a[k] for k in s]
  if dot(a,b):continue
  m=[k for k in rest if k!=i and k!=j and dot(b,X[k])==0]
  if len(m)>best:best=len(m);print(s,t,i,j,d,m)
