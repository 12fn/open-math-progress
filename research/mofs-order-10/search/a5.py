import itertools as it
def dot(x,y):
 t,*a=x
 T,*b=y
 return sum(4*u*v+(t-u)*(T-v) for u,v in zip(a,b))
L=[[x for x in it.product(range(1,26,2),*([range(-5,6,2)]*4)) if dot(x,x)==i] for i in [100,400,2000]]
print(*map(len,L))
for i in L[0]:
 z=[j for j in L[0] if dot(i,j)==0]
 m=[j for j in L[1] if dot(i,j)==0]
 for j in z:
  for k in z:
   if dot(j,k)==0:
    for h in m:
     if dot(j,h)==dot(k,h)==0:
      print(i,j,k,h);quit()
print('no')
