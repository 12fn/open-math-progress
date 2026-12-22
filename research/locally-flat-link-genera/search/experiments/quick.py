from fm import *
for n in ['L11a192{0}','L11n118{1}']:
 L=get(ds[n])
 s,N=raw(L);p={b:a for a,b in N.items()}
 def arc(j):
  while j%2:j=p[j]
  return j//2
 q=5 if n.startswith('L11a') else 3
 v=next(i for i in __import__('itertools').product(range(q),repeat=11) if i[0]==0 and any(i) and all((i[j]+i[arc(p[2*j])]-2*i[arc(2*j+1)])%q==0 for j in range(11)))
 print(n,v)
 for h in L.components():
  j=h.id();u=0;a=0;z=[]
  while True:
   if j%2==0:u=(2*v[arc(j+1)]-u)%q;a+=1;z.append(v[arc(j+1)])
   j=N[j]
   if j==h.id():break
  print(z,a,u)
