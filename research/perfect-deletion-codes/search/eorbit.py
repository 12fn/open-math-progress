from itertools import product,combinations
for q in [10,15,20,25,30]:
 if q%2:continue
 for h in [10]:
  for m in [10]:
   E=5*m-h//2-5
   if E<=0 or E%5:continue
   W={}
   for w in product(range(q//5),range(q),range(q),range(q),range(q)):
    A=set(combinations(w,2))
    b={(a%(q//5),c%(q//5),(c//(q//5)-a//(q//5))%5) for a,c in A}
    if len(b)!=len(A):continue
    if any(i>=h//5 and (i,i,0) in b for i in range(q//5)):continue
    W[frozenset(b)]=w
   if m!=10:continue
   from collections import defaultdict
   T=defaultdict(list)
   def miss(b):return frozenset((j,i,-d%5) for i,j,d in b)-b
   for b,w in W.items():T[miss(b)].append((b,w))
   for b,w in W.items():
    rev=frozenset((j,i,-d%5) for i,j,d in b)
    for c,v in T[miss(rev)]:
     if c&b or len(c|b)!=(2*E+h)//5 or not rev<=c|b:continue
     a=b|c
     if any((j,i,-d%5) not in a for i,j,d in a):continue
     if any(((i,i,0) in a)!=(i<h//5) or sum(x==i for x,y,d in a)%2 for i in range(q//5)):continue
     print(q,h,m,w,v);quit()
   print(q,h,m,'no',flush=True)
