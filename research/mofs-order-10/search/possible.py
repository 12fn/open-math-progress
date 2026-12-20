from complete import X,add
from quot import kernel
def flip(x):
 return [v*(-1 if i//5 in [1,2] else 1) for i,v in enumerate(x)]
for p,q,d in [(4,6,1),(6,4,-1)]:
 L=[flip(x) for x in X[:4]+X[8:]+[add(X[p],X[q],d),add(X[p+1],X[q+1],d)]]
 for i in [0,10,20]:
    L.append([int(j in range(i,i+10) or i==20 and j%10<5)for j in range(20)])
 for v in kernel(L):print(v,sum(a*a for a in v))
 print()
