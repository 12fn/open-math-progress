import numpy as np
from rows import qmat, evaluate
from general import online, prophet
rng=np.random.default_rng(5)
for k in (2,3,4):
  for _ in range(5):
    R=int(rng.integers(2,6)); u=rng.random((R,k-1)); q=qmat(u,k)
    A,D=evaluate(q,k)
    a=np.zeros(k+2); a[1]=1; offers=[]
    for i in range(R):
        offers.append([(a[l], q[i,l]-q[i,l-1]) for l in range(1,k+1)])
        new=a.copy()
        for j in range(1,k): new[j+1]=a[j+1]+q[i,j]*(a[j]-a[j+1])
        a=new
    offers=offers[::-1]
    J=1e7; full=offers+[[(J,1/J),(0.0,1-1/J)]]
    V=online(full,k); P=prophet(full,k)
    print(k,R, abs(V-A), abs(P-D))
