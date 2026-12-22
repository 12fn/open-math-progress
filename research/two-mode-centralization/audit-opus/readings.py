import numpy as np
from fam import *
for n0,n1 in ((3,7),(3,20),(3,200),(4,40)):
    print((n0,n1))
    for f in (H,T2):
        M,d=gram(f(n0,n1),n0);w,V=np.linalg.eigh(M);l=np.sqrt(w[-1]);a=np.abs(V[:,-1]);
        B=np.zeros((n0,n1))
        for j,s in enumerate(f(n0,n1)):
            for i in s:B[i,j]=1
        b=B.T@a/l;N=n0+n1
        o={}
        for nm,g in (("mode-l2",lambda x:np.linalg.norm(x)),("mode-max",np.max),("mode-sum",np.sum)):
            A,Bb=a/g(a),b/g(b);o[nm]=N*A[0]-A.sum()-Bb.sum()
        y=np.r_[a,b]/np.sqrt(2);C=N*y[0]-y.sum()
        o["|y|=1"]=C;o["|y|=sqrt(lam)"]=C*l**.5;o["|y|=lam"]=C*l;o["/n0+n1-1"]=C/(N-1)
        print("  ",f.__name__,{k:round(float(v),5) for k,v in o.items()})
