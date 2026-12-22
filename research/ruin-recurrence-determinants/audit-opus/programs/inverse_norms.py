# error bound e(u)<=phi(n+3)-phi(n) and inverse norms, exact, small laws
from own import *; import random
random.seed(3); w=[0]*4; mx8=F(0);mxH=F(0);mx9=F(0)
def invnorm(M):
    d=len(M); cols=[solve(M,[F(int(i==j)) for i in range(d)]) for j in range(d)]
    return max(sum(abs(cols[j][i]) for j in range(d)) for i in range(d))
for t in range(60):
    X=law(random.choice([1,2,5,8]),mustmin=0);Y=law(random.choice([1,3,6]),mustmin=0)
    a,b,c,e=eight(X,Y,16)
    X1,Y1=law(5,mustmin=1),law(4,mustmin=0)
    if t%2: X1,Y1=Y1,X1
    a9,b9,_=nine(X1,Y1,16); x,y=homog(X,16)
    for n in range(0,14):
        mx8=max(mx8,invnorm([[q[n+i]-q[n] for q in (a,b,c)] for i in (1,2,3)]))
        mx9=max(mx9,invnorm([[q[n+i]-q[n] for q in (a9,b9)] for i in (1,2)]))
        mxH=max(mxH,invnorm([[x[n],y[n]],[x[n+1],y[n+1]]]))
print('max inverse row-sum norms H,8,9:',float(mxH),float(mx8),float(mx9))
