# explicit t=1 designs, exact determinants vs P via a graph-free upper bound and (where known) exact P
import numpy as np
from fractions import Fraction as F
def leg(q):
    sq={x*x%q for x in range(1,q)}
    return [0]+[1 if x in sq else -1 for x in range(1,q)]
def paley(q):
    c=leg(q);H=np.ones((q+1,q+1),int)
    for i in range(q):
        for j in range(q):H[i+1,j+1]=c[(i-j)%q]-(i==j)
    assert (H@H.T==(q+1)*np.eye(q+1,dtype=int)).all();return H
def double(H):return np.block([[H,H],[H,-H]])
def det(A):
    A=[[int(x) for x in r] for r in A];n=len(A);p=1
    for i in range(n-1):
        assert A[i][i]>0
        for j in range(i+1,n):
            for k in range(i+1,n):A[j][k]=(A[i][i]*A[j][k]-A[i][k]*A[j][i])//p
        p=A[i][i]
    return A[-1][-1]
def ch(A,z):return det(z*np.eye(len(A),dtype=int)-A)
def order(m):
    if m==12:return paley(11)
    if m==4:return paley(3)
    if m==1:return np.ones((1,1),int)
    return double(order(m//2))
def design(p):
    a=1
    while 2*a<=p:a*=2
    u=3*a//2 if 2*p<3*a else 2*a
    H=order(4*u); H=H*H[0]; H=(H.T*H[:,0]).T
    X=(H[1:,1:4*p]<0).astype(int); return u,X
def bip(v,d):
    h=v//2;A=np.zeros((v,v),int)
    for i in range(h):
        for s in range(d):A[i,h+(i+s)%h]=A[h+(i+s)%h,i]=1
    return A
for p in (3,5,6,7,9,11,12,13):
    u,X=design(p);d=u-p;n=4*p-1;D=det(X.T@X);assert X.shape==(n+4*d,n) and D==4*p*u**n
    # rational upper bound for P: P=4 c_D(u), log c_D/u^4p <= -2pd/u^2; exp(-y)<=1/(1+y+y^2/2)
    y=F(2*p*d,u*u);UB=4*F(u)**(4*p)/(1+y+y*y/2+y**3/6)
    print('p',p,'u',u,'shape',X.shape,'t=1 r',4*d,'det/UB(P)',float(D/UB),end=' ')
    # P is min over ... use competitor bipartite d-regular graph only as an indication
    if d==1:
        P=4*(u*u-1)**(2*p);print('exact P',P,'det',D,D>P,float(F(D,P)))
    else:print('P for a bipartite competitor graph ratio',float(F(D,4*ch(bip(4*p,d),u))))
# p=5: n=19, r=4, d=1: exact  (paper Thm 5: check)
