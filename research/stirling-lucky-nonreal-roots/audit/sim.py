import random,math,sys
from statistics import mean,pvariance
random.seed(12345)
def X(n):
    s=bytearray();c=0;r=random.random;ins=0
    for i in range(1,n+1):
        j=int((2*i-1)*r()); s[j:j]=b'\1\1'; f=s.find(1); s[f]=0; c+=(f==j)
    return c
v=3*math.log(2)-2; mu=1-math.log(2)
for n,R in((1000,20000),(10000,4000),(40000,800)):
    x=[X(n) for _ in range(R)]; m=mean(x); V=pvariance(x); z=[(a-m)/math.sqrt(V) for a in x]
    print(n,R,'mean-mu n %.3f +- %.3f'%(m-mu*n,math.sqrt(V/R)),'var/(vn) %.4f +- %.4f'%(V/v/n,math.sqrt(2/R)*V/v/n),'skew %.3f kurt %.3f'%(mean(a**3 for a in z),mean(a**4 for a in z)),flush=True)
