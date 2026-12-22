"""Find convenient integral lower subsolutions for a shorter UA-only certificate."""
from fractions import Fraction as Q
from math import isqrt
def generate():
    D=10**7
    x=Q(33832,100000)
    ps=[0,D]+[int(D*sum(v*x**(h*n) for n,v in enumerate([0,1,1,2,4]))) for h in range(2,8)]
    r=[[0]*11]
    for k in range(1,8):
        z=[0,int(D*x**k)]
        for i in range(2,11):
            z.append(sum(z[i-h]*ps[k*h] for h in range(1,min(i-1,7//k)+1))//((i-1)*D))
        r.append(z)
    s=0
    for i in range(2,11):
        for j in range(1,11):
            w=D-1-isqrt(D*D*(i+j-2)//(i*j))+isqrt(D*D*(i+j-2)//(i+j))
            s+=w*sum(r[1][i-h]*r[h][j] for h in range(1,min(7,i-1)+1))
    print(ps,r,s/D**3)
    print([sum(r[i])-ps[i] for i in range(2,8)])
    return dict(p=ps,r=r)
if __name__=='__main__':
    generate()
