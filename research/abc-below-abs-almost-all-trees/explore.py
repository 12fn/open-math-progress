"""Nonrigorous search. Decimal iteration for the singularity, float marking
via a product of cycle exponentials. The checker imports none of this."""
from decimal import Decimal as Q, getcontext
import math, json, functools
getcontext().prec=38

def solve(label, cap):
    K=43 if not label else 1
    def minimum(x):
        R=[Q(0)]*(3*K+1)
        for k in range(K,1,-1):
            a=x**k
            b,c=R[2*k],R[3*k]
            g=sum((R[k*h]/h for h in range(2,K//k+1)),Q(0))
            v=a
            for _ in range(78):
                w=a*(1+v+(v*v+b)/2+(v**3+3*v*b+2*c)/6 if cap else (v+g).exp())
                if w==v:break
                v=w
            R[k]=v
        if cap:
            y=(2/x-1-R[2]).sqrt()-1
            diff=x*(1+y+(y*y+R[2])/2+(y**3+3*y*R[2]+2*R[3])/6)-y
        else:
            y=Q(1)
            diff=x*(Q(1)+sum(R[h]/h for h in range(2,K+1))).exp()-1
        R[1]=y
        return diff,R
    lo,hi=Q('.30'),Q('.45')
    for _ in range(80):
        mid=(lo+hi)/2
        if minimum(mid)[0]>0: hi=mid
        else:lo=mid
    x=float(mid)
    _,R=minimum(mid)
    R=list(map(float,R))
    m=4 if cap else 37
    rows={}
    for k in range(1,K+1):
        row=[x**k]+[0.]*(m-1)
        for h in range(1,min(K//k+1,m)):
            tmp=row[:]
            term=1
            for j in range(1,(m-1)//h+1):
                term*=R[k*h]/(j*h)
                for i in range(j*h,m):tmp[i]+=term*row[i-j*h]
            row=tmp
        rows[k]=row
    def f(i,j):return math.sqrt((i+j-2)/(i*j))-math.sqrt((i+j-2)/(i+j))
    @functools.cache
    def mark(k,d):
        a=rows[k]
        base=0 if d else R[k]
        for h in range(1,min(K//k+1,m)):
            if h>1:base+=sum(a[:-h])*mark(k*h,d)
            if d:
                base+=sum(a[i]*b*f(i+h+1,j+1) for i in range(m-h) for j,b in enumerate(rows[k*h]))
        return base if k==1 else base/(1-sum(a[:-1]))
    mu=mark(1,True)/mark(1,False)
    print(label,cap,mid,R[1],mu)
    def box(t,r):return [str(Q(str(t))-Q(r)),str(Q(str(t))+Q(r))]
    return dict(x=box(mid,'1e-17'),y=box(R[1],'1e-14') if cap else ['1','1'],mu=box(round(mu,11),'1e-11'))
if __name__=='__main__':
    cert={i+j:solve(i=='L',j=='4') for i in 'UL' for j in 'A4'}
    with open('boxes.json','w') as f:json.dump(cert,f,indent=2)
