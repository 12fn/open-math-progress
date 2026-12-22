"""Finite proof of infinite residue classes from the AFG loop.
The entries of each cut pair are its intercept and slope in m.
"""
from math import gcd

def cuts(k,r):
    b=pow(r,-1,k)
    b=min(b,k-b)
    eps=1 if (b*r+1)%k==0 else -1
    c=(b*r+eps)//k
    a=r//k
    # Include enough period translates of each of the four boundaries.
    out=[]
    for j in range(k):
        for u in range(k+1):
            for x,y in [(0,0),(a,2),((r-a+1)//2,k-1),(r-2*a,2*k-4)]:
                out.append((x+u*r-j*c, y+2*k*u-2*j*b))
    return b,c,out

def test(k,r):
    b,c,lines=cuts(k,r)
    # Find a tail on which every consecutive gap has nonnegative slope
    # and is either fixed or at least 3 (both parities represented).
    m0=1
    while True:
        order=sorted(set(lines),key=lambda z:(z[0]+m0*z[1],z[1]))
        if all(t>=s and (t==s or y-x+(t-s)*m0>=3)
               for (x,s),(y,t) in zip(order,order[1:])):break
        m0+=1
    assert all(y%2==0 for x,y in order)
    B=(k+b-1)//b
    B+=int((B+r)%2==0)
    tail=[]
    peak=0
    for m in range(1,m0+2):
        n=2*k*m+r
        t=2*b*m+c
        a=n//k
        assert abs(t*k-b*n)==1 and 0<t*2<n
        A=list(range(0,3*a,3))+list(range(3*a,n,2))
        P=A+sorted(set(range(n))-set(A),reverse=True)
        S=[2*sum(P[(i+j*t)%n] for j in range(k))-k*(n-1) for i in range(n)]
        peak=max(peak,max(map(abs,S)))
        if m<m0:continue
        pts=[x+y*m for x,y in order if 0<=x+y*m<=n]
        assert pts[0]==0 and pts[-1]==n
        data=[]
        for L,R in zip(pts,pts[1:]):
            for start in (L,L+1):
                if start<R:
                    end=R-1-((R-1-start)%2)
                    data.append((S[start],S[end]))
        tail.append(data)
    assert tail[0]==tail[1]
    return peak-B,m0

if __name__=='__main__':
    for b in (2,3,4):
        for k in range(2*b+1,6*b,2):
            if gcd(b,k)>1:continue
            for r in range(1,2*k):
                if b*r%k in (1,k-1):
                    gap,m=test(k,r)
                    assert gap>=0 and gap%2==0
                    if r%2==0: assert gap<=2
                    if r%2 and k%(2*b)==1: assert gap==0
                    print(b,k,r,gap,m)
