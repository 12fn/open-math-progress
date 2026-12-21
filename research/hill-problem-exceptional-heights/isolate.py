from diagram import *
import sys

def rng(l,h):return B(-bound(-l),bound(h))
def sign(poly,x):return poly.value(box(x)).sign()
def isolate(v,l,h):
    d=v.diff()
    found=[]
    def split(a,b):
        if v.value(rng(a,b)).sign():return
        s=sign(v,a);t=sign(v,b)
        if s*t and d.value(rng(a,b)).sign():
            if s!=t:
                for j in range(40):
                    mid=(a+b)/2; r=sign(v,mid)
                    if r==s:a=mid
                    elif r==t:b=mid
                    else:
                        if sign(v,(a+mid)/2)==s:a=(a+mid)/2
                        if sign(v,(b+mid)/2)==t:b=(b+mid)/2
                found.append((a,b,s))
            return
        assert b-a>Q(1,2**45),(a,b,v.value(rng(a,b)),d.value(rng(a,b)))
        mid=(a+b)/2
        split(a,mid);split(mid,b)
    split(l,h)
    return found
def parameter(i,x):
    mode,l,h,n,k=list(slabs())[i]
    return (l+h+x*(h-l))/2
def height3(i,x):
    p=parameter(i,x)
    return 2*p*p if i<5 else 2/p
