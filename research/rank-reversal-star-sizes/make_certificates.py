"""Writes certificates/stars.json (bisection in fractions) and certificates/graphs.json
(from the formula for the gap). An optional argument names another output folder."""
from fractions import Fraction as Q
import json
import sys
from pathlib import Path

def values(k,t):
    y=t*(t-k/(t-k+1))-1
    return y, (y*y-1)/t
def search(k, predicate):
    a,b=0,2**80*2
    while b-a>1:
        m=(a+b)//2
        if predicate(k+Q(m,2**80)): b=m
        else: a=m
    return a

def row(k):
    def boundary(t,low):
        y,x=values(k,t)
        return y>0 and x>(1/(t-k+1) if low else 1)
    l=search(k,lambda t:boundary(t,True))
    h=search(k,lambda t:boundary(t,False))
    p=search(k,lambda t:(t-k)*(t-1)>1)
    def size(m):
        t=k+Q(m,2**80)
        y,x=values(k,t)
        return t*t-t*y/x
    return [k,l,h,p,size(l)//1,size(h)//1]
def exception(k,s):
    def high(t):
        y,x=values(k,t)
        return y>1 and x*(t*t-s)>t*y
    m=search(k,high)
    n=search(k,lambda t:values(k,t)[0]>1+2*t*t/(t*t-s))
    return [k,s,m,n]
def certificate():
    for i in range(1,13):
        for n in ([0] if i==1 else [1,5,24]):
            counts=[1]*(i-1)+[1 if i==1 else n]
            row=[0]*(i+2)
            for j,coef in enumerate(counts):
                row[j]+=coef
                row[j+1]-=2*coef
                row[j+2]+=coef
            yield [i,n,row]

if __name__=='__main__':
    out=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificates')
    with open(out/'stars.json','w') as f:
        json.dump(dict(rows=[row(k) for k in range(1,301)],top=[exception(*z) for z in [(31,786),(61,3241),(69,4184),(78,5391),(84,6282)]]),f)
        f.write('\n')
    with open(out/'graphs.json','w') as f:
        json.dump(list(certificate()),f)
        f.write('\n')
