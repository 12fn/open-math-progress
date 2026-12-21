#!/usr/bin/env python3
"""Exact independent evidence check for CONJECTURES.md. No external dependencies."""
import json, math, sys
from pathlib import Path

def primitive(a):
    while a and a[-1]==0:
        a.pop()
    if not a:
        return []
    g=math.gcd(*a)
    return [i//g for i in a]

def polynomial(A,k,l,t):
    # Sample d^8 P(v) at the eight integers 0..7. d is a common denominator.
    d=4000*A
    j=d-4000
    w=40*k*A
    b=4*l*A
    c=t*A
    values=[]
    for v in range(8):
        r=d*v+2*w
        y=r*r+c*c*v*v
        e=(v-1)*r*r+4*(A-1)*(d*v+w)**2//A-(b*b+c*c)*v*v
        m=4*j*v*(d*y+w*w*r)
        values.append(m*m-(4*j+d*v)*m*e*r+4*j*y*e*e*d)
    # Newton interpolation by forward differences, times 7!.
    a=[0]*8
    basis=[1]
    for i in range(8):
        scale=math.factorial(7)//math.factorial(i)*values[0]
        for k,n in enumerate(basis):
            a[k]+=n*scale
        values=[r-l for l,r in zip(values,values[1:])]
        basis=[l-i*r for l,r in zip([0]+basis,basis+[0])]
    return primitive(a)

def negative_remainder(a,b):
    # Scale by a POSITIVE factor at each step.
    while len(a)>=len(b):
        z=len(a)-len(b)
        c=a[-1] if b[-1]>0 else -a[-1]
        a=[t*abs(b[-1]) for t in a]
        for i,v in enumerate(b):
            a[i+z]-=c*v
        a=primitive(a)
    return [-t for t in a]

def variations(v):
    nz=[i for i in v if i]
    return sum((x<0)!=(y<0) for x,y in zip(nz,nz[1:]))

def seven(a):
    if not a or not a[0]:
        raise ValueError('zero at left endpoint')
    if len(a)!=8 or any(x*y>=0 for x,y in zip(a,a[1:])):
        return False # necessary by Vieta
    b=primitive([i*a[i] for i in range(1,len(a))])
    seq=[a,b]
    while len(b)>1:
        a,b=b,negative_remainder(a,b)
        if not b:
            return False # repeated root
        seq.append(b)
    return variations([p[0] for p in seq])-variations([p[-1] for p in seq])==7

def verify(obj):
    if type(obj) is not list or len(obj)!=112:
        raise ValueError('slice count')
    n=0
    nonempty=0
    for A in (8,10,17,101):
        for k in (390,395):
            lo=[]
            for l in (320,370,400,425,440,450,460,470,480,490,520,560,600,660):
                row=obj[n]
                n+=1
                if (type(row) is not list or not all(type(t) is int for t in row)
                    or len(row) not in (3,5) or row[:3]!=[A,k,l]):
                    raise ValueError('slice header')
                lo.append(row[3] if len(row)==5 else 20681)
                if len(row)==5:
                    nonempty+=1
                    if not 20380<=row[3]<=row[4]<=20680:
                        raise ValueError('interval')
                for t in range(20380,20681):
                    actual=seven(polynomial(A,k,l,t))
                    if actual!=(len(row)==5 and row[3]<=t<=row[4]):
                        raise ValueError('slice mismatch '+str((A,k,l,t)))
            for threshold in set(lo)-{20681}:
                active=[i for i,y in enumerate(lo) if y<=threshold]
                if active[-1]-active[0]+1!=len(active):
                    raise ValueError('lower edge sublevel split')
    print('ACCEPT',n,'slices,',nonempty,'nonempty,',n*301,'points')
if __name__=='__main__':
    p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('slices.json')
    try:
        verify(json.loads(p.read_text()))
    except ValueError as e:
        sys.exit('REJECT: '+str(e))
