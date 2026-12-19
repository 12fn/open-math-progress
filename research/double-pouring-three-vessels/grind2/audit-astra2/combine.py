"""Combine phase.cpp output. Use a sweep of closed intervals and compare
extremal intercepts of adjacent slopes before discarding any choices."""
from fractions import Fraction as F
from collections import defaultdict
from data import data
from math import gcd
from itertools import groupby
import sys

def numbers(f):
    with open(f+'.dat') as file:
        for line in file:yield tuple(map(int,line.split()))
def merge(intervals):
    out=[]
    for l,r in sorted(intervals):
        if out and l<=out[-1][1]:
            out[-1]=(out[-1][0],max(r,out[-1][1]))
        else:out.append((l,r))
    return out
def intersects_all(regions):
    ends=[]
    for r in regions:
        if not r:return False
        for l,u in r:ends.extend([(l,-1),(u,1)])
    count=0
    for _,v in sorted(ends):
        count-=v
        if count==len(regions):return True
    return False
def joint(choices,U):
    lists=[x for x,y in choices]
    bands=[y for x,y in choices]
    allpairs=set.union(*lists)
    offsets=defaultdict(list)
    for x,b in allpairs:offsets[x].append(b)
    slopes=sorted(offsets)
    for x,y in zip(slopes,slopes[1:]):
        assert x*U+max(offsets[x])<y*U+min(offsets[y])
    assert not intersects_all(bands)
    for x,b in allpairs:
        lo=x+min(0,F(b,U))
        hi=x+max(0,F(b,U))
        if all((x,b) in exact or any(r>=lo and l<=hi for l,r in intervals)
               for exact,intervals in choices):yield x,b
early={(e,c):set(bad) for e,c,*bad in numbers('early')}
for (e,c),bad in early.items():
    a=1<<(e-2)
    allowed=set(range(1,a,2))-bad
    print('early',e,c,'allowed',len(allowed),'forbidden',len(bad),sorted(allowed) if e==9 else '')
opt=list(numbers('choices'))
caps=dict(numbers('caps'))
# Group leaves by e (output is in e,C,mu,j,l order).
for e,ls in groupby(numbers('leaves'),key=lambda row:opt[row[0]][0]):
    a=2**(e-2); M=[30,35,36,37,38,44,45][e-4]; U=1<<M
    pieces=defaultdict(set);bands=defaultdict(set)
    for i,y,z,off,W,E in ls:
        _,q,mu,c,h=opt[i]
        if not E and e<10 and not y*U%(4*a*a*z):
            if (off*W-4*a*q*z)%(4*a*a*z):continue
            if (y*2**(M+(mu-M)%4)+off*W-4*a*q*z)%(5*z):continue
        x=F(y,z); b=F(off*W,z)
        if E:
            R=F(E,abs(z))
            bands[i].add((x-R+min(0,b/U),x+R+max(0,b/U)))
        elif e>=6 and b.denominator==1 and U%x.denominator and x.denominator.bit_count()>1:continue
        elif e==10 and not U%x.denominator and b.denominator!=1:continue
        else:pieces[i].add((x,b))
    groups=defaultdict(list)
    for i,(v,q,mu,c,h) in enumerate(opt):
        if v!=e:continue
        b=(4*c*q+h)//5
        if e>=6:assert b*pow(q,-1,a)%a not in early[e,c]
        if e==5:assert (b-q)%8
        if e==4:assert (h-3*q)%20==0
        pieces[i].update((F(5),F(d)) for d in range(4*a*q,caps[i]+1,20*a*a))
        groups[q,mu].append((pieces[i],merge(bands[i])))
    expect=set(data(e)['CASES'])
    if e==4:expect.update([(80,16,0),(80,16,2),(88,16,0),(88,16,2),(84,16,1)])
    got={(x*a*a,b,mu) for (q,mu),options in groups.items() for x,b in joint(options,U)}
    print('e',e,'phases',len(groups),'exact',sum(map(len,pieces.values())),'positive intervals',sum(map(len,bands.values())),
          'simultaneous',len(got),'omitted',expect-got,'extra',got-expect,flush=True)
    if e==5:
        pairs=set.union(*pieces.values())
        slopes=sorted({x for x,b in pairs})
        print('e=5 distinct',len(pairs),'minimum gap',min(y-x for x,y in zip(slopes,slopes[1:])),
              'max abs intercept',max(abs(b) for x,b in pairs))
    assert got<=expect and (got==expect or e==4)
assert e==10 and len(opt)==len(caps)
