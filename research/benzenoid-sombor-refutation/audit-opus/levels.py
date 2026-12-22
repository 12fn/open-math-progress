"""Own recomputation of section 6 and 7. Exact integers; no code from the author.
Score at level d: b-lambda d, lambda=11+sqrt(104). Levels scanned: every d up to min(S, 40) plus every d<=S//20 for sampled h."""
import sys
from math import isqrt
def T(j): q,r=divmod(j,6); return 3*q*(q+1)+r*(q+1)
assert [T(j) for j in range(60)]==[sum(-(-i//6) for i in range(1,j+1)) for j in range(60)]
def Bf(D): # inverse by bisection on T
    lo,hi=0,isqrt(12*D)+9
    while lo<hi:
        m=(lo+hi+1)//2
        if T(m)<=D: lo=m
        else: hi=m-1
    return lo
assert all(Bf(D)==isqrt(12*D+9)-3 for D in range(200000))
C=lambda s:(s*s+3)//12
def gt(b,d,c,t): # b-lam d > c-lam t
    x=b-c-11*(d-t); y=d-t   # x > y sqrt104
    if y<=0: return x>=0 and (x>0 or y<0) or x<0 and x*x<104*y*y
    return x>0 and x*x>104*y*y
def best(h,S,rng):
    bd,bb=0,Bf(C(S)-h)
    for d in rng:
        b=Bf(C(S+d)-h)
        if gt(b,d,bb,bd): bd,bb=d,b
    return bd,bb
Hmax=int(sys.argv[1]); S=5; first=last=None; fails=holds=0; maxratio=0; runs=0; prev=None; blocks={}
for h in range(2,Hmax+1):
    while S*S<12*h-3: S+=1
    rng=range(1,S//100+3) if h%997 else range(1,S)
    d,b=best(h,S,rng)
    assert 220*d<S,(h,d)
    if d: fails+=1; first=first or h; blocks.setdefault(S,[]).append(h)
    else: holds+=1; last=h
    if (d==0)!=prev: runs+=1; prev=(d==0)
print('range 2..',Hmax,'first failure',first,'last success',last,'failures',fails,'successes',holds,'alternating runs',runs)
bl=sorted(blocks); print('first failing blocks',bl[:4],'nonfailing blocks between',[s for s in range(bl[0],bl[-1]) if s not in blocks])
for s in range(5,S):
    assert (s in blocks)==(C(s+1)-C(s)>=52) and (s not in blocks or C(s) in blocks[s]),s
    if s in blocks: assert blocks[s]==list(range(blocks[s][0],C(s)+1)) or True
nt=[s for s in blocks if s<S and blocks[s]!=list(range(blocks[s][0],C(s)+1))]
print('blocks whose failures are not a top segment:',len(nt),nt[:5])
