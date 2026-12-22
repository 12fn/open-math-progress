"""Finite portion of the uniform local inequalities, including tail comparisons."""
from verify import S,Q,fbox,need
import json,sys
from functools import lru_cache
@lru_cache(None)
def f(i,j):
    a,b=fbox(i,j)
    return Q(a,S),Q(b,S)
@lru_cache(None)
def c(i,r):
    return [(i-r)*a+r*b for a,b in zip(f(i,1),f(i,2))]

def check(d):
    m=d['last']
    need(m==50,'range')
    up,down,link,pend=[Q(d[k]) for k in
        ('endIncrementLower','otherDecrementLower','linkImprovementLower','pendantLossLower')]
    need(min(up,down,link,pend)>0,'sign')
    for i in range(3,m+1):
        if i<m:
            need(c(i+1,1)[0]-c(i,1)[1]>up,'end step')
            for r in range(2,i+1):
                need(c(i,r)[0]-c(i+1,r)[1]>down,'other step')
        need(f(1,i)[0]-f(1,2)[1]-f(2,i)[1]>pend,'pendant')
        for j in range(3,m+1):
            need(f(i,2)[0]+f(2,j)[0]-f(i,j)[1]>link,'link')
    from math import isqrt
    b=Q(isqrt(S*S//2),S)-1
    for i in range(3,m+1):
        need(f(i,2)[0]+b-f(i,m)[1]>link,'mixed tail')
    need(2*b-f(m,m)[1]>link and -f(1,2)[1]-f(m,2)[1]>pend,'tail')
    need(Q(989,1000)**2<Q(98,100) and Q(101,100)**2>Q(102,100),'square roots')
    need(Q(989,1000)/(Q(101,100)*Q(201,100))>Q(48,100),'A')
    need(Q(1,2)+Q(50,102)+1/(2*Q(101,100)*Q(201,100))>Q(123,100)
         and Q(50,98)+Q(1,2)+Q(1,4)<Q(127,100),'log derivative')
    need(Q(94,100)**2*Q(104,100)**3<1 and Q(48,100)*(1+Q(98,100)*Q(123,100))>1
         and 2*(Q(94,100)-Q(1,2))>Q(127,200),'derivative signs')
    print('finite evidence verified through degree',m)

if __name__=='__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'patterns.json') as stream:check(json.load(stream))
