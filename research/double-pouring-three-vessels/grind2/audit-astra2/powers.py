"""Re-solve all affine exponent tests using inverse powers. No checker imports."""
from math import gcd,lcm
from functools import cache
from data import records,data
from collections import defaultdict
@cache
def orbit(h):
    v=1
    p=[]
    while True:
        p.append(v)
        v=v*pow(16,-1,h)%h
        if v==1:return p
def formula(e,entry,row,ex):
    A,B,mu=entry
    _,_,a,p,d=row
    S=4**(e-2)
    # q/Bchain = n/U = A/S + B * 2^-mu * 16^-t.
    options=set()
    bymod=defaultdict(set)
    if p:
        for h,b in ex:
            if gcd(h,b)==1:bymod[h].add(b)
    else:bymod[a].add(0)
    for h,group in bymod.items():
        vals=[(A*pow(S,-1,h)+B*pow(2,-mu,h)*v)%h for v in orbit(h)]
        holds=[(v in group)==bool(p) for v in vals]
        # Compress the entire Boolean membership pattern.
        for step in range(1,len(holds)+1):
            if len(holds)%step==0 and holds==holds[:step]*(len(holds)//step):
                options.update((r,step) for r in range(step) if holds[r])
                break
    return sorted(options)
def solve(clauses,x=0,m=1,stop=None):
    # Branch on distinct progressions after substitution t=x+m*j.
    global calls
    calls+=1
    if stop is not None and x>=stop:return
    shortest=None
    keep=[]
    for clause in clauses:
        lifts=set()
        for r,p in clause:
            g=gcd(p,m)
            if (r-x)%g:continue
            q=p//g
            if q==1:break
            y=x+m*(((r-x)//g*pow(m//g,-1,q))%q)
            if stop is None or y<stop:lifts.add((y,m*q))
        else:
            if not lifts:return
            keep.append(clause)
            if shortest is None or len(lifts)<len(shortest):
                shortest=lifts
                selected=len(keep)-1
    if shortest is None:return x
    del keep[selected]
    for r,p in sorted(shortest):
        hit=solve(keep,r,p,stop)
        if hit is not None:return hit

if __name__=='__main__':
    rows=defaultdict(list)
    for e,f,i,row,ex in records():
        if e:rows[e,i].append((row,ex))
    gap=data(10)['REMAINING']
    for e in range(4,11):
        calls=0
        cases=data(e)['CASES']
        for i,abc in enumerate(cases):
            group=[formula(e,abc,*args) for args in rows[e,i]]
            if e!=10 or i not in gap:
                assert solve(group) is None,(e,i)
                continue
            found=set()
            for k in range(630):
                t=solve(group,k,630)
                if t is None:continue
                assert t%630==k and all(any((t-r)%p==0 for r,p in c) for c in group)
                assert solve(group,k,630,2**80) is None
                # Re-test this exact t directly, without the compressed
                # exponent clauses. All three cases have slope 5.
                A,B,mu=abc
                assert A==5*65536 and B%1024==0
                for row,ex in rows[e,i]:
                    a,p=row[2:4]
                    def value(mod,b):
                        return ((5-b)*pow(2,4*t+mu-10,mod)+B//1024)%mod
                    if p:assert any(not value(h,b) and gcd(h,b)==1 for h,b in ex)
                    else:assert value(a,0)
                found.add(k)
                print('case',i,'t mod 630',k,'M mod 2520',4*k+abc[2],'no lift below 2^80, compatible t',t,flush=True)
            print('additional unbounded exclusions',i,sorted(gap[i]-found),flush=True)
            assert found<=gap[i]
        print('e',e,'cases',len(cases),'calls',calls,flush=True)
