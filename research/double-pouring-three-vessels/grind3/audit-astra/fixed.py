"""Concrete M-safety. No orbit, cut, cone intersection or CRT over exponents.
Use Python integers, with geometric suffixes from inverse.cpp. A possible
failure is an overapproximation. A pass proves safety at the actual depth.
"""
from cases import *
from struct import iter_unpack
from functools import lru_cache
from collections import Counter

def v(x):return (x&-x).bit_length()-1

def read_bank():
    generic=defaultdict(set)
    early=defaultdict(set)
    origin=defaultdict(set)
    with open(Path(__file__).with_name('inverse.bin'),'rb') as f:
        for s,i,o,u,b,w in iter_unpack('=6i',f.read()):
            if i==0:
                assert not w
                if 0<-u<b: origin[s].add((o,-u,b))
            if (s<=8 and i<=204) or (s<=10 and i<=102):
                generic[s].add((i,o,u,b,w))
            if w and 3<=v(b)-v(w)<=12 and 10*i<=1<<(v(b)-v(w)):
                early[s,v(b)-v(w)].add((i,o,u,b,w))
    return {s:sorted(bank) for s,bank in generic.items()},early,origin
generic,early,origin=read_bank()

def sufficient(M,n,a,b):
    assert 0<a and 0<b<n-a and M>=0
    e=v(n)
    assert n>>e>a
    power=(a==1<<(e-2) if e>=11 else False) and e in (11,12)
    if power:assert b&1 and M>=40+e
    assert power or a&1
    if not power:assert a<=511 and n>5<<M
    else:assert 5<<M<n
    for j in range(M+1):
        J=1<<j
        x=a*J
        S=n-x
        if S<2:break
        mod=gcd(a,S)
        step=a//mod
        si=pow(S//mod,-1,step)
        for k in range(M-j+1):
            l=M-j-k; T=1<<k
            bound=T*(J-1)
            # x=aJ, y=T*b0-m*S-a*W with 0<=W<=bound.
            # Solve the actual equality for W; check digit attainability
            # inside the resulting (short) progression of m's.
            def possible(y):
                for b0 in (b,n-a-b):
                    h=T*b0-y
                    if h%mod: continue
                    lo=max(0,-((a*bound-h)//S));hi=min(T-1,h//S)
                    if hi<lo:continue
                    first=lo+(h//mod*si-lo)%step
                    for m in range(first,hi+1,step):
                        W=(h-m*S)//a
                        if digits(j,k,m,W):return True
                return False
            if (x<S and possible(x)) or (S%2==0 and possible(S//2)):
                return False
            if l==0 or x<=1:continue
            # Does either label have any chance to reverse?
            cap=min(S,x)-1
            if not any(max(0,-((cap+a*bound-T*c)//S))<=min(T-1,(T*c-1)//S)
                       for c in (b,n-a-b)):continue
            if power:
                assert l<=15 and (k<e-2 or l<=10)
                if k<e-2:
                    # v*Y=wn-ux. ord2(Y)=k, ord2(v)<=l+1.
                    assert k+l+1 < v(x)
            else:assert l<=10 and (l<=8 or a<=255)
            candidates=set()
            for s in range(1,l+1):
                X=x<<(s+1)
                if X<n:
                    for high,num,den in origin[s]:
                        if x%den==0: candidates.add(x//den*num)
                    continue
                if power:
                    assert k<e-2
                    bank=early[s,e-k]
                else:
                    bank=generic[s]
                for i,o,u,den,w in bank:
                    if i*n>X:
                        if power:continue
                        break
                    if o*n<X:continue
                    num=w*n-u*x
                    if 0<num<=den*cap and num%den==0:candidates.add(num//den)
            if any(possible(y) for y in candidates if y<=cap):return False
    return True

def digits(j,k,m,W):
    # Peel LOW weights first. For given next maximum mesh, all future
    # digits are in the same closed dyadic interval. If a low bit is set,
    # the mesh must already have shrunk by that index. This supplies a
    # second necessary interval bound before visiting children.
    @lru_cache(None)
    def visit(j,g,w):
        size=1<<g
        L=m//size*size
        cap=(1<<j)-1
        if not L*cap<=w<=(L+size)*cap:return False
        if not j or not g:return True
        if w:
            z=v(w)
            if z<j and z<g:
                before=(1<<z)-1
                rest=cap-before
                base=m>>z<<z
                low=before*L+rest*base
                if not low<=w<=low+before*size+(rest<<z):return False
        for f in range(g,-1,-1):
            x=m>>f<<f
            for value in (x,x+(1<<f)):
                if (w-value)%2==0 and visit(j-1,f,(w-value)//2):return True
        return False
    res=visit(j,k,W)
    visit.cache_clear()
    return res

def tests():
    # Confirm that the overapproximation never certifies any of these
    # pourable triples; in particular include failures at the final depth.
    from small import reaches_zero
    rng=Random(71717); counts=Counter()
    for M in range(3,9):
        for _ in range(120):
            n=rng.randrange((5<<M)+1,(28<<M)//5,2)
            a=rng.randrange(1,min(n//2,30),2)
            b=rng.randrange(1,n-a)
            exact=reaches_zero((a,b,n-a-b),M+1)
            ok=sufficient(M,n,a,b)
            assert not (ok and exact),(M,n,a,b)
            counts['certified' if ok else 'pourable' if exact else 'inconclusive']+=1
    print('Small forward controls',dict(counts),flush=True)
    tally=Counter()
    for name,row in odd_cases():
        assert sufficient(*row),(name,row)
        tally[name]+=1
    print('Fixed depths, uniform witnesses',sum(tally.values()),dict(tally),flush=True)
    for name,choices in power_groups():
        for i,row in enumerate(choices,1):
            if sufficient(*row):break
        else:raise AssertionError((name,choices))
        tally[name]+=1
        tally[name+' trials']+=i
        if tally[name]%20==0: print(name,tally[name],tally[name+' trials'],'tried',flush=True)

if __name__=='__main__':tests()
