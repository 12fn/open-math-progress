"""Lemmas 6 and 7 and the first steps of Section 5 on small words, with literal comparison of blocks.
Our own program, not a referee's. All binary words of length 11, all ternary words of length 7, and some longer ones."""
from itertools import product
from collections import Counter

def patterns(w, k, distinct):
    for b in range(1, len(w)//k+1):
        for i in range(len(w)-k*b+1):
            if len({w[j:j+b] for j in range(i, i+k*b, b)}) == (k if distinct else 1):
                return True
    return False

def period(w):
    return next(d for d in range(1,len(w)+1) if w[d:] == w[:-d])

def check(w, cnt):
    n = len(w)
    cnt['words'] += 1
    ks = [k for k in range(2,8) if not patterns(w,k,False)]
    rs = [r for r in range(2,8) if not patterns(w,r,True)]
    for k in ks:
        for r in rs:
            cnt['avoiders'] += 1
            for L in range(k*(r-1),n+1):
                for i in range(n-L+1):
                    u = w[i:i+L]
                    p = period(u)
                    assert 2*min(k,r)*p > L
                    cnt['period checks'] += 1
                    for j in range(i+1,n-L+1):
                        if w[j:j+L] == u:
                            cnt['packing ' + ('k<r' if k<r else 'k=r' if k==r else 'k>r')] += 1
                            assert 2*min(k,r)*(j-i)>L

    # All equal pairs, including those inside words with forbidden factors.
    for b in range(1,n//2+1):
        for i in range(n-2*b+1):
            for j in range(i+b,n-b+1,b):
                if w[i:i+b]!=w[j:j+b]:
                    continue
                for L in range(1,b+1):
                    for g in range(1,b-L+2):
                        marks = [t for t in range(0,n-L+1,g) if i<=t and t+L<=i+b]
                        assert marks
                        t = marks[0]
                        u = t+j-i
                        assert t-i<g and j<=u<=j+b-L
                        assert w[t:t+L]==w[u:u+L]
                        cnt['marks'] += 1
                        cnt['tight width'] += b==L+g-1
                        cnt['right endpoint'] += u+L==n
                        if 4*g<=L:
                            v=u-u%g
                            p=period(w[t:t+L])
                            occ=[x for x in range(v,min(v+g,n-L+1)) if w[x:x+L]==w[t:t+L]]
                            assert u in occ
                            if 4*p<=L:
                                # The second grid interval can extend to the left
                                # of the copy, so only test its common inner core.
                                assert period(w[v+g:v+L])==p
                                assert all((x-u)%p==0 for x in occ)
                                cnt['periodic bins'] += 1
                            else:
                                assert len(occ)==1
                                cnt['other bins'] += 1

for alpha,n in [(2,11),(3,7)]:
    totals=Counter()
    for w in product(range(alpha),repeat=n):
        check(w,totals)
    print(alpha,n,dict(sorted(totals.items())))
extras=Counter()
for word in tuple((("001"*(k-1)+"00")*3) for k in (5,6,7)) + ('0'*28,'01'*14,'001'*10,'00010001'*4,'00001000100010001','0100110101001101'):
    check(word,extras)
print('extra',dict(sorted(extras.items())))
# Enumerate every length-22 binary (4,5)-avoider by suffix pruning.
# Retain one representative per complement orbit.
def grow(w):
    if len(w)==22:
        yield w
        return
    for c in '01':
        v=w+c
        if any(len({v[len(v)-t*b:len(v)-(t-1)*b] for t in range(1,m+1)})==h
               for m,h in [(4,1),(5,5)] for b in range(1,len(v)//m+1)):
            continue
        yield from grow(v)
a=Counter()
for w in grow('0'):
    assert not patterns(w,4,False) and not patterns(w,5,True)
    a['words']+=1
    for L in range(16,23):
        for i in range(23-L):
            assert period(w[i:i+L])*8>L
            a['period checks']+=1
            for j in range(i+1,23-L):
                if w[i:i+L]==w[j:j+L]:
                    assert (j-i)*8>L
                    a['packing']+=1
print('4,5 length 22',dict(a))
