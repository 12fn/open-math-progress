#!/usr/bin/env python3
"""Checks the explicit winning move of proof.md (Lemma 3) on every odd-length word of length <= L,
working on run-length vectors only (no game search): the chosen move must give an even word whose
score min(p+q,k) is even.  Also checks Lemma 2 (each peel lowers the score of an even word by 1).
Stdlib only.  Usage: check_strategy.py L"""
import sys, itertools
def pq(a):
    k=len(a)//2; p=0
    while p<k and a[2*p]==1 and a[2*p+1]%2==1: p+=1
    q=0
    while q<k and a[2*k-1-2*q]==1 and a[2*k-2-2*q]%2==1: q+=1
    return p,q,k
def score(a):
    p,q,k=pq(a); return min(p+q,k)
def dele(a,i):
    """delete one letter from run i (0-based) of run vector a; returns new run vector"""
    a=list(a)
    if a[i]>=2: a[i]-=1; return a
    if i==0: return a[2:]
    if i==len(a)-1: return a[:-2]
    return a[:i-1]+[a[i-1]+a[i+1]]+a[i+2:]
def mirror(a): return list(reversed(a))
def move(a):
    """the run index chosen by Lemma 3 for an odd word a"""
    p,q,k=pq(a); s=p+q; m=k-s
    assert m>=1
    b=a[2*p:2*k-2*q]; lo=2*p; hi=2*k-2*q-1      # middle block, run indices lo..hi
    if m==1:
        x,y=b
        if s%2==0:
            if x==1: return lo
            if y==1: return hi
            return lo if x>=3 else hi
        if x==1 or y==1: return hi if x==1 else lo  # reduce the even run
        if x==2: return lo
        if y==2: return hi
    if s%2==1:
        if p>=1: return lo-1          # last run of the left chain
        return hi+1                   # first run of the right chain
    # s even, m>=2: work on the first pair of the middle block
    b1,b2=b[0],b[1]
    if b1>=3: return lo
    if b1==2: return lo if b2%2==0 else lo+1
    # b1==1, b2 even: delete b1 or reduce b2, whichever gives even score
    for i in (lo,lo+1):
        if score(dele(a,i))%2==0: return i
    raise AssertionError(a)
def main(L):
    n_odd=n_even=0
    for l in range(1,L+1):
        for nr in range(2,l+1,2):
            # compositions of l into nr parts
            for cuts in itertools.combinations(range(1,l),nr-1):
                a=[y-x for x,y in zip((0,)+cuts,cuts+(l,))]
                if l%2:
                    i=move(a); c=dele(a,i)
                    assert sum(c)%2==0 and score(c)%2==0,(a,i,c)
                    n_odd+=1
                else:
                    p,q,k=pq(a); s=score(a)
                    assert (s==0)==(p==0 and q==0)
                    if p>=1: assert score(a[2:])==s-1,a
                    if q>=1: assert score(a[:-2])==s-1,a
                    n_even+=1
    print("odd words checked (Lemma 3 move lands on even length, even score):",n_odd)
    print("even words checked (Lemma 2: every peel lowers the score by exactly 1):",n_even)
if __name__=="__main__": main(int(sys.argv[1]))
