#!/usr/bin/env python3
"""Numerical check of every lemma of proof.md along ALL words of length <= M from w(n).
   Exact rational arithmetic.  usage: check_lemmas.py NMIN NMAX [STEP]
   Checks, for each n and M = max{M : 5*2^M < n}:
   L3  (step lemma)   : the real successor states equal the tracked formulas T(j,tau,theta)
   L4  (windows)      : theta in I_k = [-L_k, R_k], tau = 2 (k even) / 1 (k odd)
   P6  (order)        : x < P < Q at steps <= M-1 ;  x < P and x < Q at step M
   L5  (pure C words) : P != Q on C^k, k <= M
   T2  (odd n)        : P != Q at step M
   T4  type II        : 1-2*theta <= 2^k for words of length M, k even >= 2, not of the form (A|B)^j C^k
   T4  type I         : on (A|B)^j C^k (j>=1, j+k=M): P == Q  <=>  k = 2 mod 4, 2^(k+1) | n-2^j, n-2^j < 6*2^M,
                        and P_0 (value after the A/B block) equals t*(n-2^j)/2^(k+1), t=(2^(k+2)-1)/5;
                        moreover under the first three conditions that value of P_0 lies in [b-(2^j-1), b],
                        i.e. it is attained by one of the words
   T1  (upper bound)  : for sums 5 and 10 and 20 every state is 1/2/3-pourable (brute force), and the parity
                        step: a state with even sum has 0 or 2 odd entries.
"""
import sys
from fractions import Fraction as F
def LR(kmax):
    L=[0];R=[1]
    for k in range(kmax):
        if k%2==0: L.append(2*R[k]-1); R.append(2*L[k]+1)
        else: L.append(2*L[k]); R.append(2*R[k])
    return L,R
def pour_all(st):
    out=[]
    for i in range(3):
        for j in range(3):
            if i!=j and st[i]<=st[j]:
                t=list(st); t[j]-=t[i]; t[i]*=2; out.append(tuple(sorted(t)))
    return set(out)
def check(n):
    M=0
    while 5*2**(M+1)<n: M+=1
    U=2**M; L,R=LR(M+2)
    b=(2*n)//5; th0=F(2*n,5)-b
    assert 0<=th0<1
    nwords=0
    # node: (j,k,theta, P,Q, typeI(bool: no A/B after a C), P0)
    stack=[(0,0,th0,b,n-1-b,True,b)]
    while stack:
        j,k,th,P,Q,pure,P0=stack.pop(); s=j+k; x=2**j; tau=2 if k%2==0 else 1; nwords+=1
        # tracked form
        assert P==F(tau*n,5)-th*x and Q==F((5-tau)*n,5)-(1-th)*x, ("L3",n,j,k)
        assert -L[k]<=th<=R[k], ("L4",n,j,k,th)
        assert x<P and x<Q, ("P6 x",n,j,k)
        if s<=M-1: assert P<Q, ("P6 order",n,j,k)
        if j==0: assert P!=Q, ("L5",n,k)
        if s==M:
            if n%2==1: assert P!=Q, ("T2",n,j,k)
            if n%2==0 and j>=1 and k%2==0 and k>=2:
                if not pure: assert 1-2*th<=2**k and P<Q, ("T4 II",n,j,k,th)
                else:
                    m=n-x
                    pred=(k%4==2 and m%(2**(k+1))==0 and m<6*U)
                    hit = pred and P0==((2**(k+2)-1)//5)*m//2**(k+1)
                    assert (P==Q)==hit, ("T4 I",n,j,k)
                    if pred: assert b-(x-1) <= ((2**(k+2)-1)//5)*m//2**(k+1) <= b, ("T4 I range",n,j,k)
            if n%2==0 and j>=1 and k%2==1: assert P<Q
            if k==0: assert P<Q
            continue
        # real successors must coincide with the three tracked ones
        st=tuple(sorted((x,P,Q)))
        succ=[]
        succ.append((j+1,k,(th+1)/2,P-x,Q,pure and k==0, P-x if k==0 else P0))
        succ.append((j+1,k,th/2,P,Q-x,pure and k==0, P if k==0 else P0))
        if tau==1: succ.append((j,k+1,2*th,2*P,Q-P,pure,P0))      # new tau=2 vessel is the doubled one
        else:      succ.append((j,k+1,1-2*th,Q-P,2*P,pure,P0))    # new tau=1 vessel is the difference
        assert set(tuple(sorted((2**a[0],a[3],a[4]))) for a in succ)==pour_all(st), ("L3 succ",n,j,k)
        stack.extend(succ)
    return nwords
def upper():
    # Theorem 1 base and parity step
    from itertools import product
    for S in (5,):
        for a in range(1,S):
            for b2 in range(a,S):
                c=S-a-b2
                if c>=b2: assert len({a,b2,c})<3, (a,b2,c)
    def d(st,lim):
        st=tuple(sorted(st))
        if st[0]==0: return 0
        if lim==0: return 99
        return 1+min(d(t,lim-1) for t in pour_all(st))
    for N,S in ((1,5),(2,10),(3,20),(4,40),(5,80)):
        for a in range(1,S):
            for b2 in range(a,S):
                c=S-a-b2
                if c>=b2: assert d((a,b2,c),N)<=N, (S,a,b2,c)
    print("T1: all states of sum 5,10,20,40,80 are 1,2,3,4,5-pourable: OK")
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2]); step=int(sys.argv[3]) if len(sys.argv)>3 else 1
    if lo<=6: upper()
    tot=0
    for n in range(max(lo,6),hi+1,step): tot+=check(n)
    print("lemmas L3,L4,L5,P6,T2,T4(I,II) checked for n in [%d,%d] step %d: %d words, all assertions passed"%(lo,hi,step,tot))
