"""Exact check of the star sizes for clique parameter k = 1 to 300. Standard library only.

Each row of certificates/stars.json is k, l, h, p, a, b. The first three numbers after k say
that the roots l(k), u(k), p(k) of star-sizes.md lie between k+m/2^80 and k+(m+1)/2^80 for
m = l, h, p. The last two are the integer parts of the bounds L and U. Nothing is trusted:
every sign and bound is recomputed in fractions. Each row of "top" is k, s and the
same kind of bracket for the largest eigenvalue before and after the new edge.
"""
import hashlib
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

# SHA-256 of the 48 pairs in Table 2 of arXiv:2207.06218v1, sorted by k, one "k s" per line.
# The pairs are not copied here. See read_table2.py.
TABLE2_SHA256 = '8409f1daf08d5069adefc5b403caf804863b3b6ae962ec613748edf363ece886'
# The three pairs of that table that are top reversals.
MISSES = [(31,786),(61,3241),(69,4184)]

def fingerprint(pairs):
    text=''.join(f'{k} {s}\n' for k,s in sorted(pairs))
    return hashlib.sha256(text.encode()).hexdigest()

D=2**80

def require(condition):
    if not condition:
        raise ValueError("invalid certificate")

def endpoints(k,m):
    require(0<m<2*D)
    for j in (m,m+1):
        t=F(k*D+j,D)
        d=F(D+j,D)
        # d times the function Y of the text, a polynomial in t
        Y=(d-1)*t*(t+1)-d
        yield t,d,Y,Y*Y-d*d

def verify(cert, verbose=False):
    rows,top=cert['rows'],cert['top']
    require(len(rows)==300 and len(top)==5)
    require(all(type(z) is int for row in rows+top for z in row))
    winners=[]
    prev=None
    for index,(k,l,h,p,a,b) in enumerate(rows,1):
        require(index==k and l+1<h)
        bounds=[]
        for m,floor,low in [(l,a,True),(h,b,False)]:
            vals=[]
            for sign,(t,d,Y,B) in zip((-1,1),endpoints(k,m)):
                require(Y>d and B>0)
                require(sign*(B-t*d*(1 if low else d))>0)
                # The bounds below hold whatever the sign of S.
                vals.append((t,d,Y,B))
            (r,c,A,_),(u,e,H,_)=vals
            lo=A/e
            hi=H/c
            require(lo>1)
            left=r*r-u*u*lo/(lo*lo-1)
            right=u*u-r*r*hi/(hi*hi-1)
            require(floor<left<right<floor+1)
            bounds.append((left,right))
        (L,L1),(U0,U)=bounds
        # Compare successive widths, boundary shifts and deviations from B.
        m=F(isqrt(k*D*D),D)
        base=k*k-(k+F(1,2))*m
        dbase=base-(k+F(1,2))/D
        obs=[(U0-L1,U-L),(U0-base,U-dbase),(L-base,L1-dbase),(l,l+1),(h,h+1)]
        if prev:
            for j,peak in enumerate((1,2,5,1,1)):
                require(prev[j][1]<obs[j][0] if k<=peak else prev[j][0]>obs[j][1])
        if k==1: require(obs[1][0]>0)
        if k==5: require(obs[2][1]<0)
        prev=obs
        require(L1<U0)
        if k==31:
            require(F('785.9995725')<U0<U<F('785.9995735'))
        for sign,(t,d,_,_) in zip((-1,1),endpoints(k,p)):
            require(sign*((t-k)*(t-1)-1)>0 or (k==1 and sign==-1 and t==2))
        P=(k-1)**2-d**2
        Q=(k-1)**2-(d-F(1,D))**2
        if k<=5:
            require((a,b)==[(-2,0),(0,1),(2,3),(6,7),(12,13)][k-1])
            if k==1: require(Q==-4)
            if k==2: require(-2<P<Q<-1)
            if k==3: require(P<2<Q)
            if k==4: require(F("7.9")<U0 and Q<F("7.4"))
            if k==5: require(14<P<Q<15)
        require(Q<L if k<=3 else L1<7<P<Q<U0 if k==4 else U<P)
        require(U-L<1 if k>=4 else U0-L1>1)
        for s in range(max(0,a+1),b+1):
            if s<P: winners.append((k,s))
            else: require(s>Q)
    # Table 2 consists of all sizes found here for 8 <= k <= 76 and the three misses.
    good=[z for z in winners if 8<=z[0]<=76]
    require(len(good)==45 and not set(good)&set(MISSES))
    require(fingerprint(good+MISSES)==TABLE2_SHA256)
    require([(k,s) for k,s,_,_ in top]==MISSES+[(78,5391),(84,6282)])
    for (k,s,m,n),val in zip(top,('1.00000471','1.00022607','1.00017605',None,None)):
        require(m+1<n)
        for sign,(t,d,Y,B) in zip((-1,1),endpoints(k,m)):
            require(Y>d and t*t>s)
            require(sign*((t*t-s)*B-t*t*Y*d)>0)
            require(B>t*d*d)
            if val: require(abs(B/(t*d*d)-F(val))<F(1,2*10**8))
        for sign,(t,d,Y,_) in zip((-1,1),endpoints(k,n)):
            require(t*t>s and sign*((Y-d)*(t*t-s)-2*t*t*d)>0)
            require(2*t*d<t*t-s)
    require([z for z in winners if z[0]<8]==[(4,7),(5,13)])
    main=[pair for pair in winners if pair[0]>=8]
    require(len(main)==167 and main[0]==(8,40))
    require(all(z in main for z in [(77,5249),(80,5680),(82,5977)]))
    if verbose:
        print('Table 2: 45 bottom reversals, 3 top reversals',MISSES)
        print('k=1..7:',winners[:2])
        print('k=8..300:',len(main),main)

if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('certificates').joinpath('stars.json').read_text()),True)
