"""Stress tests of hand inequalities, small cases and prior numerical remarks."""
from itertools import permutations, product
from collections import Counter
from fractions import Fraction as F
from large import safe,brute
from extra import residual
from phases import hand4

def possibilities(t,cap,beta,K):
    for k in range(K+1):
        T=1<<k
        for c in [beta,1-beta]:
            center=int(T*c)
            for m in range(max(0,center-1),min(T,center+3)):
                for more in (0,1):
                    z=(T*c-m)*5*2**more/cap
                    if -F(m,T)<z<1+F(1-m,T):
                        yield k,c,m,more

for p in (3,5,7):
    t=p.bit_length()-1
    beta={3:F(2,5),5:F(1,3),7:F(19,48)}[p]
    possible=list(possibilities(t,F(p,1<<t),beta,128))
    assert all(more==0 for k,c,m,more in possible)
    rows=set()
    for coeff in permutations([-1,0,1]):
        for moves in product(permutations(range(3),2),repeat=t-1):
            r=list(coeff)
            for i,j in (*moves,(1,0)):r[i]+=r[i]-r[j]
            if r[1]-r[2]==p:rows.add((r[0]-r[2],-r[2]))
    assert rows=={3:{(-1,0),(1,1)},5:{(-3,0),(3,3),(-1,0),(1,1)},7:{(-1,0),(1,1)}}[p]
    print('p',p,'reversals',possible,'rows',sorted(rows))
    count=0
    for k,c,m,_ in possible:
        T=1<<k
        x=F(p,T<<t)
        for u,w in rows:
            # Need 0<y<x and m*x + (Tc-m)*nu - T*x <= y <= m*x + (Tc-m)*nu.
            # Clip the line y=(w nu-u x)/p against these four half-planes.
            lo,hi=F(5),F(28,5)
            A,B=F(w,p),-u*x/p
            for slope,constant in [(A,B),(-A,x-B),(A-T*c+m,B+(T-m)*x),(T*c-m-A,m*x-B)]:
                if slope>0:lo=max(lo,-constant/slope)
                elif slope<0:hi=min(hi,-constant/slope)
                elif constant<0:hi=lo-1
            if lo<=hi and lo<F(28,5) and hi>5:count+=1
    print('necessary combinations',count)
    assert count<p-1

for t in range(2,129):
    R=4*((t+3)//4)
    for cap,beta in [(F(5,3),F(1,3)),(2-F(1,2**t),F(2,5)-F(1,15<<R))]:
        possible=list(possibilities(t,cap,beta,R+20))
        assert all(not more for k,c,m,more in possible)
        if cap==F(5,3):assert possible==[(0,beta,0,0)]
        else:
            assert all(k in (0,1) or k%4==3 and k<R for k,c,m,_ in possible)
            assert len(possible)<=3+R//2
print('bounds on phase counts through t=128 OK')

def prop3(n,U):
    return 4*n>21*U and (n-2*U)%3==0 and n%5 not in (0,U%5)
for M in range(3,257):
    U=2**M
    if M>=8 and not M%2:assert (5*U+64)%24==0 and 5*(5*U+64)<28*U
    if M>=12:
        if M%2:
            assert (5*U+8)%3==0 and prop3(11*U//2+8,U)
        if M%4==0:assert prop3(21*U//4+8,U)
    for A,B,u in hand4:
        if M>=30 and M%4==u:
            n=A*U//16+B
            if A==80:assert n%3==0
            else:assert prop3(n,U)
print('hand replacements and 5U+64 through M=256 OK')
by_m=Counter()
sums=Counter()
for M in range(3,15):
    U=2**M
    for n in range(5*U+1,25*U//4):
        if residual(M,n):
            by_m[M]+=1
            if 5*n<28*U:sums[M]+=1
            if n%8:
                assert n in [5*U+2,5*U+4,11*U//2+4]
                if 5*n<28*U:assert n%3==0 or prop3(n,U)
print('full residual',sorted(by_m.items()))
print('in restricted band',sorted(sums.items()))
assert sum(sums[m] for m in range(3,12))==307
assert sum(by_m[m] for m in range(3,13))==1276
assert brute(1,2,3,0)
for n,a,b in [(20484,3,4096),(22532,1,8579)]:
    assert safe(12,n,a,b)
print('verified two sporadic M=12 witnesses')

data={}
for line in open('../../data/x2_all.txt'):
    if not line.startswith('n='):continue
    n=int(line.split()[0][2:])
    if n%16==8 or n%32==16:
        assert n not in data
        data[n]=[3*n//10+int(t) for t in line.split('|')[1].split(':')[1].split()]
for e in (3,4):
    count=Counter()
    for n,values in data.items():
        if n%(2<<e)!=1<<e:continue
        M=((n-1)//5).bit_length()-1
        good=[b for b in range(3*n//10-12,3*n//10+13) if b%2 and safe(M,n,2,b)]
        assert good==values
        count['provided']+=1
        count['raw hit']+=bool(good)
        if not residual(M,n):continue
        count['residual']+=1
        count['correct window hit']+=any(abs(10*b-3*n)<=120 for b in good)
        count['least odd failures']+=2*((3*n+9)//20)+1 not in good
        count['rule B failures']+=2*(3*n//20)+1 not in good
    print('parent e',e,dict(count))

from pathlib import Path
import re
folder=Path('../../data')
evidence={}
for f in [*folder.glob('resid_*.txt'),*folder.glob('resid_big/out*.txt')]:
    for line in f.read_text().splitlines():
        if not line.startswith('n='):continue
        n,m,num,a,b,c=map(int,re.findall(r'\d+',line))
        assert n not in evidence and a+b+c==n and num>0
        assert safe(m,n,a,b),(m,n,a,b)
        evidence[n]=m
assert evidence=={n:m for m in range(3,13) for n in range(5*2**m+1,7*2**m) if residual(m,n)}
print('valid P examples',len(evidence))
