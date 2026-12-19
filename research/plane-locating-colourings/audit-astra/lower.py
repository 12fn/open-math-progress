"""Cross-check every lower endpoint, exact moment and subset arithmetic."""
from witnesses import ROOT,intervals,field,graph
from itertools import combinations, product
from math import comb
from functools import lru_cache
from pathlib import Path
import re,json

def cyclic_iso(q,difference_set):
    n=q*q+q+1
    space=graph(q,*field(q,1,1))[n:]
    cyclic=[[(i+j)%n for j in difference_set] for i in range(n)]
    def triples(blocks):
        return {frozenset(t) for B in blocks for t in combinations(B,3)}
    T,U=map(triples,[cyclic,space])
    def go(values):
        j=len(values)
        if j==n:
            return values
        for x in range(n):
            if x not in values and all(
                (frozenset([a,b,j]) in T)==(frozenset([values[a],values[b],x]) in U)
                for a,b in combinations(range(j),2)):
                v=go(values+[x])
                if v: return v
    v=go([])
    assert {frozenset(v[i] for i in B) for B in cyclic}==set(map(frozenset,space))
    print('q',q,'cyclic points -> affine indices',v)

def hit(q,x):
    # (5) by testing integer feasibility, with no division
    return next(b for b in range(q*q+q+2) if
        all(j*(j+1)*b >= (2*j+1)*(q+1)*x - x*(q+x) for j in range(1,q+2)))

def moment(q,x):
    # Minimum hit count for integer multiplicity histograms with given moments.
    @lru_cache(None)
    def count(d,m,pairs):
        if m<0 or pairs<0 or 2*pairs>m*(d-1):return 10000
        if d==1:return m
        return min(h+count(d-1,m-d*h,pairs-comb(d,2)*h)
                   for h in range(1+min(m//d,pairs//comb(d,2))))
    return count(q+1,x*(q+1),comb(x,2))

def best(profiles, cost):
    rows=[(sum(cost(i,x) for i,x in enumerate(v)),v) for v in profiles]
    m=min(rows)[0]
    return m,sorted(v for s,v in rows if s==m)

def splits(n,caps,m=1):
    # Nondecreasing for runs of equal caps
    if not caps:
        if n==0: yield []
        return
    lo=max(n-sum(caps[1:]),m)
    for x in range(lo,min(caps[0],n-len(caps)+1)+1):
        for tail in splits(n-x,caps[1:],x if caps[1:2]==caps[:1] else 1):
            yield [x]+tail

@lru_cache(None)
def W(d,x,copies=1):
    assert x<=copies*(1<<d)
    total=0
    for a in range(d,-1,-1):
        take=min(copies*comb(d,a),x)
        total+=a*take
        x-=take
    return total

def mixed_gap(q,k,f):
    # Stronger check with coupled sizes in each class. A pair (x,y) must pay
    # both hit counts, and may use the x+y heaviest DIFFERENT signatures.
    n=q*q+q+1
    cap=1<<(k-2)
    loss=[(x,y,f[x]+f[y]-W(k-1,x+y))
          for x,y in product(range(1,cap+1),repeat=2)]
    tab={(0,0):0}
    for j in range(k):
        nxt={}
        lo=n-(k-j-1)*cap
        hi=n-(k-j-1)
        for (a,b),v in tab.items():
            for x,y,d in loss:
                if lo<=a+x<=hi and lo<=b+y<=hi:
                    z=(a+x,b+y)
                    nxt[z]=min(nxt.get(z,10**9),v+d)
        tab=nxt
    return tab[n,n]

def tiny():
    data=json.loads((ROOT/'certificates/small.json').read_text())
    ks={2:4,3:4,4:5,5:5,7:6,8:6,9:6,13:7}
    assert set(map(int,data))==ks.keys()
    for q,k in ks.items():
        row=data[str(q)]
        n=q*q+q+1
        assert row['k']==k
        if q==2:
            assert row['solutions']==0
            continue
        # Try every possible pair of counts of pure colors on the two sides
        # with either count positive. Mixed own class excludes itself.
        def cp(d):return (1<<d)//2
        def fits(a,b):
            return a*cp(k-a)+(k-a-b)*cp(k-a-1 if k>a else 0)>=n
        cases=[(a,b) for a,b in product(range(k+1),repeat=2)
               if 0<a+b<=k and fits(a,b) and fits(b,a)]
        assert cases==([(0,1),(1,0)] if q==4 else [])
        if q not in [4,7]:
            assert row['capacity']==k*3*(1<<(k-4))<n
            print('q',q,'k',k,'pure impossible, mixed capacity',row['capacity'],'<',n)
            continue
        cap=cp(k-1)
        f=[hit(q,x) for x in range(cap+1)]
        hist=[moment(q,x) for x in range(cap+1)]
        assert all(a<=b for a,b in zip(f,hist))
        print('q',q,'f',f[1:],'histogram minima',hist[1:])
        if q==7:
            for x in range(1,17):
                h=next(b for b in range(n+1) if 2*b>=24*x-x*(x+7) and 6*b>=40*x-x*(x+7))
                assert h==f[x] and h+22*(x>=9)>=4*x+4 and 2*h>=3*x+13+31*(x>=9)
        m,options=best(splits(n,[cap]*k),lambda i,x:f[x])
        tot=W(k-1,2*n,k)
        gap=mixed_gap(q,k,f)
        assert (m,options,tot)==(row['mixed_min'],row['minimizers'],row['total_max'])
        print('mixed',m,options,'budget',tot,'coupled minimum gap',gap)
        assert gap>0
        if q==4:
            assert W(4,42,5)-W(4,41,5)==2
            assert sum(comb(4,i) for i in range(2,5))==11
            for d in (4,3):print('f-W',d,[f[x]-W(d,x) for x in range(1,cp(d)+1)])
            left=best(splits(21,[8,4,4,4,4]),lambda i,x:f[x]-W(3 if i else 4,x))[0]
            right=best(splits(21,[8,8,8,8]),lambda i,x:f[x]-W(4,x))[0]
            assert [left,right]==row['pure_gap'] and left+right>0
            print('one pure, gaps',left,right)
    return ks

def gaps():
    cert=(ROOT/'certificates/rank.txt').read_text().splitlines()
    result=Path('columns.log').read_text().splitlines()
    recorded={int(q):(int(l),int(d)) for q,l,d in re.findall(
        r'q=(\d+)\s+lower=(\d+)\s+gap=(\d+)',(ROOT/'checks.log').read_text())}
    found={}
    for line,out in zip(cert,result,strict=True):
        a,b,*w=map(int,line.split())
        q,k,g,*z=map(int,out.split())
        assert (a,b)==(q,k) and len(w)==len(z)==k and q not in found
        assert sum(z)==q*q+q+1 and (1<<(k-2))>=max(z) and min(z)>=0
        assert z==sorted(z,reverse=True) and w==sorted(w,reverse=True) and w[-1]>=0
        assert recorded[q]==(k+1,g) and g>0
        found[q]=k
    assert found.keys()==recorded.keys()
    print(len(found),'weighted positive minima match')
    return found

if __name__=='__main__':
    assert __debug__
    cyclic_iso(2,[0,1,3])
    cyclic_iso(3,[0,1,3,9])
    a,b=tiny(),gaps()
    assert not a.keys()&b.keys()
    assert {q:k+1 for q,k in (a|b).items()}=={q:r[0] for q,r in intervals().items()}
    print('All lower endpoints match')
