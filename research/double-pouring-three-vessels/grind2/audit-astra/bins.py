"""Rebuild the whole divisor certificate with Python integers."""
from itertools import product,permutations
from collections import Counter
from fractions import Fraction
from pathlib import Path

counts=[Counter() for d in range(14)]
peaks=[Counter() for d in counts]
scores=[Counter() for t in range(17)]
def phases(t):
    return 3+2*len(range(0,t,4))

for line in open('bins.dat'):
    typ,*args=line.split()
    if typ=='h':
        d,x,w,p,n,best=map(int,args)
        counts[d][x,w,p]+=n
        peaks[d][x,w]=max(best,peaks[d][x,w])
    else:
        t,p,n=map(int,args)
        if 3*p>5*2**t:n*=phases(t)
        assert n<p-1
        scores[t][p]=n
table=[]
for t in range(3,17):
    assert len(scores[t])==2**(t-1)
    table.append(f'exact {t} {max(scores[t].values())}')
print('minimum direct slack',min((p-1-n,p) for scores_t in scores for p,n in scores_t.items()))
print('depth 13 count',sum(counts[13].values()))
# Recover the maps by reflecting one coordinate across its old value,
# or undoing a reflection with the designated order for the predecessor.
normal=(0,1,2)
forward=[(i,j,normal if i!=1 else ((0,2,1) if j==0 else (1,0,2)))
         for i,j in permutations(range(3),2)]
reverse=[(0,1,normal),(2,1,normal), # adjacent pair
         (0,2,(1,0,2)),(2,0,normal), # middle in lower half
         (0,2,normal),(2,0,(0,2,1))] # upper half
def transform(x,w,rule,inv):
    i,j,(first,mid,last)=rule
    c=[0,x,w]
    if inv:
        c=[2*u for u in c]
        c[i]=(c[i]+c[j])//2
    else:
        c[i]+=c[i]-c[j]
    return c[mid]-c[first],c[last]-c[first]

cells=[(x,w) for w in range(60,121) for x in range(w+1)]
num={c:i for i,c in enumerate(cells)}
# Floors of both extremes are realized at offsets 0 or 7/8. Linear
# numerators have integral corner values, L1 norm <=4, divisor 1 or 2.
def footprint(x,w,rule,back):
    edges=[transform(8*x+i,8*w+j,rule,back) for i,j in product((0,7),repeat=2)]
    s=8 if back else 16
    X,W=zip(*edges)
    return [num[b,c] for b in range(min(X)//s,max(X)//s+1)
                       for c in range(min(W)//s,max(W)//s+1)
                       if (b,c) in num and (c>=w if back else c<=w)]
pred=[[footprint(x,w,r,True) for r in reverse] for x,w in cells]
out=[]
for x,w in cells:
    to=[footprint(x,w,r,False) for r in forward]
    for code in range(1,4):
        row=[]
        for r,options in zip(forward,to):
            x1,w1=transform(code%2,code//2,r,False)
            par=x1%2+2*(w1%2)
            if par and options:row.append([3*i+par-1 for i in options])
        out.append(row)
def score(row,prev):
    return sum(max(prev[i] for i in branch) for branch in row)
def invert(row,prev):
    a,b,c,d,e,f=[max((prev[i] for i in branch),default=0) for branch in row]
    return max(a,b,c+d,e+f)
start=[(3*num[x,w]+p-1,m) for (x,w,p),m in counts[13].items()]
def dp(threshold,block=False):
    f=[int(w>=threshold) for x,w in cells for _ in range(3)]
    g=[1 if block else peaks[13][xy] for xy in cells]
    for i in range(13,46):
        if block and i==43:return max(f),max(g)
        if not block:
            totals[threshold,i]=sum(m*f[t] for t,m in start)
            bound[threshold,i]=max(b for b,(_,w) in zip(g,cells) if w>=threshold)
        f=[score(row,f) for row in out]
        g=[invert(row,g) for row in pred]
totals,bound={},{}
for threshold in (60,100):
    for d in range(13):
        bound[threshold,d]=max(n for (_,w),n in peaks[d].items() if w>=threshold)
    dp(threshold)
    print('mode',threshold,'peak weighted sum',totals[threshold,45],
          'peak multiplicity',bound[threshold,45],flush=True)
a,b=dp(60,True)
assert 3*a*b<2**60 and (a,b)==(29825571934460,6924)
ratios=[]
for t in range(17,90):
    h=(t+1)//2
    g=t-h-1
    report=['split',str(t)]
    for threshold in (60,100):
        if h<=13:
            factor=sum(m*max((n for (y,r),n in peaks[g].items()
                               if (w+1)*(r+1)>120*threshold),default=0)
                       for (x,w,p),m in counts[h].items())
        else:
            factor=totals[threshold,h]*bound[threshold,g]
        factor*=2 if t%2 else 4
        if threshold==100:factor*=phases(t)
        ratio=Fraction(factor,2**t if threshold==60 else 3*2**(t-1))
        assert ratio<1
        ratios.append((ratio,t,threshold))
        report.append(str(factor))
    table.append(' '.join(report))
table.append(f'block {a} {b}')
assert table==Path('../divisor.txt').read_text().splitlines()
print('largest fraction of allowed bound',max(ratios))
print('block slack',2**60-3*a*b,'verified lines',len(table))
