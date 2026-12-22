"""Check the three crossing constructions on small unsplit trees."""
from itertools import combinations
from functools import cache

def connected(g,a,b):
    seen = {a}
    for _ in range(b-a):
        for i,j in g:
            if a<=i<j<=b and (i in seen or j in seen):
                seen.update([i,j])
    return len(seen)==b-a+1

@cache
def host(w,k):
    assert len(w)==2*k-1
    red=lambda x,y: abs(int(x)-int(y)) in (0,1,4)
    for a,b,c in combinations(w,3):
        assert red(a,b) or red(b,c) or red(a,c)
    pairs=list(combinations(range(1,k+1),2))
    # One bit per candidate injection, set when the edge is blue.
    bad=dict.fromkeys(pairs,0)
    for p,sub in enumerate(combinations(w,k)):
        for i,j in pairs:
            if not red(sub[i-1],sub[j-1]):
                bad[i,j]|=1<<p
    return bad,(1<<(p+1))-1

def check(w,g,k,kind):
    bad,all_sub=host(w,k)
    excluded=0
    for e in g: excluded |= bad[e]
    assert excluded==all_sub,(w,g)
    counts[kind]+=1

for k in range(4,8):
    counts=[0]*3
    for g in combinations([e for e in combinations(range(1,k+1),2) if e!=(1,k)],k-1):
        if not all(any(i<t<j for i,j in g) for t in range(2,k)):continue
        if not connected(g,1,k):continue
        first=[j for i,j in g if i==1]
        last=[i for i,j in g if j==k]
        for r in first:
            for s in last:
                if r<=s:
                    check('0'*(r-1)+'2'*(s-1)+'3'+'4'*(k-r)+'1'*(k-s),g,k,0)
                elif s>2 and connected(g,2,s) and connected(g,2,r):
                    check('0'+'4'*(r-2)+'1'*(s-1)+'3'+'2'*(k-s)+'4'*(k-r),g,k,1)
        if first==[k-1] and last==[2]:
            seen={2}
            for _ in range(k):
                for i,j in g:
                    if 2<=i<j<=k-2 and (i in seen or j in seen): seen.update([i,j])
            if max(seen)>=4:
                p=max(seen)-1
                check('0'+'1'*p+'4'*(k-3)+'33'+'2'*(k-1-p),g,k,2)
    print(k,*counts)
