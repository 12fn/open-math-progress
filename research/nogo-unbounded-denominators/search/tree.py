import cgt as cg
from functools import cache
# rooted tree tuple (own,tuple of children)
def root(p,*cs):
    return p,tuple(sorted(cs))
@cache
def act(t):
    (p,cs)=t
    opts=[(p,None,sumgames([peel(c) for c in cs]))]
    for i,c in enumerate(cs):
        for side,res,g in act(c):
            rest=cs[:i]+cs[i+1:]
            if res is None:opts.append((side,(),cg.add(g,sumgames([val(x) for x in rest]))))
            else:opts.append((side,root(p,*rest,*([res] if res else [])),g))
    return opts
def sumgames(ls):
    s=0
    for i in ls:s=cg.add(s,i)
    return s
@cache
def peel(t):return sumgames([val(x) for x in t[1]])
@cache
def val(t):
    if not t:return 0
    opts=[[],[]]
    for side,res,g in act(t):opts[side].append(cg.add(val(res),g))
    return cg.mk(*opts)
def trees(n):
    if n==1:return {root(0),root(1)}
    return {root(p,*cs,z) for k in range(1,n) for p,cs in trees(n-k) for z in trees(k)}
def graft(t,h):
    if h==(2,()):return t
    p,cs=h
    return root(p,*(graft(t,s) for s in cs))
def grafts(n):
    if n==0:return {(2,())}
    return {root(p,*cs,z) for k in range(n) for p,cs in trees(n-k) for z in grafts(k)}
def nice(t):
    if t==(2,()):return 'x'
    return 'LR'[t[0]]+('('+','.join(map(nice,t[1]))+')' if t[1] else '')
def test(t,h):
    start=t
    a=[]
    for i in range(5):
        g=val(t)
        x=cg.values[g];a.append(x)
        if i==2 and (x is None or x.denominator<4): return
        if i==3 and (x is None or x.denominator<8): return
        t=graft(t,h)
    if x is not None and x.denominator>=16:print(nice(start),nice(h),list(map(str,a)),flush=True)
if __name__=='__main__':
 import sys
 n=int(sys.argv[1])
 for m in range(1,int(sys.argv[2])+1):
    print(n,m,len(grafts(n)),len(trees(m)),flush=True)
    for h in grafts(n):
        if h[0]:continue
        for t in trees(m):test(t,h)
    print(len(cg.games),flush=True)
