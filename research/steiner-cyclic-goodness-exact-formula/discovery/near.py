from itertools import product,combinations
import sys;sys.path.insert(0,"base/discovery")
from search import solve
def comps(k,l):
    for z in combinations(range(k+l-1),l-1):
        yield [y-x-1 for x,y in zip((-1,)+z,z+(k+l-1,))]
def find(b,hook):
  a=1000
  for m in range(hook,6):
   for cs in product(range(-2,3),repeat=4):
    if sum(cs)!=b-m:continue
    sizes=[a+cs[i] for i in (2,0,0,2,3,1,1,3)]
    for gaps in comps(2*m+hook-2*hook,9):
        gaps[-1]+=hook*2
        g=gaps
        s0,s1=g[2]+1,g[6]+1
        h0,h1=s0+2*cs[0]+g[1]+g[3],s1+2*cs[1]+g[5]+g[7]
        if (s0-s1)%2==0 or (h0-h1)%2==0:continue
        if max(h0+2*cs[2]-2,h1+2*cs[3]-2)>b:continue
        if (h0-s0)%2 and (h0<s1+2*cs[1] or h1<s0+2*cs[0]): continue
        holes=[];ranges=[];p=1
        for L,G in zip(sizes+[0],gaps):
            holes.extend(range(p,p+G))
            p+=G
            ranges.append((p,p+L-1));p+=L
        if hook:holes.remove(8*a+2*b)
        pairs=[(ranges[i][0],ranges[j][1],sizes[i]) for i,j in [(1,2),(5,6),(0,3),(4,7)]]
        if min(y-x-2*l+2 for x,y,l in pairs)<1:continue
        missing=set(range(1,4*a+b))|{4*a+b+1}
        for x,y,l in pairs:missing.difference_update(range(y-x,y-x-2*l,-2))
        if len(missing)!=m:continue
        opts=[(x+20000,y+20000,y-x) for x,y in combinations(holes,2) if y-x in missing]
        ans=solve([],list(missing)+[x+20000 for x in holes],opts,200)
        if ans is not None:
            print(b,hook,pairs,[(x-20000,y-20000,d) for x,y,d in ans],flush=True)
            return
for b in range(4):find(b,int(b<2))
