"""Exercise the recursion on boundaries, all finite seeds, and selected larger sizes."""
from family import family
from check import check
for v in [*range(1,80,2),81,83,85,97,113,129,143,145,147,149,151,157,159,161,
          165,175,191,289,291,319,321,323,641]:
    sizes=range(v,2*v,2) if v<80 else (v,v+2,v+4,v+16,(3*v//2)|1,2*v-3,2*v-1)
    for s in sizes:
        check(v,s,(' '.join(map(str,w)) for w in family(v,s)))
    print(v,'passed',len(sizes),'cases',flush=True)
