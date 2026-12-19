"""Single-sum stress test using further power-of-two candidate triples."""
from literal import gap
from samples import run
n=gap<<11
for C in [27,13,7,53,107,3]:
    a=512
    near=C*n//(5*a)
    candidates=[near+d for i in range(0,800) for d in ({i,-i}) if (near+d)%2]
    for pos in range(0,len(candidates),4):
        b=candidates[pos:pos+4]
        hits=run([(48,n,a,y) for y in b])
        if any(hits):
            y=b[hits.index(1)]
            print('candidate',C,a,y,n-a-y,'h',5*y-4*C*gap,flush=True)
            raise SystemExit
        if pos%80==0:print('C',C,'checked',pos+len(b),flush=True)
