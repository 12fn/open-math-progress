# Positive control for the audit lift search: random 22-point sets with P=(0,0,0,1);
# the true lift must be found when BOUND = max count on planes missing P.
import random, itertools, sys
random.seed(int(sys.argv[1])); n=int(sys.argv[2])
inv=[0,1,4,5,2,3,6]
def norm(p):
    for c in p:
        if c%7: i=inv[c%7]; return tuple(x*i%7 for x in p)
out=[]; bounds=[]
while len(out)<n:
    seen=set(); pts=[]
    while len(pts)<21:
        p=tuple(random.randrange(7) for _ in range(4))
        if not any(p[:3]): continue
        k=norm(p[:3])
        if k in seen: continue
        seen.add(k); pts.append(p)
    b=max(sum(1 for p in pts if (a*p[0]+bb*p[1]+c*p[2]-p[3])%7==0) for a in range(7) for bb in range(7) for c in range(7))
    out.append(pts); bounds.append(b)
print(max(bounds), file=sys.stderr)
print(len(out))
for pts in out:
    for p in pts: print(*p[:3])
