"""Optional untrusted certificate regeneration."""
from search import search
from refine import scan
group = [p for p in search() if abs(p[0]+1)>.1]
for sign in [-1,1]:
    group.extend(scan(sign))
for t,edges in sorted(group):
    print(t,*edges)
