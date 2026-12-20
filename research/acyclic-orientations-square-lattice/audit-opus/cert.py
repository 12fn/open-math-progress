import sys, time
sys.path.insert(0,'.')
from xfer import *
R = 930550; w = 14
v = {}
for line in open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','')+'certs/strip.txt'):
    word, num = line.split()
    assert len(word) == w
    key = canon(word)
    assert ''.join(chr(97+x) for x in key) == word, "non-canonical word " + word
    assert key not in v
    c = int(num); assert c > 0
    v[key] = c
print("states", len(v), flush=True)
init = tuple(range(w)); assert v.get(init, 0) >= 1, "e* <= v fails"
# all listed states must be valid row-start states (no adjacent equal) -- not needed for soundness but report
bad = sum(1 for p in v if any(p[i]==p[i+1] for i in range(w-1)))
print("listed states with adjacent-equal sites:", bad, flush=True)
t = time.time()
h = horiz(dict(v), w); print("after horiz", len(h), time.time()-t, flush=True)
Tv = vert(h, w); print("after vert", len(Tv), time.time()-t, flush=True)
outside = [p for p, c in Tv.items() if c > 0 and p not in v]
print("outputs outside support:", len(outside))
viol = [p for p, c in Tv.items() if p in v and c > R * v[p]]
print("violations Tv > Rv:", len(viol))
ratio = max(c / v[p] for p, c in Tv.items() if p in v)
print("max ratio (Tv)/v:", ratio)
print("R^(1/13) =", R ** (1/13), " 930550*10^65 < 287829^13:", R * 100000**13 < 287829**13)
