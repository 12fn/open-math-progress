"""The two exceptional labelings, read from the paper, and the exchange of the two rings."""
import json, re, sys
from graphs import petersen, coprime

tex = open(sys.argv[1]).read()
found = {}
for n, top, ring, body in re.findall(r'% labels (\d+) (\d+) ([vu])\n(.*)\n', tex):
    found.setdefault((int(n), int(top)), {})[ring] = list(map(int, re.findall(r'\d+', body)))
assert sorted(found) == [(15, 35), (17, 39)]
for (n, top), l in found.items():
    assert len(l['v']) == len(l['u']) == n and coprime(l['v']+l['u'], petersen(n, 7), top)
    print(f'GP({n},7): printed labeling ok, largest label {top}')

def swap(labels, n, s, t):
    """From a labeling of GP(n,s) to one of GP(n,t), if st = 1 or -1 mod n."""
    assert s*t % n in (1, n-1)
    v, u = labels[:n], labels[n:]
    return [u[s*i % n] for i in range(n)]+[v[s*i % n] for i in range(n)]

d = json.load(open('stride5.json'))['closed'][17-11]
assert swap(d[::2]+d[1::2], 17, 5, 7) == found[17, 39]['v']+found[17, 39]['u']
print('GP(17,7): the printed labeling is the one of GP(17,5) in stride5.json with the rings exchanged')
d = json.load(open('stride3.json'))['closed']
for k in range(3, 83):
    for n in (3*k-1, 3*k+1):
        l = d[n-7]
        assert coprime(swap(l[::2]+l[1::2], n, 3, k), petersen(n, k), 2*n+3*(n % 2))
print('GP(3k-1,k) and GP(3k+1,k) for k = 3 to 82: labelings from stride 3 ok')
