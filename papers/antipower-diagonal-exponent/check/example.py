"""The small examples in the README, by complete search over all words."""
from itertools import product

def repeats(w, m, distinct):
    """Does w contain m adjacent blocks of one length that are all equal, or all different?"""
    want = m if distinct else 1
    return any(len({w[i+j*b:i+j*b+b] for j in range(m)}) == want
               for b in range(1, len(w)//m+1) for i in range(len(w)-m*b+1))

def avoiders(n, m):
    return [w for w in map(''.join, product('01', repeat=n)) if not repeats(w, m, False) and not repeats(w, m, True)]

for m, last in ((2, 2), (3, 9)):
    for n in range(1, last+1):
        good = avoiders(n, m)
        print(f'm={m} length {n}: {len(good)} of {2**n} words avoid both patterns', *(good if n == last-1 else []))
w = '00110011'
for v in (w, w+'0', w+'1'):
    print(v, 'three equal blocks:', repeats(v, 3, False), ' three different blocks:', repeats(v, 3, True))
assert len({'001', '100', '110'}) == len({'001', '100', '111'}) == 3
