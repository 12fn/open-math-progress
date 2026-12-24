"""The certificates for the stacked prisms C_w x P_h, w = 7, 9, 11 (files seven.txt, nine.txt, eleven.txt).

Each line: a turn r = 1 or -1, then w numbers a_0..a_{w-1}. Layer t has the labels (w+1)t + a_j."""
from math import gcd

def check(w, L, name):
    rows = [list(map(int, line.split())) for line in open(name+'.txt')]
    assert len(rows) == L+(w == 9)
    D = w+1
    def pair(x, y): assert x != y and gcd(x, y) == 1 and (D*L)**5 % abs(x-y) == 0
    def layer(t, before, used, last=False):
        r, *a = rows[-1 if last else t % L]
        a = [D*t+x for x in a]
        assert r in (1, -1) and len(a) == len(set(a)) == w and min(a) > 0 and not used.intersection(a)
        assert max(a) <= D*(t+1)-1+2*(w == 9 and t == 114 and not last)
        for j in range(w):
            pair(a[j], a[j-1])
            if t: pair(a[j], before[(j+r) % w])
        return a
    used, a = set(), None
    for t in range(L):
        if w == 9 and t == 114: layer(t, a, used, last=True)
        a = layer(t, a, used)
        used.update(a)
    assert max(used) <= D*L
    layer(L, a, used)
    print(f'w={w}: period of {L} layers, join to the next period'+(', special last layer' if w == 9 else '')+': ok')

for spec in ((7, 1155, 'seven'), (9, 231, 'nine'), (11, 715, 'eleven')): check(*spec)
