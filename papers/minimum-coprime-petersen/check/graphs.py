"""The graphs, written out from their definitions, and one test for a finished labeling."""
from math import gcd

def petersen(n, s):
    """GP(n,s): vertices 0..n-1 are v_0..v_{n-1}, vertices n..2n-1 are u_0..u_{n-1}."""
    assert n >= 3 and 1 <= s <= (n-1)//2
    e = []
    for i in range(n):
        e += [(i, (i+1) % n), (n+i, n+(i+s) % n), (i, n+i)]
    assert len({frozenset(x) for x in e}) == 3*n
    return e

def cylinder(w, h):
    """C_w x P_h: vertex w*t+j is place j in layer t."""
    e = [(w*t+j, w*t+(j+1) % w) for t in range(h) for j in range(w)]
    return e + [(w*t+j, w*t+w+j) for t in range(h-1) for j in range(w)]

def coprime(labels, edges, top):
    """Distinct positive labels, largest label exactly top, coprime along every edge."""
    return (min(labels) >= 1 and max(labels) == top and len(set(labels)) == len(labels)
            and all(gcd(labels[a], labels[b]) == 1 for a, b in edges))
