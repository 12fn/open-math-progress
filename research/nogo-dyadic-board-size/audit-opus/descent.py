"""Brute-force test of the descent lemma on random (non-canonical) short games."""
import random
from cgt import *
random.seed(7)
def rand_game(d):
    if d==0 or random.random()<0.15: return ZERO
    nl=random.randint(0,3); nr=random.randint(0,3)
    return G([rand_game(d-1) for _ in range(nl)],[rand_game(d-1) for _ in range(nr)])
def followers(g, acc):
    for x in opts(g)[0]|opts(g)[1]:
        if x not in acc: acc.add(x); followers(x, acc)
    return acc
hits={i:0 for i in range(4)}; tested=0; viol=0
for t in range(200000):
    g=rand_game(random.randint(2,6))
    for i in range(3):
        if le(u(i+1),g) and not le(u(i),g):   # hypothesis of lemma (weaker than equality)
            tested+=1; hits[i]+=1
            if not any(eq(f,u(i)) for f in followers(g,set())): viol+=1; print("VIOLATION",show(g),i)
print("tested",tested,"by i",hits,"violations",viol)
