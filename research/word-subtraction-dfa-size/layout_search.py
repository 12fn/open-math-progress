"""Look for a compact set of residues for the serial adder."""
import random
from collections import Counter
random.seed(130)
# 0 1 4 a b p c e d g x
edges=[(0,3),(3,4),(5,4),(4,5),(5,6),(8,6),(10,7),(6,8),(7,8),(5,9),(8,9),(10,9),(8,10),(9,10)]
def search(B,steps):
    u=[0,1,4]+sorted(random.sample(range(5,B),8))
    def score():
        D=Counter((y-x)%B for y in u for x in u)
        return sum(D[(u[j]-u[i])%B]-1 for i,j in edges)*2+sum(all((r-x)%B in D for x in u[:3] if r>=x) for r in D if r not in u)
    last=score()
    for k in range(steps):
        i=random.randrange(3,11)
        x=u[i]
        u[i]=random.randrange(u[i-1]+1,(u+[B])[i+1])
        s=score()
        if not s:
            print(B,u,flush=True)
            return True
        if s<=last or random.random()<0.036**(s-last):
            last=s
        else: u[i]=x
for B in range(400,99,-20):
    if not any(search(B,4000) for _ in range(3)):
        break
