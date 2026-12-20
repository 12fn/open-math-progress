# Independent check of cert/generator.txt: digit d = a+3b means a+b*i in F_3[i]/(i^2+1).
import itertools
rows=[list(map(int,l.strip())) for l in open('../cert/generator.txt') if l.strip()]
assert len(rows)==4 and all(len(r)==30 for r in rows)
def mul(x,y):
    a,b=x%3,x//3; c,d=y%3,y//3
    return ((a*c-b*d)%3)+3*((a*d+b*c)%3)
def add(x,y): return ((x%3+y%3)%3)+3*((x//3+y//3)%3)
wt29=wt30=10**9; dist29={}
for m in itertools.product(range(9),repeat=4):
    if not any(m): continue
    cw=[0]*30
    for r in range(4):
        if m[r]:
            for j in range(30): cw[j]=add(cw[j],mul(m[r],rows[r][j]))
    w30=sum(1 for v in cw if v); w29=sum(1 for v in cw[:29] if v)
    wt30=min(wt30,w30); wt29=min(wt29,w29); dist29[w29]=dist29.get(w29,0)+1
print("min weight length 30:",wt30," length 29 (first 29 cols):",wt29)
print("weight distribution (29):",sorted(dist29.items()))
# Griesmer bound for k=4,d=24,q=9
import math
g=sum(math.ceil(24/9**i) for i in range(4)); print("Griesmer n>=",g)
g23=sum(math.ceil(23/9**i) for i in range(4)); print("Griesmer for d=23:",g23)
# any 29-subset of the 30 columns: max min-distance (puncturing) -- should be 23 for all, consistent with nonexistence
