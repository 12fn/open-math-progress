import itertools
D=[[(c//3**r)%3 for r in range(4)] for c in range(81)]
W=list(itertools.product(range(3),repeat=3))
n=0
for cols in itertools.combinations_with_replacement(range(81),3):
    seen=set()
    ok=True
    for x in W:
        key=tuple(sum(D[cols[i]][r]==x[i] for i in range(3)) for r in range(4))+(x.count(0),x.count(1))
        if key in seen: ok=False;break
        seen.add(key)
    n+=ok
print("python good 3-multisets:",n)
