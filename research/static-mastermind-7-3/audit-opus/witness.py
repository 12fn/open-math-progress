# Independent check of 5-question witness with standard Mastermind B/W scoring.
from itertools import product
from collections import Counter
Q=["1133332","2213332","2113223","2121131","3113222"]
def score(q,s):
    b=sum(a==c for a,c in zip(q,s))
    cq=Counter(q); cs=Counter(s)
    tot=sum(min(cq[c],cs[c]) for c in cq)
    return (b,tot-b)
# alternate scoring: Knuth-style explicit peg removal
def score2(q,s):
    q=list(q); s=list(s); b=0
    for i in range(len(q)):
        if q[i]==s[i]: b+=1; q[i]=None; s[i]='x'
    w=0
    for i in range(len(q)):
        if q[i] is not None and q[i] in s:
            w+=1; s[s.index(q[i])]='x'
    return (b,w)
secrets=["".join(p) for p in product("123",repeat=7)]
seen={}
for s in secrets:
    v=tuple(score(q,s) for q in Q)
    assert v==tuple(score2(q,s) for q in Q)
    assert v not in seen,(s,seen.get(v))
    seen[v]=s
print(len(secrets),len(seen))
# Also: is any 4-subset of the witness enough? (sanity, should be no)
from itertools import combinations
for sub in combinations(Q,4):
    print(sub,len({tuple(score(q,s) for q in sub) for s in secrets}))
