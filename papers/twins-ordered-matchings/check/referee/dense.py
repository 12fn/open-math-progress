"""Dense planted words: one letter for EVERY increasing r-tuple of blocks: all blocks have equal size, full signatures unique,
so the block method finds nothing and the colour/tree/reservation stage must do the work."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import *
import time
rng=random.Random(11)
def planted(K,r,kind):
    S=list(itertools.combinations(range(K),r)); cont=[[] for _ in range(K)]
    for e,s in enumerate(S):
        for j,x in enumerate(s): cont[x].append((e,j))
    w=[]
    for x in range(K):
        c=cont[x]
        if kind=="random": rng.shuffle(c)
        elif kind=="lex":      # order inside block by signature with a sign pattern depending on block & rank
            c.sort(key=lambda z:(z[1],[(-1)**((x>>i)&1)*v for i,v in enumerate(S[z[0]])]))
        elif kind=="revhead":  # heads increasing in tail order, or reversed, alternately; tails likewise
            c.sort(key=lambda z:[(-1)**x*v for v in S[z[0]][::-1]])
        elif kind=="randlex":
            sg=[rng.choice((1,-1)) for _ in range(r)]; o=rng.sample(range(r),r)
            c.sort(key=lambda z:[sg[i]*S[z[0]][i] for i in o])
        w+=[e for e,_ in c]
    P=[[] for _ in S]
    for i,e in enumerate(w): P[e].append(i)
    return P
S17=[(5,F51),(3,F53)]
def allsub(u): return list(itertools.combinations(range(2*u-1),u))
for r,K,Qs in ((3,45,(9,5)),(3,60,(12,6,4)),(4,20,(6,5)),(4,24,(6,4)),(4,28,(7,5,4))):
  for kind in ("random","lex","revhead","randlex"):
    pos=planted(K,r,kind); w=word_of(pos); n=len(pos); out=[]
    for Q in Qs:
        t=time.time(); g,M,info=full_proof(pos,K,Q,3,rng,tries=60); assert is_twins(w,g) and is_twins(w,M)
        out.append((Q,info))
    print("basic",r,K,n,kind,out,flush=True)
# strong version, r=3, m=17
for kind in ("random","lex","revhead","randlex"):
    K=60;pos=planted(K,3,kind); w=word_of(pos)
    g,M,info=full_proof(pos,K,3,17,rng,strong_plan=S17,tries=60); assert is_twins(w,M)
    print("strong r=3",K,len(pos),kind,info,flush=True)
