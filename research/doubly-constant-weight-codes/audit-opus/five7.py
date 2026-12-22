# exhaustive max clique for T(2,5;2,7;6); no degree arguments
from itertools import combinations
def T(v,s,want):
    W=[(frozenset(p)|frozenset(v+x for x in q)) for p in combinations(range(v),2) for q in combinations(range(s),2)]
    N=len(W); adj=[sum(1<<j for j in range(N) if j!=i and len(W[i]^W[j])>=6) for i in range(N)]
    nodes=0;best=0
    def ext(size,c):
        nonlocal nodes,best
        nodes+=1; best=max(best,size)
        while c and size+c.bit_count()>best:
            i=c.bit_length()-1; c&=~(1<<i); ext(size+1,c&adj[i])
    # words are transitive under S_v x S_s so word 0 may be assumed present
    ext(1,adj[0]); return best,nodes
for v,s in [(3,3),(3,5),(5,5),(5,7)]: print(v,s,'T =',*T(v,s,0),'floor',s*(v-1)//4)
