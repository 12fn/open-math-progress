# extension from n=3 to n=4,5 by appended red cliques; random bad targets (k<=6), direct check incl. blue K_n
import random,itertools
from cons import hosts,rgraph
from truth import embeds
random.seed(3);c=0
for q in range(400):
    k=random.randrange(4,7);E=rgraph(k,random.choice([0,1,2,3]) if k>4 else random.choice([1,2])); e0=[(a-1,b-1) for a,b in E]
    for name,N,h in hosts(k,E):
        for n in (4,5) if k<6 else (4,):
            M=N+(n-3)*(k-1); g={(x,y): h[x,y] if y<N else x>=N and (x-N)//(k-1)==(y-N)//(k-1) for x in range(M) for y in range(x+1,M)}
            assert M==(k-1)*(n-1)+1 and not embeds(k,e0,M,g)
            assert all(any(g[p] for p in itertools.combinations(s,2)) for s in itertools.combinations(range(M),n)); c+=1
        break
print("extension checks passed",c)
