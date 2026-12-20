# Independent stabilizer check for (S,T): Aut(S) = <(1 2),(7 8), i<->i+6> (order 8, caterpillar); count those fixing T.
import ast, itertools, math
from pathcheck_lib import splits_of
S=ast.literal_eval('((((((1,2),3),4),5),6),(((((7,8),9),10),11),12))')
T=ast.literal_eval('(((((6,(7,2)),11),4),(((12,(8,1)),5),10)),(9,3))')
def relabel(t,p): return p[t] if isinstance(t,int) else (relabel(t[0],p),relabel(t[1],p))
ids={i:i for i in range(13)}
gens=[]
g=dict(ids); g[1],g[2]=2,1; gens.append(g)
g=dict(ids); g[7],g[8]=8,7; gens.append(g)
g=dict(ids); 
for i in range(1,7): g[i]=i+6; g[i+6]=i
gens.append(g)
grp={tuple(sorted(ids.items()))}
frontier=[ids]
while frontier:
    x=frontier.pop(); 
    for g in gens:
        y={k:g[x[k]] for k in x}; ky=tuple(sorted(y.items()))
        if ky not in grp: grp.add(ky); frontier.append(y)
print('|Aut(S)| =',len(grp))
sS,sT=splits_of(S),splits_of(T)
assert all(splits_of(relabel(S,dict(k)))==sS for k in grp)
a=sum(splits_of(relabel(T,dict(k)))==sT for k in grp)
print('a =',a,' orbit size 13!/a =',math.factorial(13)//a)
