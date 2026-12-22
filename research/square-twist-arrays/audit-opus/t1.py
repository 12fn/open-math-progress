from mirror import *
from itertools import product
import random,time
# 1x1: all 2^12 MV assignments, no use of sign rule
m=Mirror([0],[0],(2,2,2,2));print(m.stats,len(m.creases))
S=m.solver();c=0;ok=[]
for w in product((0,1),repeat=12):
    if S.solve([m.mv(f,g,v) for (f,g),v in zip(m.creases,w)]): c+=1;ok.append(w)
print('1x1 count over all 4096 MV words',c)
