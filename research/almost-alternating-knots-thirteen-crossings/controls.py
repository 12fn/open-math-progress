"""Pass known one-switch knots through the same marked graph filters."""
import json,subprocess
from force import prove
from verify import require
from medial import medial,Q,Kauffman
from filter import parse
from itertools import combinations
D=json.load(open('rows.json'))
J=json.load(open('jones.json'))
keys=['8_21','9_49']
with open('positive.in','w') as f:
    for k,m in zip(keys,[1,0]):
        a,c=J[k]
        j=(-a-2*(len(c)-1) if m else a)-1
        from homology import dimension
        i=(j+2-5)//3
        require(j+2-3*i==5 and dimension(D[k][2],(-1)**m*i,(-1)**m*j)>0,'cell')
        print(5,k,m,*c[::-1] if m else c,file=f)
import networkx as nx
with open('supports5','rb') as f:
    a=subprocess.check_output(['./big','5','positive.in'],stdin=f).decode()
Qp=Q();F=Kauffman()
ok=set()
for row in a.splitlines():
    k,r,E=parse(5,row)
    k=k.split('/')[0]
    if k in ok or r:continue
    yes,g=nx.check_planarity(nx.Graph(list(E)))
    if not yes:continue
    pd=medial(5,E,[list(g.neighbors_cw_order(i)) for i in range(5)])
    p=sum(D[k][2],[])
    if Qp.value(pd,1)==Qp.value(p,0) and F.values(pd,1)&F.values(p,0):
        print('positive control',row)
        ok.add(k)
Qp.close();F.close()
require(ok==set(keys),'missing control')
