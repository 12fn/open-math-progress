"""Replay recorded port choices, independent of the original optimiser."""
from pathlib import Path
# Expansion choices found in the first search of this project.
plan={
0: ((2,10),(1,11),3),
1: ((8,13),(0,9),14),
2: ((6,11),(0,9),14),
3: ((7,10),(0,12),8),
10: (((5,14),3),(4,13),0),
11: (((8,13),0),(5,12),2),
8: ((5,14),(1,3),11),
9: ((2,13),(1,12),4),
13: (((9,10),6),(1,11),7),
14: (((8,10),6),(1,12),2),
6: ((7,14),(2,4),13),
7: ((5,6),(3,13),12),
12: (((9,14),3),(4,11),7),
4: ((9,10),(5,12),6),
5: ((8,10),(4,11),7)}
reverse={0,1,11,8,13,12,4,5}
E=[]
labels=iter(range(15,97))
port={}
def walk(i,v,t,b):
    if type(t)==int:
        port[i,t]=(v,b)
    else:
        x,y=next(labels),next(labels)
        E.extend([(v,x),(x,y)])
        for u in t:walk(i,y,u,not b)
for i,row in plan.items():
    for t in row:walk(i,i,t,i in reverse)
done=set()
for i in plan:
    done.add(i)
    for j in sorted(j for v,j in port if i==v and j not in done):
        a,b=port[i,j]
        x,y=port[j,i]
        if b==y:E.append((a,x))
        else:
            p,q=next(labels),next(labels)
            E.extend([(a,p),(p,q),(q,x)])
data=''.join('%d %d\n'%e for e in sorted(tuple(sorted(e)) for e in E))
if data!=Path('cert/odd97.edges').read_text():raise ValueError('rebuild')
print('Rebuilt the 97-vertex graph exactly')
