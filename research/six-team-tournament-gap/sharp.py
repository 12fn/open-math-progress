"""Extract and verify the sharp identity, given the library.
Run check.cpp to establish the library and coverage of all other cases.
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path

def need(test):
    if not test:
        raise ValueError('invalid sharp identity')

edges = list(combinations(range(6), 2))
def dist(i,j):
    return D[edges.index(tuple(sorted((i,j))))]

D = list(map(int, Path('witness.txt').read_text().splitlines()[0].split()))
def value(v):
    return sum(v[i]*D[i] for i in range(15))

def unpack(s):
    need(len(s)==15 and s.isdigit())
    return list(map(int,s))

with open('packing.txt') as f:
    library = [unpack(s) for s in f.readline().split()]
    matches = [s for s in f if s.startswith('644202044404424 ')]
need(len(library)==42120 and len(matches)==1 and min(map(value,library))==1616)
w,d,n,*rest=matches[0].split()
need((d,n,len(rest))==('404','15',30))
cap=[404*x for x in unpack(w)]
need(value(unpack(w))==1544)
rows=[]
weight=0
for key,a in zip(map(int,rest[::2]),map(int,rest[1::2])):
    need(a>0)
    if key>=75:
        c=library[key-75]
        weight+=a
        need(value(c)==1616)
        label=''.join(map(str,c))
    else:
        need(key>=15)
        long,via=divmod(key-15,4)
        i,j=edges[long]
        k=sorted(set(range(6))-{i,j})[via]
        c=[int(k in edge and (i in edge or j in edge))-int(edge==(i,j)) for edge in edges]
        need(value(c)==0 and dist(i,k)+dist(k,j)==dist(i,j))
        label=f'{i}{k}+{k}{j}-{i}{j}'
    print(f'{a:3}  {label}')
    cap=[x-a*y for x,y in zip(cap,c)]
    rows.append(list(map(Fraction,c)))
need(weight==386 and cap==[0]*15)
det=1
for j in range(15):
    k=next(k for k in range(j,15) if rows[k][j])
    if k!=j:
        det=-det
        rows[k],rows[j]=rows[j],rows[k]
    det*=rows[j][j]
    for k in range(j+1,15):
        t=rows[k][j]/rows[j][j]
        rows[k]=[x-t*y for x,y in zip(rows[k],rows[j])]
need(abs(det)==620544)
print('absolute determinant',abs(det))
