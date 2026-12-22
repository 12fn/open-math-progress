
import json,networkx as nx
from collections import Counter
A='../'
F=json.load(open(A+'faces.json')); R=json.load(open(A+'red.json')); M=json.load(open('mysolids.json'))
def g(fs):
    G=nx.Graph()
    for i,f in enumerate(fs):
        G.add_node(('f',i),k=len(f))
        for v in f: G.add_node(('v',v),k=0); G.add_edge(('f',i),('v',v))
    return G,(tuple(sorted(map(len,fs))),nx.weisfeiler_lehman_graph_hash(G,node_attr='k',iterations=6))
mine=[(m,)+g(m['faces']) for m in M if m['kind']!='fam']; used=set()
for name,fs in F.items():
    G,h=g(fs); hit=[i for i,(m,H,k) in enumerate(mine) if k==h and i not in used and nx.is_isomorphic(G,H,node_match=lambda a,b:a['k']==b['k'])]
    assert len(hit)==1,(name,hit); used.add(hit[0]); m=mine[hit[0]][0]
    assert (m['kind']=='J')==(name[0]=='J' and name.split()[0][1:].isdigit()),(name,m['kind'])
    if name.split()[0] in('J68','J69','J70','J80','J83','J91'): print(name,'<->',m['name'])
print('author solids matched one-to-one with mine:',len(used),'faces',sum(map(len,F.values())))
def test(fs,red,w,blank=False):
    red={frozenset(e) for e in red}; seen=set(); far=0
    for f in fs:
        n=len(f); E=[frozenset((f[i],f[(i+1)%n])) for i in range(n)]; seen|=set(E); p=[i for i in range(n) if E[i] in red]
        if len(p)==2:
            d=min(p[1]-p[0],n-p[1]+p[0]); 
            if d!=(2 if w and n in(8,10) else 1): return False
            far+=d==2
        elif len(p)!=1 and not(blank and n==3 and not p): return False
    return (True,far) if red<=seen else False
T=Counter()
for name,fs in F.items():
    for k,r in R[name].items(): x=test(fs,r,k=='replace',k=='blank'); assert x,(name,k); T[k]+=1; (name.split()[0] in('TruncatedCube','TruncatedDodecahedron','J68','J69','J70')) and print(name,k,x)
print(T, 'size-8/10 solids',sum(any(len(f) in(8,10) for f in fs) for fs in F.values()), 'uncertified under replacement:',[n for n,fs in F.items() if 'replace' not in R[n] and any(len(f) in(8,10) for f in fs)])
from math import *
print(sqrt((1+2/sqrt(5))/3),1/tan(radians(36))/sqrt(3),(.5/tan(radians(18))-.5/sin(radians(36)))/(sqrt(3)/2))
