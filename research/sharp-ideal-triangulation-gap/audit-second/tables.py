"""Match both reruns and the JSON lists to the advertised topology.
Independently enumerate double covers by mod-2 values on dual edges.
"""
import json
from collections import Counter
from pathlib import Path
from itertools import product
import regina as rg
admin=Path('paper/audit-opus')
example='kLvALAQkcffegijihjjqlpqcctgwlm'
a1='qLvLPLMALMQkcfhekjjkjlnonopoplluuaaaaqarrsrqfn'
a2='qLvLALMPLPQkcghfjjkjkmmpoonpphuphhehadlgibbrxa'
a3='qLvLvQzAzQQkaefhhiljopnopnopnjxwgkaliaattetixi'
b='rLvLPQLLvPQQcaefefhiklnpmqnopqqjxedekafufbskoqoki'
A=(a1,a2,a3)
all_o=set(A)|{example}
def build(data):
    assert len(data)%4==0
    T=rg.Triangulation3()
    h=[T.newTetrahedron() for _ in range(len(data)//4)]
    for F,(j,p) in enumerate(data):
        i,f=divmod(F,4)
        if not h[i].adjacentTetrahedron(f):
            h[i].join(f,h[j],rg.Perm4(*p))
        assert h[i].adjacentTetrahedron(f).index()==j and h[i].adjacentGluing(f)==rg.Perm4(*p)
    assert T.isConnected() and T.isValid() and T.isIdeal()
    return T
def decode(s):
    T=rg.Triangulation3.fromIsoSig(s)
    assert T.isoSig()==s
    return [(x.adjacentTetrahedron(f).index(),[x.adjacentGluing(f)[i] for i in range(4)])
            for x in T.tetrahedra() for f in range(4)]
def inspect(name,data,goal):
    entries=Counter()
    for g in data:
        T=build(g)
        s=T.isoSig()
        assert T.isIsomorphicTo(rg.Triangulation3.fromIsoSig(s)) is not None
        entries[s]+=1
    print(name,entries)
    assert set(entries)==goal
def parse(line,start,sep):
    return [(int(i),list(map(int,p))) for i,p in (z.split(sep) for z in line.split()[start:])]
def match():
    for file,goal in [('general',{b}),('oriented',all_o)]:
        lines=Path('logs',file).read_text().splitlines()
        assert lines[-1].startswith('COMPLETE')
        inspect(file,[parse(l,1,'/') for l in lines if l.startswith('leaf ')],goal)
    for block in Path('logs/cpp').read_text().split('== ')[1:]:
        assert 'GUARD' not in block
        inspect(block.splitlines()[0],[parse(l,4,':') for l in block.splitlines() if l.startswith('SURVIVOR')],
                all_o if block.startswith('0.0893') else {b})
    for file,goal in [('surv.json',all_o),('surv17.json',{b})]:
        inspect(file,json.loads((admin/file).read_text()),goal)
def covers(s):
    # normalise by a tree, assign one bit per remaining face pair.
    D=decode(s)
    n=len(D)//4
    seen=[0]
    idx={}
    count=0
    for i in seen:
        for f in range(4):
            F=4*i+f
            if F in idx: continue
            j,p=D[F]
            if j in seen:
                m=1<<count
                count+=1
            else:
                seen.append(j)
                m=0
            idx[F]=idx[4*j+p[f]]=m
    assert count==n+1 and len(seen)==n
    # One bit equation per dual 2-cell.
    R=set()
    for i in range(n):
        for f in range(4):
            for g in range(f):
                a,u,v=i,f,g
                row=0
                for k in range(8):
                    F=4*a+u
                    row^=idx[F]
                    a,p=D[F]
                    u,v=p[v],p[u]
                    if (a,u,v)==(i,f,g): break
                else: raise ValueError
                R.add(row)
    L=[]
    for bits in range(1,1<<count):
        if any((bits&row).bit_count()%2 for row in R): continue
        T=build([(j+n*(sheet^bool(bits&idx[F])),p) for sheet in range(2)
                 for F,(j,p) in enumerate(D)])
        assert T.isOrientable() and T.countEdges()==2*n
        L.append((str(T.homology()),T.countVertices()))
    assert len(L)==3
    return sorted(L)
if __name__=='__main__':
    match()
    inv=[]
    for sig in (example,*A,b):
        T=build(decode(sig))
        degrees=sorted(e.degree() for e in T.edges())
        assert degrees==[5]+[6]*(T.size()-2)+[7]
        assert T.isOrientable()==(sig!=b)
        print(sig,T.size(),T.isOrientable(),T.homology(),[(str(v.linkType()),v.linkEulerChar()) for v in T.vertices()])
        if sig in A:
            inv.append(tuple(covers(sig)))
            print('double covers',inv[-1])
    assert len(set(inv))==3
