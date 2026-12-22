"""Check the exceptional short circuits and rerun B without automatic acceptance of T_*."""
import sys,io,os,json
import regina
from itertools import combinations
os.chdir('paper')
sys.path.insert(0,'.')
sys.argv=['ext_nonor.py','86900']
import ext_nonor as ext
q=ext.M(io.StringIO())
q.example=None
q.start()
print('parent bypass off',q.stats,'distinct known',len(q.hit),'weakest',q.weak)
assert q.stats['example']==0 and q.stats['known']==2 and len(q.hit)==1
D=json.load(open("reversed.json"))
T=regina.Triangulation3()
h=[T.newTetrahedron() for _ in range(len(D)//4)]
for F,(j,p) in enumerate(D):
    i,f=divmod(F,4)
    if not h[i].adjacentTetrahedron(f):
        h[i].join(f,h[j],regina.Perm4(*p))
print(T.isoSig(),T.isValid(),[(e.degree(),e.isValid()) for e in T.edges()])
for e in T.edges():
    if e.isValid(): continue
    k=e.embedding(0)
    t=k.tetrahedron().index()
    a,b,f,g=[k.vertices()[i] for i in range(4)]
    start=t,a,b,f,g
    for i in range(e.degree()):
        print(t,a,b,f,g)
        t,p=D[4*t+f]
        a,b,f,g=p[a],p[b],p[g],p[f]
    print(t,a,b,f,g)
    assert (t,b,a,f,g)==start
