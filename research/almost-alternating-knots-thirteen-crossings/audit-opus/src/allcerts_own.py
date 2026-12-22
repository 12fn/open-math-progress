import json,collections
from own_moves import *
def word_E(w):
    E={}
    pt=lambda q:(q//4,q%4)
    for a,b in zip(w,w[1:]+w[:1]):
        x,y=pt(a),pt(b^2); assert x not in E and y not in E; E[x]=y;E[y]=x
    return E
D=json.load(open('own_rows.json'))
want={k for k,v in D.items() if v['alternating']=='N'}
seen={};C=collections.Counter();mx=0
R={}
for l in open('../../results.tsv').read().splitlines()[1:]:
    q=l.split('\t');R[q[0]]=q
for l,r in zip(open('../../certs.jsonl'),open('../../ends.jsonl'),strict=True):
    k,W=json.loads(l);h,pd,X=json.loads(r);assert h==k and k not in seen
    p=[tuple(x) for x in json.loads(D[k]['pd_notation'])]
    n0=int(D[k]['crossing_number']);assert len(p)==n0
    g=glue(p);faces(g,n0);ori(p)
    assert circles(p,'A')+circles(p,'B')<=n0          # input genus >=1 => span<=n-1 => nonalternating
    E=[word_E(w) for w in W]
    assert oneform(E[0]) in allforms(g)
    for a,b in zip(E,E[1:]):
        t=is_move(a,b);assert t,(k);C[t]+=1
    q=[tuple(x) for x in pd];e=glue(q);n=len(q);faces(e,n);ori(q)
    assert oneform(E[-1]) in allforms(e)
    assert alternating(q,X) and not alternating(q)
    sa,sb=circles(q,'A'),circles(q,'B')
    assert (n+2-sa-sb)//2==len(X)
    assert R[k][3:6]==({1:['yes','1','1'],2:['no','2','2']}[len(X)]),R[k]
    seen[k]=len(X)
assert set(seen)==want==set(R)
print('certificates',len(seen),'moves',dict(C))
print(sorted(collections.Counter((int(D[k]['crossing_number']),x) for k,x in seen.items()).items()))
print('known values contradicted:',[k for k,x in seen.items() if D[k]['turaev_genus'] in('1','2') and D[k]['turaev_genus']!=str(x)])
