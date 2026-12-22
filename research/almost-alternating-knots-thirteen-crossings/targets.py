"""Verify the two motivating examples from the PD extract, without knot software."""
import json,hashlib
from verify import check,require,count
D=json.load(open('rows.json'))
require(hashlib.sha256(open('rows.json','rb').read()).hexdigest()=='4858ec95362ac816f600e86c189db4e4d17f71bc74453e735616c136be4bf580','input digest')
W=dict(map(json.loads,open('certs.jsonl')))
P={k:(p,f) for k,p,f in map(json.loads,open('ends.jsonl'))}
for k,n,old,new in [('12n_370',6,(5,5),(8,5)),('12n_488',7,(6,4),(9,4))]:
    a,g,p=D[k]
    require((a,g)==('','[1,2]') and len(p)==12,'source row')
    q,f=P[k]
    r,s=check(p,W[k],q,f)
    require((count(p,0),count(p,1))==old and s==new and len(r)==n and len(q)==13 and f==[12],'summary')
    print(k,r,'states',old,'to',new,'switch',f)
    print(p)
    print(q)
    try:check(p,W[k],q,[11])
    except ValueError as e:print('rejected altered switch',e)
    else:raise ValueError('corrupt certificate passed')
