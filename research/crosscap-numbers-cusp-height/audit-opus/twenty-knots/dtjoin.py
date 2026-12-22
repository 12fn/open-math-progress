import csv,json,ast
from collections import Counter
from database_knotinfo import link_list
import subprocess
def walk(dt):
    n=len(dt);p=[0]*(2*n)
    for i,x in enumerate(dt):p[2*i]=abs(x)-1;p[abs(x)-1]=2*i
    return p
def canon(dt):
    p=walk(dt);N=len(p);best=None
    for s in (1,-1):
        for u in range(N):
            c=tuple(((p[(u+s*i)%N]-u)*s)%N for i in range(N))
            if best is None or c<best:best=c
    return best
K={r[0]:int(r[1]) for r in list(csv.reader(open('../../downloaded/CrosscapNumbers_0_13.csv')))[1:]}
dt=[(k,canon(json.loads(d))) for d,k in list(csv.reader(open('../../downloaded/DTcodes_13.csv')))[1:]]
print('DT rows',len(dt),'distinct',len({c for _,c in dt}))
A={r['knot']:int(r['upper']) for r in csv.DictReader(open('../../alternating.csv'))};A['13a_4878']=1
KI={canon(ast.literal_eval(r['dt_notation'])[0]):r['name'] for r in link_list()[1:] if r['name'].startswith('13a')}
print('KnotInfo classes',len(KI))
hit=[(k,KI[c]) for k,c in dt if c in KI]
print('labels in DT',len(dt),'matched',len(hit),'with value',sum(k in K for k,_ in hit),'disagree',[(k,n,K[k],A[n]) for k,n in hit if k in K and K[k]!=A[n]])
h=dict((n,k) for k,n in hit);print('unmatched KnotInfo knots',len(set(KI.values())-set(h)))
ids=sorted(int(k.split('_')[1]) for k,_ in dt);print('label gaps',sorted(set(range(4878))-set(ids))[:1],sorted(set(range(4878))-set(ids))[-1:],len(set(range(4878))-set(ids)))
