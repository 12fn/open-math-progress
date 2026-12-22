"""Verify the spanning surfaces that give the upper bounds. No optimization, no enumeration."""
import json
import regina as R
from pathlib import Path
from database_knotinfo import link_list
NAMES=['12n_'+str(i) for i in (113,140,201,206,227,266,364,365,671,682,698,766,771,781,788,819,847,865,882,883)]
TWO=['11n_179','12n_669']
ALL=TWO+NAMES
ROOT=Path(__file__).resolve().parent
def rank(name):return 3 if name=='12n_113' else 4
def witness(name):
    return json.loads((ROOT/('two-knots' if name in TWO else 'upper')/(name+'.json')).read_text())
def need(x,why):
    if not x:raise ValueError(why)
def state(pd,mask,b):
    n=len(pd)
    need(type(mask)==int and 0<=mask<2**n,'state')
    pairs=[]; conflict=False
    for i,(a,u,c,v) in enumerate(pd):
        need(c==a%(2*n)+1 and (u%(2*n)+1==v or v%(2*n)+1==u),'direction')
        if mask>>i&1:u,v=v,u
        conflict |= u%(2*n)+1==v
        pairs.extend([(a,u),(c,v)])
    need(conflict,'orientability')
    parts=[{j} for j in range(1,2*n+1)]
    for x,y in pairs:
        comp=[s for s in parts if x in s or y in s]
        parts=[s for s in parts if s not in comp]+[set.union(*comp)]
    need(1+n-len(parts)==b,'rank')
    return ('state',mask,len(parts))

def verify(name,pd,d):
    need(pd==d['pd'] and all(type(x)==int for p in d['pd'] for x in p),'wrong PD')
    link=R.Link.fromPD(pd)
    need(link.countComponents()==1,'components')
    b=rank(name)
    if 'mask' in d:
        return state(pd,d['mask'],b)
    need(d['seed']==0,'seed')
    R.RandomEngine.reseedWithDefault()
    t=link.complement()
    t.idealToFinite()
    t.intelligentSimplify()
    need(t.isValid() and t.isOrientable() and t.countVertices()==1 and
         t.countBoundaryTriangles()==2 and t.isoSig()==d['sig'],'compact triangulation')
    v=d['coords']
    need(len(v)==7*t.size() and all(type(i)==int and 0<=i<=100 for i in v),'coordinates')
    for i in range(t.size()):
        need(sum(a>0 for a in v[7*i+4:7*i+7])<=1,'quads')
        tet=t.tetrahedron(i)
        for f in range(4):
            nb=tet.adjacentTetrahedron(f)
            if nb is None:continue
            p=tet.adjacentGluing(f)
            def arcs(k,x,y):return v[7*k+x]+v[7*k+3+(x^y)]
            for a in range(4):
                if f!=a:need(arcs(i,a,f)==arcs(nb.index(),p[a],p[f]),'normal arcs')
    s=R.NormalSurface(t,R.NS_STANDARD,v)
    need(s.embedded() and s.isConnected() and not s.isOrientable() and
         s.countBoundaries()==1 and s.eulerChar()==1-b,'surface topology')
    m=d['mer']
    cuts=[int(t.boundaryComponent(0).edge(i).index()!=m) for i in range(3)]
    need(sum(cuts)==2 and s.edgeWeight(m)==1,'boundary')
    fill=R.Triangulation3(t)
    need(fill.fillTorus(*cuts) and fill.isSphere(),'meridian filling')
    return ('normal',t.size(),sum(v),m)
if __name__=='__main__':
    rows={r['name']:r for r in link_list()[1:]}
    for name in ALL:
        print(name,verify(name,json.loads(rows[name]['pd_notation']),
                      witness(name)),flush=True)
