from load import rows
import ind;from ind import *
import collections
R=[r for r in rows() if r['name']!='Name']
rnd=random.Random(1);S=rnd.sample(R,60)
for ch in itertools.product((-1,0,1),repeat=2):
    ind.CH=list(ch);st=collections.Counter()
    for r in S:
        n,w=J(r['braid_notation']) if r.get('braid_notation','').startswith('{') else (0,0)
        if not n:st['nobraid']+=1;continue
        p=PD(r);V=braidV(n,w);H=sym(V)
        st['al',same_alex(p.alex,lambda t:valex(V,t))]+=1
        a,b,z=inertia(H);s,mu,nz,d=p.signature()
        st['sg',(a-b)==-(s-mu),(b-a)==-(s-mu)]+=1
    print(ch,dict(st))
