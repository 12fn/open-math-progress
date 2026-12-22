from math import prod
from strips import bounds
W=dict(tdT=(3,12,12),tS=(4,8,8),tmT=(4,6,12),dT=(6,6,6),mT=(3,6,3,6),mmT=(3,4,6,4),S=(4,)*4,E=(3,3,3,4,4),Q=(3,3,4,3,4),H=(3,3,3,3,6),T=(3,)*6)
rs=dict(tdT=2**(1/3)*11**(1/6),tS=21**.25,tmT=3**(1/6)*805**(1/12),dT=5**.5,mT=20**(1/3),mmT=2**(1/3)*3**.5*5**(1/6),S=3,E=2*3**.5,Q=2*3**.5,H=2**(4/3)*5**(1/6),T=4)
ds=dict(tdT=6**(2/3),tS=14**.5,tmT=2*7**(1/3),dT=4,mT=3,mmT=3,S=3,E=2**(4/3),Q=2**(4/3),H=2**(4/3),T=5**.5)
sp=dict(S='S',T='dT',dT='T')
for n,w in W.items():
    d=sp.get(n,'d'+n)
    print(n,w,'product',round(prod((p-1)**(1/p) for p in w),9),'threshold',round(rs[n],6),'U',bounds[n]['U']/1e6,bounds[n]['U']/1e6<rs[n],'| dual product',round((len(w)-1)**(2/(len(w)-2)),6),'threshold',round(ds[n],6),'U',bounds[d]['U']/1e6,bounds[d]['U']/1e6<ds[n])
print('3^(1/4)5^(1/6)11^(1/12)',3**.25*5**(1/6)*11**(1/12),'7147^(1/12)',7147**(1/12),7245**(1/12))
inf=dict(tS=(2.032649948,2.077301063),mT=(2.481974714,2.632503652),E=(3.142411228,3.298937504),Q=(3.142411228,3.299213098),dT=(2.106218408,2.161128567),S=(2.830007782,2.862213752),T=(3.737371971,3.780466270))
for n,(a,b) in inf.items(): print(n,'lower proved',bounds[n]['L']/1e6>=a,'upper proved',bounds[n]['U']/1e6<=b)
deg={n:len(w) for n,w in W.items()}
for fam,f in (('primal',lambda n:(deg[n],n)),('dual',lambda n:(2*deg[n]/(deg[n]-2),sp.get(n,'d'+n)))):
    x=[f(n) for n in W];print(fam,all(bounds[a]['U']<bounds[b]['L'] for p,a in x for q,b in x if p<q-1e-9))
