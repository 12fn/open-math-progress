"""Product theorem by homotopy on other graphs; base coupling not needed (pins fixed)."""
from hc import *
G={'triangle+pendant':(4,cyc(3)+[(0,3)]),'triangle+path2':(5,cyc(3)+[(0,3),(3,4)]),'square+pendant':(5,cyc(4)+[(2,4)]),
'two triangles':(6,cyc(3)+[(3,4),(4,5),(5,3)]),'triangle+star':(6,cyc(3)+[(0,3),(0,4),(1,5)]),'pentagon+pendant':(6,cyc(5)+[(0,5)]),
'triangle+square':(7,cyc(3)+[(3,4),(4,5),(5,6),(6,3)]),'square+tree':(7,cyc(4)+[(0,4),(4,5),(4,6)])}
P={'triangle+pendant':12*2,'triangle+path2':48,'square+pendant':56,'two triangles':144,'triangle+star':96,'pentagon+pendant':120,'triangle+square':336,'square+tree':28*8}
for k,(v,E) in G.items():
    rng=np.random.default_rng(v);c=lambda:rng.normal()+1j*rng.normal()
    C=[(lambda z:(z,z.conjugate()))(c()) for _ in range(v)];r=[c() for _ in range(v)];t=[c() for _ in range(v)]
    R=solve(v,E,C,r,t,seed=1); print(k,'paths',R['paths'],'finished',R['finished'],'torus',R['torus'],'distinct',R['distinct'],'pred',P[k],flush=True)
