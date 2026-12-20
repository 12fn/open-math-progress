import warnings, json, itertools; warnings.filterwarnings("ignore")
import snappy
from spherogram import Link
cert=json.load(open("../certificate.json"))
L=Link(cert["pd"]); T=snappy.Link('L11a496')
E1,E2=L.exterior(),T.exterior()
isos=E1.is_isometric_to(E2, return_isometries=True)
print("isometric to SnapPy table L11a496:", len(isos)>0, "count", len(isos))
ok=[iso for iso in isos if iso.extends_to_link()]
print("isometries extending to link (meridian->meridian):", len(ok))
# lattice arithmetic: weights 2,2,2,1
B=lambda v,w: 2*(v[0]*w[0]+v[1]*w[1]+v[2]*w[2])+v[3]*w[3]
R=range(-3,4)
V=list(itertools.product(R,repeat=4))
sq4=[v for v in V if B(v,v)==4]; sq7=[v for v in V if B(v,v)==7]
pairs=[(x,z) for x in sq4 for z in sq7 if B(x,z)==-2]
trip=[(x,y,z) for x in sq4 for y in sq4 for z in sq7 if B(x,z)==-2 and B(y,z)==-2 and B(x,y)==0]
print("counts", len(sq4), len(sq7), len(pairs), len(trip))
import numpy as np
G=np.array(cert["gram"]); print("det G", round(np.linalg.det(G)), "eig", np.linalg.eigvalsh(G))
