import json, itertools, warnings
warnings.filterwarnings("ignore")
import snappy, spherogram
from spherogram import Link
cert = json.load(open("../certificate.json"))
pd = cert["pd"]
L = Link(pd)
print("components", len(L.link_components), "crossings", len(L.crossings))
print("component edge sets?", [len(c) for c in L.link_components])
print("linking matrix", L.linking_matrix())
print("signature", L.signature())
try:
    print("nullity?", L.signature(new_convention=True))
except Exception as e: print("sig new conv err", e)
print("determinant", L.determinant())
print("alexander", L.alexander_polynomial())
print("jones", L.jones_polynomial())
# crossing signs
print("crossing signs (spherogram order)", [c.sign for c in L.crossings])
# Seifert matrix and Conway polynomial
V = L.seifert_matrix()
import sympy as sp
Vm = sp.Matrix(V)
print("Seifert size", Vm.shape)
z = sp.symbols('z'); s = sp.symbols('s')  # s = t^{1/2}
M = s*Vm - (1/s)*Vm.T
det = sp.expand(sp.simplify(M.det()))
# Conway: Delta(s) with z = s - 1/s
print("det(sV - s^-1 V^T) =", sp.factor(det))
# express in z: find polynomial p with p(s-1/s)=det
deg = 12
cs = sp.symbols('c0:%d'%(deg+1))
p = sum(cs[i]*(s-1/s)**i for i in range(deg+1))
eqs = sp.Poly(sp.expand((p-det)*s**(deg+2)), s).coeffs()
sol = sp.solve(eqs, cs)
conway = sum(sol.get(cs[i], cs[i])*z**i for i in range(deg+1))
print("Conway (if lk sign convention matches) =", sp.expand(conway))
# symmetric form signature/nullity
Sm = Vm + Vm.T
ev = [complex(e) for e in sp.Matrix(Sm).evalf().eigenvals(multiple=True)] if False else None
import numpy as np
w = np.linalg.eigvalsh(np.array(Sm.tolist(), dtype=float))
print("V+V^T: pos", sum(w>1e-9), "neg", sum(w<-1e-9), "zero", sum(abs(w)<1e-9))
# compare with table
T = snappy.Link('L11a496')
E1 = L.exterior(); E2 = T.exterior()
print("vol", E1.volume(), E2.volume())
isos = E1.is_isometric_to(E2, return_isometries=True)
print("num isometries", len(isos))
for iso in isos[:4]:
    print(iso)
print("table link lk", T.linking_matrix(), "sig", T.signature())
print("table jones", T.jones_polynomial())
