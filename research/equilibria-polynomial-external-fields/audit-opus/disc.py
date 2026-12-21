"""Find a special constant C where solutions collide (non-reduced fiber), then verify length there."""
import sys, subprocess, sympy as sp
from fractions import Fraction as Fr
from count import *
z, w = sp.symbols('z w')
def todict(expr):
    p = sp.Poly(sp.expand(expr), z, w); return {m: int(c) % PR for m, c in zip(p.monoms(), p.coeffs())}
cfg = sys.argv[1]
if cfg == "n1d2":
    es, S, m = [Fr(3, 2)], [(3, 5)], [2]
    F0 = z*z + 3*z*w - 2*w*w + 5*z - w; G0 = 2*z*z - z*w + w*w + 3*w + 7*z
elif cfg == "n2d1":
    es, S, m = [Fr(3, 2), Fr(2)], [(3, 5), (7, 11)], [2, 3]
    F0 = z + 5*w; G0 = w + 7*z
else:
    es, S, m = [Fr(2), Fr(2)], [(3, 5), (7, 11)], [2, 3]
    F0 = z*z + 3*z*w - 2*w*w + 5*z - w; G0 = 2*z*z - z*w + w*w + 3*w + 7*z
n = len(es)
rs = [f"r{i}" for i in range(n)]
P = "*".join(f"r{i}^{e.numerator}" for i, e in enumerate(es))
def cof(i): return "*".join([f"r{k}^{es[k].numerator}" for k in range(n) if k != i] or ["1"])
Fs = str(sp.expand(F0)).replace('**', '^'); Gs = str(sp.expand(G0)).replace('**', '^')
eqs = [f"r{i}^{e.denominator}-(z-{S[i][0]})*(w-{S[i][1]})" for i, e in enumerate(es)]
eqs.append(f"({Fs}+C)*{P}-(" + "+".join(f"{m[i]}*(z-{S[i][0]})*{cof(i)}" for i in range(n)) + ")")
eqs.append(f"({Gs})*{P}-(" + "+".join(f"{m[i]}*(w-{S[i][1]})*{cof(i)}" for i in range(n)) + ")")
eqs.append("T*" + "*".join(rs) + "-1")
vs = ",".join(["z", "w"] + rs + ["T"])
scr = f"""LIB "matrix.lib"; ring R={PR},({vs},C),dp; ideal I={','.join(eqs)};
matrix Jm=jacob(I); poly dt=det(submat(Jm,1..{n+3},1..{n+3}));
ideal J=I,dt; ideal K=eliminate(J,{'*'.join(['z','w']+rs+['T'])}); print(K); print(factorize(K[1])); quit;"""
print(subprocess.run([SING, "-q"], input=scr, capture_output=True, text=True, timeout=3000).stdout[-3000:])
