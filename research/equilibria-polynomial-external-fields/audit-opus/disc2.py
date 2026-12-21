"""At each nontrivial discriminant factor, adjoin a root a of it (C=a over GF(p^k)) and compare length vs formula, distinct pts."""
import sys, re, subprocess
from fractions import Fraction as Fr
sys.argv = [sys.argv[0], sys.argv[1]]
src = open("disc.py").read().split("n = len(es)")[0]
cfg = sys.argv[1]
exec(src)
from count import formula
n = len(es)
log = open(f"disc_{cfg}.log").read()
facs = re.findall(r"_\[\d+\]=(C\^[^\n]*)", log)
rs = [f"r{i}" for i in range(n)]
P = "*".join(f"r{i}^{e.numerator}" for i, e in enumerate(es))
def cof(i): return "*".join([f"r{k}^{es[k].numerator}" for k in range(n) if k != i] or ["1"])
Fs = str(sp.expand(F0)).replace('**', '^'); Gs = str(sp.expand(G0)).replace('**', '^')
eqs = [f"r{i}^{e.denominator}-(z-{S[i][0]})*(w-{S[i][1]})" for i, e in enumerate(es)]
eqs.append(f"({Fs}+a)*{P}-(" + "+".join(f"{m[i]}*(z-{S[i][0]})*{cof(i)}" for i in range(n)) + ")")
eqs.append(f"({Gs})*{P}-(" + "+".join(f"{m[i]}*(w-{S[i][1]})*{cof(i)}" for i in range(n)) + ")")
eqs.append("T*" + "*".join(rs) + "-1")
d = sp.Poly(F0, z, w).total_degree()
for fac in facs:
    deg = int(re.match(r"C\^(\d+)", fac).group(1))
    if deg > 11: continue
    mp = fac.replace("C", "a")
    scr = f"""LIB "primdec.lib"; ring R=(32003,a),(z,w,{','.join(rs)},T),dp; minpoly={mp}; ideal I={','.join(eqs)};
ideal J=std(I); print(vdim(J)); ideal K=std(radical(J)); print(vdim(K)); quit;"""
    out = subprocess.run([SING, "-q"], input=scr, capture_output=True, text=True, timeout=3000).stdout.split()
    print(cfg, f"factor deg {deg}: length={out[0]} distinct={out[1]} (generic config: l=h=d expected)", flush=True)
