"""Independent Groebner count (Singular, GF(32003)) of the equilibrium scheme with r_i != 0.
Equations: r_i^q_i=(z-a_i)(w-b_i); F*P - sum m_i (z-a_i) P/r_i^p_i ; G*P - ...; T*prod r_i - 1.
Length = vdim of the localized ideal (multiplicities included)."""
import random, subprocess, sys, json, os
from fractions import Fraction
PR = 32003
SING = os.path.join(os.path.dirname(__file__), ".venv/lib/python3.12/site-packages/sage_wheels/bin/Singular")

def poly_str(coeffs):  # coeffs: dict (i,j)->c  for z^i w^j
    terms = [f"({c})*z^{i}*w^{j}" for (i, j), c in coeffs.items() if c % PR]
    return "+".join(terms) if terms else "0"

def deg_restrict(coeffs, var, val, d):
    # degree in the other variable after substituting var=val (mod PR)
    out = {}
    for (i, j), c in coeffs.items():
        if var == 'z': k, e = j, i
        else: k, e = i, j
        out[k] = (out.get(k, 0) + c * pow(val, e, PR)) % PR
    ks = [k for k, c in out.items() if c]
    return max(ks) if ks else None

def lead_res_nonzero(F, G, d):
    # resultant of binary forms F_d, G_d nonzero <=> no common projective zero; test via sympy mod PR
    import sympy as sp
    t = sp.symbols('t')
    fd = sum(c * t**i for (i, j), c in F.items() if i + j == d)  # dehomogenize w=1: z=t
    gd = sum(c * t**i for (i, j), c in G.items() if i + j == d)
    pf, pg = sp.Poly(fd, t, modulus=PR), sp.Poly(gd, t, modulus=PR)
    # common zero at infinity (w=0) iff both z^d coeffs vanish
    if F.get((d, 0), 0) % PR == 0 and G.get((d, 0), 0) % PR == 0: return False
    if pf.is_zero or pg.is_zero: return False
    return sp.gcd(pf, pg).degree() == 0

def formula(es, d, ls, hs):
    Q = 1
    for e in es: Q *= e.denominator
    E = sum(es)
    val = d * d + E * E - sum((e - 1) ** 2 for e in es) + sum(e * (l + h) for e, l, h in zip(es, ls, hs))
    return Q * val

def run(inst, radical=False):
    n = len(inst['es']); d = inst['d']
    rs = [f"r{i}" for i in range(n)]
    vars_ = ",".join(["z", "w"] + rs + ["T"])
    P = "*".join(f"r{i}^{e.numerator}" for i, e in enumerate(inst['es']))
    eqs = []
    for i, e in enumerate(inst['es']):
        a, b = inst['sites'][i]
        eqs.append(f"r{i}^{e.denominator}-(z-({a}))*(w-({b}))")
    def cof(i):
        return "*".join([f"r{k}^{inst['es'][k].numerator}" for k in range(n) if k != i] or ["1"])
    fs = "+".join(f"({inst['m'][i]})*(z-({inst['sites'][i][0]}))*{cof(i)}" for i in range(n))
    gs = "+".join(f"({inst['m'][i]})*(w-({inst['sites'][i][1]}))*{cof(i)}" for i in range(n))
    eqs.append(f"({poly_str(inst['F'])})*{P}-({fs})")
    eqs.append(f"({poly_str(inst['G'])})*{P}-({gs})")
    eqs.append("T*" + "*".join(rs) + "-1")
    scr = f"ring R={PR},({vars_}),dp; option(redSB); ideal I={','.join(eqs)}; ideal J=std(I); print(vdim(J));"
    if radical:
        scr += 'LIB "primdec.lib"; ideal K=std(radical(J)); print(vdim(K));'
    scr += "quit;"
    out = subprocess.run([SING, "-q"], input=scr, capture_output=True, text=True, timeout=1500).stdout.split()
    return [int(x) for x in out]

def rand_field(d, kill_wd=False, kill_zd=False, rng=random):
    F = {(i, j): rng.randrange(1, PR) for i in range(d + 1) for j in range(d + 1 - i)}
    G = {(i, j): rng.randrange(1, PR) for i in range(d + 1) for j in range(d + 1 - i)}
    if kill_wd: F[(0, d)] = 0
    if kill_zd: G[(d, 0)] = 0
    return F, G
