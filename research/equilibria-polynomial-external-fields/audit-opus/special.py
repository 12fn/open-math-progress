import random, sympy as sp
from fractions import Fraction as Fr
from count import *
z, w = sp.symbols('z w')
rng = random.Random(11)
def todict(expr):
    p = sp.Poly(sp.expand(expr), z, w)
    return {m: int(c) % PR for m, c in zip(p.monoms(), p.coeffs())}
def R(): return rng.randrange(1, 1000)
def case(label, es, sites, m, F, G, expect_formula=True):
    d = max(sp.Poly(F, z, w).total_degree(), sp.Poly(G, z, w).total_degree())
    Fd, Gd = todict(F), todict(G)
    inst = dict(es=es, sites=sites, m=m, F=Fd, G=Gd, d=d)
    ls = [deg_restrict(Fd, 'z', a % PR, d) for a, b in sites]
    hs = [deg_restrict(Gd, 'w', b % PR, d) for a, b in sites]
    lead = lead_res_nonzero(Fd, Gd, d)
    adm = lead and all(x is not None and x >= d - 1 for x in ls + hs)
    f = formula(es, d, ls, hs) if all(x is not None for x in ls + hs) else None
    v = run(inst, radical=True)
    status = ("OK" if v[0] == f else "MISMATCH") if adm else f"(outside hyp: lead={lead})"
    print(f"{label:46s} d={d} es={[str(e) for e in es]} l={ls} h={hs} formula={f} vdim={v[0]} distinct={v[1]} {status}", flush=True)
x1, y1 = z - 1, w - 1
# paper's double-point example and leading-form counterexample
for e in (Fr(3, 2), Fr(2), Fr(5, 2)):
    case("paper double pt F=x+y,G=-x+3y", [e], [(1, 1)], [7], x1 + y1, -x1 + 3 * y1)
    case("leading forms coincide F=G=x+y", [e], [(1, 1)], [1], x1 + y1, x1 + y1)
es2 = [Fr(3, 2), Fr(2)]
S = [(3, 5), (7, 11)]
(a1, b1), (a2, b2) = S
# d=1 reductions to base: identity field, one cross coeff, two cross coeffs (expect 24,31,38)
case("d1 identity field (base)", es2, S, [2, 3], z, w)
case("d1 one cross coefficient", es2, S, [2, 3], z + 5 * w, w)
case("d1 two cross coefficients", es2, S, [2, 3], z + 5 * w, w + 7 * z)
# field vanishing at a site
case("d2 F,G vanish at site 1", es2, S, [2, 3], (z - a1) * (z + w + 1) + (w - b1) * 3, (w - b1) * (z - 2 * w + 5) + 4 * (z - a1))
# double root of G(z,b1) and F(a1,w)
case("d2 G(z,b1),F(a1,w) double roots", es2, S, [2, 3], (w - 9) ** 2 + (z - a1) * (z + 2 * w + 1), (z - 4) ** 2 + (w - b1) * (w + 3 * z - 2))
# d3 triple roots
case("d3 triple roots on site lines", es2, S, [5, 3], (w - 9) ** 3 + (z - a1) * (z * z + w * z + 1), (z - 4) ** 3 + (w - b1) * (2 * w * w + 3 * z * w - 2))
# field zero line through crossing (a1,b2) and (a2,b1)
case("d2 field zeros at crossings", es2, S, [2, 3], (z - a1) * (w - b2) + (z - a2) * (w - b1) * 0 + (z - a1) * (z - a2) + 0*w, (w - b1) * (z - a2) + 2 * (w - b1) * (w - b2))
# root of G(z,b1) equal to a2 and root of F(a2,w) equal to b1
case("d2 site-line root hits other site", es2, S, [2, 3], (w - b1) * (w + 1) + (z - a2) * (z + w + 3), (z - a2) * (z + 2) + (w - b1) * (w - z + 4))
# pattern with l=d-1 and repeated root, both es nonintegral
case("d2 l=1 h=1 repeated roots 3/2,5/2", [Fr(3, 2), Fr(5, 2)], S, [2, 3], z * z + (z - a1) * w + 0 + 1 + (z - a2) * w * 0 + 2 * z, w * w + z * (w - b1) + 3 * w * 0 + 1)
# small integer coefficients (symmetric structure)
case("d2 symmetric F=z^2+w^2,G=zw+1", [Fr(2), Fr(2)], [(1, 2), (2, 1)], [1, 1], z * z + w * w, z * w + 1)
case("d2 symmetric masses equal 3/2,3/2", [Fr(3, 2), Fr(3, 2)], [(1, -1), (-1, 1)], [1, 1], z * z - w * w + 1, z * w)
# outside hypotheses: restricted degree drop to d-2
case("OUTSIDE: l drops to d-2", es2, S, [2, 3], z * z + (z - a1) * w, w * w + z)
