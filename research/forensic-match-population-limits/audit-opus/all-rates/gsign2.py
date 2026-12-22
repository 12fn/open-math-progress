"""Repeat of the genotype sign test with the substitution done by python-flint's own composition instead of gpos.shift."""
import sys, pickle, flint, gpos
d = pickle.load(open(sys.argv[1], 'rb')); n, e = map(gpos.fast, d['F']); g = n.gcd(e); n, e = n//g, e//g
c2 = gpos.c2; s, x = c2.gens()
for nm, P in (('den', e), ('4den-num', 4*e-n)):
    dq, dc = map(int, P.degrees())
    rev = gpos.ctx.from_dict({(dq-int(i), dc-int(j)): a for (i, j), a in P.to_dict().items()})
    R = rev.compose(1+s, 4+x, ctx=c2).to_dict()
    print(nm, 'terms', len(R), 'signs', {int(a) > 0 for a in R.values()}, 'terms free of x', sum(int(k[1]) == 0 for k in R), flush=True)
