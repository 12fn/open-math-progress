import random, json, sys, time
from fractions import Fraction as Fr
from count import *
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
EOPTS = [Fr(3, 2), Fr(2), Fr(5, 2)]
insts = []
def mk(n, d, kw, kz, es=None, label="generic"):
    while True:
        sites = []
        while len(sites) < n:
            a, b = rng.randrange(1, PR), rng.randrange(1, PR)
            if all(a != s[0] and b != s[1] for s in sites): sites.append((a, b))
        F, G = rand_field(d, kw, kz, rng)
        if lead_res_nonzero(F, G, d): break
    return dict(label=label, n=n, d=d, es=es or [rng.choice(EOPTS) for _ in range(n)], sites=sites,
                m=[rng.randrange(1, PR) for _ in range(n)], F=F, G=G)
# generic sweep
for n in (1, 2):
    for d in (2, 3):
        for kw, kz in ((0, 0), (1, 0), (0, 1), (1, 1)):
            if n == 2 and d == 3 and (kw, kz) in ((1, 0), (0, 1)): continue
            insts.append(mk(n, d, kw, kz, label=f"generic n{n} d{d} pat{kw}{kz}"))
insts.append(mk(2, 2, 0, 0, es=[Fr(5, 2), Fr(5, 2)], label="generic n2 d2 5/2,5/2"))
insts.append(mk(2, 3, 1, 1, es=[Fr(3, 2), Fr(5, 2)], label="generic n2 d3 pat11 3/2,5/2"))
json.dump([dict(i, es=[str(e) for e in i['es']], F=[[k[0], k[1], v] for k, v in i['F'].items()],
                G=[[k[0], k[1], v] for k, v in i['G'].items()]) for i in insts], open(f"insts_{sys.argv[1] if len(sys.argv)>1 else 7}.json", "w"))
for inst in insts:
    n, d = inst['n'], inst['d']
    ls = [deg_restrict(inst['F'], 'z', a, d) for a, b in inst['sites']]
    hs = [deg_restrict(inst['G'], 'w', b, d) for a, b in inst['sites']]
    f = formula(inst['es'], d, ls, hs)
    t0 = time.time()
    rad = f <= 120
    v = run(inst, radical=rad)
    print(f"{inst['label']:32s} es={[str(e) for e in inst['es']]} l={ls} h={hs} formula={f} vdim={v[0]} rad={v[1] if rad else '-'} {'OK' if v[0]==f else 'MISMATCH'} ({time.time()-t0:.1f}s)", flush=True)
