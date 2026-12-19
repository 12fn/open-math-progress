"""Diagnose section-3 construction at feasible q (general-position filter dropped, since at
computable q it essentially never holds); report per side: largest unmarked word group (must be <= u),
same-colour marked clashes (must be 0), noncentre words of size <=1 (must be 0)."""
import random, math, sys
from fastplane import build
q = int(sys.argv[1]); u = int(sys.argv[2]) if len(sys.argv) > 2 else None; tt = int(sys.argv[3]) if len(sys.argv) > 3 else None
P2L, L2P = build(q); n = len(P2L); L = math.log2(n)
u = u or math.ceil(math.sqrt(L/2)); t = tt or math.ceil(L)+2*u+9
Lsets = [set(s) for s in L2P]
rng = random.Random(5)
print('q', q, 't', t, 'u', u, 'palette', t+2*u, flush=True)
for att in range(6):
    P = rng.sample(range(n), t); g = [rng.choice(P2L[p]) for p in P]
    exL = [ {g[i]} | {l for l in P2L[P[i]] if any(P[j] in Lsets[l] for j in range(t) if j != i)} for i in range(t)]
    exP = [ {P[i]} | {x for x in L2P[g[i]] if any(x in Lsets[g[j]] for j in range(t) if j != i)} for i in range(t)]
    ml, mp = {}, {}
    for i in range(t):
        for l in P2L[P[i]]:
            if l not in exL[i] and rng.randrange(2): ml[l] = i
        for x in L2P[g[i]]:
            if x not in exP[i] and rng.randrange(2): mp[x] = i
    stats = []
    for marks, nb, om, cent in ((mp, P2L, ml, set(P)), (ml, L2P, mp, set(g))):
        grp = {}; small = 0; clash = 0; seen = set()
        for v in range(n):
            w = frozenset(om[x] for x in nb[v] if x in om)
            if v in marks:
                key = (marks[v], w); clash += key in seen; seen.add(key)
            else:
                grp[w] = grp.get(w, 0) + 1
            if v not in cent and len(w) <= 1: small += 1
        stats.append(dict(maxgroup=max(grp.values()), marked_clash=clash, small_words=small))
    print(att, stats, flush=True)
    # build the full colouring as in proof.md section 3 and check NL with the independent checker
    from plane import graph, is_NL
    col = [None] * (2 * n); okb = True
    for side, (marks, nb, om) in enumerate(((mp, P2L, ml), (ml, L2P, mp))):
        grp = {}
        for v in range(n):
            if v in marks: col[side*n+v] = marks[v]; continue
            w = frozenset(om[x] for x in nb[v] if x in om); c = grp.get(w, 0)
            if c >= u: okb = False
            col[side*n+v] = t + side*u + min(c, u-1); grp[w] = c + 1
    if okb:
        r = is_NL(graph(P2L, L2P), col)
        print('   colouring built: NL=%s, colours used=%d (claimed bound ceil(L)+4ceil(sqrt(L/2))+9=%d)' % (r[0], len(set(col)), math.ceil(L)+4*math.ceil(math.sqrt(L/2))+9), flush=True)
