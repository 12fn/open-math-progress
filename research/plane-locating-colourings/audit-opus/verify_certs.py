import sys, glob, os, time
from plane import GF, build_plane, graph, is_NL, is_locating, plane_axioms
CERT = os.path.join(os.path.dirname(__file__), '..', 'certificates')
res = []
for fn in sorted(glob.glob(os.path.join(CERT, '[0-9]*.txt')), key=lambda s: int(os.path.basename(s)[:-4])):
    rows = open(fn).read().split('\n')
    hdr = list(map(int, rows[0].split()))
    if len(hdr) != 3: continue
    q, k, f = hdr
    F = GF(q, f)
    P2L, L2P = build_plane(F)
    n = q*q+q+1
    pc = list(map(int, rows[1].split())); lc = list(map(int, rows[2].split()))
    assert len(pc) == n and len(lc) == n, fn
    col = pc + lc
    used = len(set(col))
    adj = graph(P2L, L2P)
    ok, why = is_NL(adj, col)
    loc = is_locating(adj, col)[0] if q <= 32 else None
    ax = plane_axioms(P2L, L2P) if q <= 32 else None
    print(q, 'k_hdr', k, 'used', used, 'NL', ok, why, 'locating', loc, 'axioms', ax, '<=q', used <= q, '<=floor((q+1)/2)', used <= (q+1)//2, flush=True)
