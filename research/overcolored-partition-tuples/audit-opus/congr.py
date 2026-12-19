"""Test the nine congruences, the two extra progressions and controls, from (1.2) mod 5 (audit-opus)."""
import sys, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from ser import B_series, int_B

G1 = [(5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5)]
G2 = [(5,3,2),(4,5,5),(1,3,2),(4,1,9)]

N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000

# 1. validate the fast mod-5 engine against exact integers
M = 300
for t in G1 + G2:
    fast = B_series(*t, M)
    exact = [x % 5 for x in int_B(*t, M)]
    assert fast == exact, t
print(f'fast mod-5 engine == exact integer expansion through q^{M} for all nine')

allok = True
for grp, claimed, extra in ((G1, 10, 15), (G2, 20, 5)):
    for t in grp:
        t0 = time.time()
        b = B_series(*t, N)
        res = {}
        for c in range(25):
            idx = range(c, N + 1, 25)
            nz = sum(1 for i in idx if b[i] % 5)
            res[c] = (len(idx), nz)
        cnt, nz = res[claimed]
        cnt2, nz2 = res[extra]
        if nz or nz2:
            allok = False
        zero_classes = sorted(c for c in res if res[c][1] == 0)
        # mod 5 classes 5n+j for j != 0
        nz5 = {j: sum(1 for i in range(j, N + 1, 5) if b[i] % 5) for j in range(5)}
        print(f'{t}: 25n+{claimed}: {cnt} tested, {nz} nonzero | 25n+{extra}: {cnt2} tested, {nz2} nonzero | '
              f'all-zero classes mod 25: {zero_classes} | nonzero counts by residue mod 5: {nz5} | '
              f'controls(nonzero count) 25n+0:{res[0][1]} 25n+5:{res[5][1]} 25n+20:{res[20][1]} 25n+10:{res[10][1]} | {time.time()-t0:.1f}s',
              flush=True)
print('ALL CLAIMED CLASSES ZERO' if allok else 'FAILURE FOUND')
