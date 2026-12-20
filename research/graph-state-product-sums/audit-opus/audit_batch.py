"""Independent check of certificates/batch.txt against instances.txt and bounds.csv.
Products are expanded with numpy complex128 Kronecker products; every entry is a Gaussian integer of
magnitude << 2^53, so float arithmetic is exact here (we additionally assert integrality)."""
import numpy as np, csv
FAC = {'0': (1, 0), '1': (0, 1), '+': (1, 1), '-': (1, -1), 'i': (1, 1j), 'j': (1, -1j)}
from audit_c import cut_rank

inst = {}
for line in open("../instances.txt"):
    k, n, e, *ed = line.split(); inst[int(k)] = (int(n), e, [(int(p[0]), int(p[1])) for p in ed])
bounds = {int(r['class']): r for r in csv.DictReader(open("../certificates/bounds.csv"))}

def F(n, E):
    x = np.arange(2**n); bits = [(x >> (n-1-v)) & 1 for v in range(n)]
    q = np.zeros(2**n, int)
    for u, v in E: q += bits[u]*bits[v]
    return np.where(q % 2, -1, 1).astype(complex)

bad = []; rows = 0; exact = 0; seen = set()
for line in open("../certificates/batch.txt"):
    tok = line.split(); k = int(tok[0]); A = [int(c) for c in tok[1]]
    sa, sb = map(int, tok[2].split(',')); scale = complex(sa, sb)
    n, e, E = inst[k]; tot = np.zeros(2**n, complex); terms = 0
    for t in tok[3:]:
        c, d, w = t.split(','); assert len(w) == n
        v = np.array([complex(int(c), int(d))])
        for ch in w: v = np.kron(v, np.array(FAC[ch], complex))
        tot += v; terms += 1
    ok_sum = np.array_equal(tot, scale*F(n, E)) and np.all(tot.real == np.round(tot.real)) and scale != 0
    lo, hi = map(int, e.split('<')); old_upper = 2**hi
    cr = cut_rank(n, E, A); lower = 2**len(A)
    b = bounds[k]
    ok_row = (ok_sum and cr == len(A) and terms < old_upper and int(b['certified_upper']) == terms
              and int(b['old_upper']) == old_upper and int(b['cut_lower']) == lower
              and int(b['exact_by_cut']) == (terms == lower) and lower >= 2**lo)
    rows += 1; exact += (terms == lower); seen.add(k)
    if not ok_row: bad.append(k)
missing = sorted(set(inst) - seen)
print(f"batch rows checked: {rows}; failures: {bad[:10]} ({len(bad)}); exact-by-cut rows: {exact}; "
      f"instances without a batch row: {missing}; csv rows: {len(bounds)}")
