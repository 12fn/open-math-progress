"""Sampled witness checks at larger parameters (folder generators, audit checker)."""
import sys, os, random
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '..')))
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import label
from mycheck import verify
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
cases = set()
# four-colour construction, wide
for _ in range(60):
    a = random.choice([2, 4, 6, 8, 10, 14, 16, 18, 30, 34, 64]); b = random.choice([3, 5, 7, 27, 29, 31, 33, 41]); m = random.randint(2, 4*b+6)
    cases.add((a, b, m, True))
# even m, b>=31 (Section 3) and boundary m in candidate range
for b in (31, 33, 35, 41):
    lo = -(-(4*b-4)//3)
    for m in sorted({lo + (lo % 2), lo + 1 + (lo % 2) , 2*b-2, 2*b, 2*b+2, 4*b-2}):
        if m % 2 == 0:
            for a in (2, 4, 6):
                cases.add((a, b, m, False))
# boundary cases m=4b-1 small b
for b in range(3, 26, 2):
    for a in (4, 6, 8, 12, 16, 20, 24, 32):
        cases.add((a, b, 4*b-1, False))
n = bad = skipped = 0
for a, b, m, four in sorted(cases):
    k, meth = label.result(a, b, m)
    if not four and k != 3:
        skipped += 1; continue
    want = 4 if four else 3
    try:
        cnt, rows = label.witness(a, b, m, four)
        cols = verify(a, b, m, rows)
        ok = len(cols) == want
    except Exception as e:
        ok = False; cols = repr(e)
    n += 1
    if not ok:
        bad += 1; print('BAD', a, b, m, four, meth, cols if isinstance(cols, str) else len(cols))
print('sampled', n, 'bad', bad, 'skipped(non-3 classification)', skipped)
