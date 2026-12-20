"""Four-colour construction (Section 2) at many copy counts, incl. every residue class of the permutation lemma."""
import sys, os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '..')))
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import label
from mycheck import verify
n = bad = 0
for a in list(range(2, 66, 2)) + [96, 128, 160, 192, 224, 256, 288, 320]:
    for b in (3, 5, 9):
        for m in (2, 3, 4, 5, 6, 7, 8, b, b+1, 4*b-1, 4*b):
            cnt, rows = label.witness(a, b, m, True)
            try:
                ok = len(verify(a, b, m, rows)) == 4
            except AssertionError as e:
                ok = False
            n += 1; bad += not ok
            if not ok: print('BAD', a, b, m)
print('four-colour checked', n, 'bad', bad)
