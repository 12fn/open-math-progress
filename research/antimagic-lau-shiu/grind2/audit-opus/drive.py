"""Audit driver: classification consistency + witness verification with mycheck.verify.
Uses the folder's generators (label.result / label.witness) only as a source of
labellings; every labelling is checked by the independent mycheck.verify.
Usage: python3 drive.py classify | python3 drive.py witness AMAX BMAX [four]
"""
import sys, time, os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '..')))
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import label
from mycheck import verify

def v2(n):
    return (n & -n).bit_length() - 1

def candidate(a, b, m):
    return b < m <= 4*b-1 and 4*b-3*m <= 4 and a % (2**v2(m-b)) == 0 and not (a == 2 and m == 4*b-1)

mode = sys.argv[1]
if mode == 'classify':
    bad = 0; opens = []
    for a in range(2, 129, 2):
        for b in range(3, 26 if a <= 32 else 4, 2):
            for m in range(2, 4*b+4):
                k, meth = label.result(a, b, m)
                c = candidate(a, b, m)
                if (not c and k != 4) or (c and k == 4):
                    bad += 1; print('MISMATCH', a, b, m, k, meth, c)
                if k is None:
                    opens.append((a, b, m))
    print('classification mismatches', bad, 'open in grid', len(opens), opens[:20])
    # spot checks of named cases
    for t in [(2,3,7),(2,3,6),(2,3,8),(144,3,11),(2,27,37),(4,3,5),(2,3,11),(4,3,11),(8,3,11),(2,5,7),(2,5,9),(4,5,9),(2,9,10),(2,9,11)]:
        print(t, label.result(*t), 'candidate' if candidate(*t) else 'non-candidate')
elif mode == 'witness':
    AM, BM = int(sys.argv[2]), int(sys.argv[3]); four = len(sys.argv) > 4
    n = bad = 0
    for a in range(2, AM+1, 2):
        for b in range(3, BM+1, 2):
            for m in range(2, 4*b+2):
                k, meth = label.result(a, b, m)
                if four:
                    want = 4
                else:
                    if k != 3: continue
                    want = 3
                try:
                    cnt, rows = label.witness(a, b, m, four)
                except Exception as e:
                    print('GENFAIL', a, b, m, meth, e); bad += 1; continue
                try:
                    cols = verify(a, b, m, rows)
                    ok = len(cols) == want and cnt == want
                except AssertionError as e:
                    ok = False; cols = str(e)
                n += 1
                if not ok:
                    bad += 1; print('BAD', a, b, m, meth, cols if isinstance(cols, str) else len(cols))
    print('witness mode', 'four' if four else 'three', 'checked', n, 'bad', bad)
