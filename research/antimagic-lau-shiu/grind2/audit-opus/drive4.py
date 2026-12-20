"""Unbounded-a claims (Sections 6,7,9,11,12): witnesses at copy counts beyond the finite grids."""
import sys, os, random
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '..')))
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import label
from mycheck import verify
random.seed(7)
def v2(n): return (n & -n).bit_length() - 1
n = bad = opn = 0
opens = []
for a in (34, 36, 40, 48, 50, 56, 64, 72, 80, 96, 104, 120, 136, 160):
    for b in range(3, 26, 2):
        ms = [m for m in range(b+1, 4*b) if 4*b-3*m <= 4 and a % 2**v2(m-b) == 0]
        if not ms: continue
        pick = set(random.sample(ms, min(3, len(ms)))) | {ms[0], ms[-1]}
        if 4*b-1 in ms: pick.add(4*b-1)
        for m in sorted(pick):
            k, meth = label.result(a, b, m)
            if k is None:
                opn += 1; opens.append((a, b, m)); continue
            if k != 3: print('UNEXPECTED', a, b, m, k, meth); bad += 1; continue
            try:
                cnt, rows = label.witness(a, b, m)
                ok = len(verify(a, b, m, rows)) == 3
            except Exception as e:
                ok = False; print('ERR', a, b, m, meth, repr(e)[:100])
            n += 1; bad += not ok
            if not ok: print('BAD', a, b, m, meth)
print('large-a three-colour checked', n, 'bad', bad, 'classified open', opn, opens)
