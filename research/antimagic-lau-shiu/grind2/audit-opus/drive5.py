"""Interior odd-m claim for b<=25 at very large a: classification for all even a<=2000, witnesses at a few huge a."""
import sys, os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '..')))
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import label
from mycheck import verify
def v2(n): return (n & -n).bit_length() - 1
opens = 0
count = 0
for a in range(2, 2001, 2):
    for b in range(3, 26, 2):
        for m in range(b+2, 4*b-2, 2):  # odd m, b < m <= 4b-3
            if m % 2 == 0 or 4*b-3*m > 4 or a % 2**v2(m-b): continue
            count += 1
            k, meth = label.result(a, b, m)
            if k != 3: opens += 1; print('OPEN/!=3', a, b, m, k, meth)
print('interior odd-m, b<=25, a<=2000: non-3 classifications =', opens, 'of', count)
n = bad = 0
for a, b, m in [(250, 3, 5), (256, 3, 5), (512, 3, 9), (1000, 5, 7), (998, 7, 9), (1024, 5, 13), (600, 9, 11), (400, 15, 19), (300, 21, 27), (256, 11, 43), (200, 15, 59), (504, 7, 27)]:
    k, meth = label.result(a, b, m)
    if k != 3: print('skip', a, b, m, k, meth); continue
    _, rows = label.witness(a, b, m)
    ok = len(verify(a, b, m, rows)) == 3
    n += 1; bad += not ok
    print(a, b, m, meth, 'OK' if ok else 'BAD', flush=True)
print('huge-a witnesses', n, 'bad', bad)
