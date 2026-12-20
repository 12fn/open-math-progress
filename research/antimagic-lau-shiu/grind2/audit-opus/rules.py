"""Compare RESULT.md's upper-boundary rule table with label.result for m=4b-1, a up to 1000."""
import sys, os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '..')))
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import label
def v2(n): return (n & -n).bit_length() - 1
def oddmult(a, k): return a % k == 0 and (a//k) % 2 == 1
rule = {3: lambda a: oddmult(a, 8), 5: lambda a: oddmult(a, 8),
        7: lambda a: any(a % k == 0 for k in (12, 16, 20)),
        9: lambda a: oddmult(a, 12) or oddmult(a, 20), 11: lambda a: a % 32 == 0,
        13: lambda a: a % 8 == 0, 15: lambda a: a % 4 == 0, 23: lambda a: a % 4 == 0,
        17: lambda a: a % 4 == 0 or a % 6 == 0, 19: lambda a: a % 8 == 0,
        21: lambda a: a % 6 == 0 or oddmult(a, 8), 25: lambda a: oddmult(a, 6) or oddmult(a, 8) or oddmult(a, 12)}
diff = []
for b in range(3, 26, 2):
    m = 4*b-1; D = 2**v2(m-b)
    for a in range(2, 1001, 2):
        cand = a % D == 0 and a != 2
        k, meth = label.result(a, b, m)
        claimed3 = cand and (rule[b](a) or a <= 32 or (b == 3 and a <= 128))
        if (k == 3) != claimed3 or (not cand and k != 4):
            diff.append((a, b, k, meth, cand, claimed3))
print('rule-table vs label.result discrepancies:', len(diff), diff[:30])
