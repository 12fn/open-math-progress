import sys
sys.path.insert(0, '.')
from indep_check import main
E = {1:12,2:108,3:912,4:7512,5:61056,6:491280,7:3923232,8:31159248,9:246387456,10:1941449952}
for path, a in [('../small.cert', 2799798), ('../large.cert', 2794375)]:
    rows, mv = main(path, a)
    n = len(rows)
    x = [1]*n
    for m in range(0, 10):
        A = 12*x[0]
        print(f"  m={m}: E_{m+1}={E[m+1]}  automaton 12(M^m 1)_1={A}  ok={E[m+1]<=A} ratio={A/E[m+1]:.4f}")
        assert E[m+1] <= A
        x = [sum(x[k-1] for k in ch if k) for (S,w,ch) in rows]
# ratio extrapolation (hub, even lengths)
import math
c = [E[m] for m in range(1,11)]
r = [c[i+1]/c[i] for i in range(len(c)-1)]
print("ratios", [round(t,4) for t in r])
# fit r_m = mu2 + b/m + c/m^2 using last 3 points
import itertools
ms = list(range(2,11))
def fit(k):
    pts = list(zip(ms, r))[-k:]
    # solve 3x3
    import fractions
    M = [[1, 1/m, 1/m**2] for m,_ in pts]; y=[t for _,t in pts]
    import numpy as np
    return np.linalg.solve(np.array(M), np.array(y))
try:
    s = fit(3); print("3-pt fit mu^2=%.4f mu=%.4f" % (s[0], math.sqrt(s[0])))
except Exception as e: print("fit skipped", e)
