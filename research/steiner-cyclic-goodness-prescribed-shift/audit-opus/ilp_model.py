"""Same model as sat_model.py, solved as a 0/1 ILP with HiGHS (scipy.milp). Usage: ilp_model.py v s K timelimit"""
import sys, time, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
sys.path.insert(0, __import__('os').path.dirname(__file__))
from sat_model import build, develop_check
v, s, K, tl = map(int, sys.argv[1:5])
t0 = time.time()
orb = {C: ks for C, ks in build(v, s, K).items() if len(ks) != 2}
cols = list(orb)
keys = [(d, c) for d in range(1, v//2+1) for c in range(s)]
ki = {k: i for i, k in enumerate(keys)}
A = lil_matrix((len(keys), len(cols)))
for j, C in enumerate(cols):
    for k in orb[C]: A[ki[k], j] = 1
res = milp(c=np.zeros(len(cols)), constraints=LinearConstraint(A.tocsr(), 1, 1), integrality=np.ones(len(cols)),
           bounds=Bounds(0, 1), options={'time_limit': tl, 'disp': False})
print(f'v={v} s={s} K={K}: status={res.status} msg={res.message!r} cols={len(cols)} {time.time()-t0:.0f}s', flush=True)
if res.status == 0:
    sol = [C for C, x in zip(cols, res.x) if x > 0.5]
    print('verified blocks', develop_check(v, s, K, sol))
