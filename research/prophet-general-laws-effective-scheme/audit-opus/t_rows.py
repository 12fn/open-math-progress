import sys, random
from t_adv import rows_eval, climb
k, rng = int(sys.argv[1]), random.Random(3)
for h in map(int, sys.argv[2:]):
    print(k, h, round(climb(lambda t: rows_eval(t, k, h), (h-1)*(k-1), rng, 2500), 6), flush=True)
