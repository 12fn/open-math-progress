# Added while this folder was written: the minimum sets for k = 3 from the referee's criterion.
from crit import *
S = Sys(3)
for c in itertools.product(range(3), repeat=2):
    if decide(S, S.code(c))[0]:
        print(' '.join(sorted(''.join(map(str, w)) for w in S.code(c))))
