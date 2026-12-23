from own import *
from collections import Counter
def mk(a,K):
    P=[F(1)]
    for v in a: P=pmul(P,[F(v),F(1)])
    P[0]+=K; return P
def sg(D): return ''.join('+' if d>0 else '-' if d<0 else '0' for d in D)
