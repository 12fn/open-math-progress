#!/usr/bin/env python3
"""Independent check of the reformulation: plays the matrix game itself on every submatrix of U_n
(rows R, columns C; a move deletes a nonzero line; zero lines are dropped) and compares win/lose
with the word rule.  Stdlib only.  Usage: check_matrix.py N   (all n <= N)"""
import sys
from functools import lru_cache
from check_rule import rule
sys.setrecursionlimit(100000)
def norm(R,C):
    while True:
        R2=tuple(i for i in R if any(i<=j for j in C)); C2=tuple(j for j in C if any(i<=j for i in R2))
        if (R2,C2)==(R,C): return R,C
        R,C=R2,C2
@lru_cache(None)
def isP(R,C):
    for i in R:
        if isP(*norm(tuple(x for x in R if x!=i),C)): return False
    for j in C:
        if isP(*norm(R,tuple(x for x in C if x!=j))): return False
    return True
def word(R,C):
    ev=sorted([(i,0) for i in R]+[(j,1) for j in C])   # r_i before c_i before r_{i+1}
    return ''.join('rc'[t] for _,t in ev)
def main(N):
    import itertools
    tot=bad=0
    for n in range(1,N+1):
        for rm in range(1<<n):
            for cm in range(1<<n):
                R=tuple(i for i in range(n) if rm>>i&1); C=tuple(j for j in range(n) if cm>>j&1)
                if norm(R,C)!=(R,C): continue
                tot+=1
                if isP(R,C)!=rule(word(R,C)): bad+=1
        U=(tuple(range(n)),tuple(range(n)))
        print("n",n,"U_n is P:",isP(*U),flush=True)
    print("submatrices checked",tot,"mismatches",bad)
if __name__=="__main__": main(int(sys.argv[1]))
