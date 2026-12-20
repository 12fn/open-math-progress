#!/usr/bin/env python3
"""Joint search: base word A (length a) and B_n for n in [N0, N0+a) sharing the prefix of length P=8k
with A^inf; plus free words W_n for nmin <= n < N0.  Untrusted; see checkers."""
import sys, json
from find_blocks import *
k=int(sys.argv[1]); a=int(sys.argv[2]); N0=int(sys.argv[3]); nmin=int(sys.argv[4]); out=sys.argv[5]
P=8*k
assert N0>=P
enc=Enc(); encode(enc,k,"A",a,lambda nm,kd,i:(nm,kd,i))
def mk(n):
    def alias(nm,kd,i):
        if i<P: return ("A",kd,i%a)
        return (nm,kd,i)
    return alias
for n in range(N0,N0+a): encode(enc,k,f"B{n}",n,mk(n))
m=solve(enc,f"joint{k}_{a}_{N0}")
if m is None: print("UNSAT",k,a,N0); sys.exit(1)
res={"k":k,"a":a,"P":P,"N0":N0,"A":word(m,"A",a),"B":{},"W":{}}
for n in range(N0,N0+a):
    al=mk(n); res["B"][str(n)]=[[m[al(f"B{n}",kd,i)] for kd in "RSC"] for i in range(n)]
for n in range(nmin,N0):
    e2=Enc(); encode(e2,k,"W",n,lambda nm,kd,i:(nm,kd,i)); mm=solve(e2,f"W{n}")
    res["W"][str(n)]=None if mm is None else word(mm,"W",n)
    if mm is None: print("small n",n,"UNSAT")
json.dump(res,open(out,"w")); print("SAT",k,a,N0)
