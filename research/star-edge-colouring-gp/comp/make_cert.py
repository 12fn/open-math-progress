#!/usr/bin/env python3
"""Produce cert/cert_k{k}.json = {"k","a","N0","W":{n: word}} with n ranging over [2k+1, N0+a).
W[a] is the base word A; for N0 <= n < N0+a the word W[n] agrees with A^inf on its first 8k letters.
Untrusted search (CaDiCaL).  Usage: make_cert.py k a N0"""
import sys, json
from find_blocks import *
k=int(sys.argv[1]); a=int(sys.argv[2]); N0=int(sys.argv[3]); out=f"../cert/cert_k{k}.json"
P=8*k; nmin=2*k+1 if k>1 else 4   # GP(3,1) is the exception
assert N0>=P and a>=nmin and a<N0
enc=Enc(); encode(enc,k,"A",a,lambda nm,kd,i:(nm,kd,i))
def mk(n):
    def alias(nm,kd,i):
        if i<P: return ("A",kd,i%a)
        return (nm,kd,i)
    return alias
for n in range(N0,N0+a): encode(enc,k,f"B{n}",n,mk(n))
m=solve(enc,f"joint{k}_{a}_{N0}")
if m is None: print("UNSAT",k,a,N0); sys.exit(1)
W={}
for n in range(N0,N0+a):
    al=mk(n); W[n]=[[m[al(f"B{n}",kd,i)] for kd in "RSC"] for i in range(n)]
W[a]=word(m,"A",a)
for n in range(nmin,N0):
    if n==a: continue
    e2=Enc(); encode(e2,k,"W",n,lambda nm,kd,i:(nm,kd,i)); mm=solve(e2,f"W{n}")
    if mm is None: print("small n",n,"UNSAT"); sys.exit(1)
    W[n]=word(mm,"W",n)
json.dump({"k":k,"a":a,"N0":N0,"W":{str(n):W[n] for n in sorted(W)}},open(out,"w")); print("SAT",k,a,N0)
