#!/usr/bin/env python3
"""Finite checks for A060199 under RH (not part of the Lean proof; the Lean file checks n<=8 itself).
1. n = 1..NMAX: at least 4 primes strictly between n^3 and (n+1)^3.
2. Transcription sanity check of Schoenfeld's bound |theta(x)-x| < sqrt(x) log(x)^2/(8 pi), 599 <= x <= XMAX
   (checked at every prime p and just below it, where the sup of |theta(x)-x| on [p_k, p_{k+1}) is attained).
3. The analytic inequality used for n >= 9:  3n^2+3n+1 - (39/50)(n^2+(n+1)^2) > 9(n+1).
"""
import math, sys
NMAX = 300; XMAX = (NMAX+1)**3 + 10
def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return s
s = sieve(XMAX)
cnt = lambda n: sum(s[n**3+1:(n+1)**3])
worst = min((cnt(n), n) for n in range(1,NMAX+1))
print("1. min over 1<=n<=%d of #primes in (n^3,(n+1)^3): %d at n=%d" % (NMAX, worst[0], worst[1]))
print("   counts for n=1..8:", [cnt(n) for n in range(1,9)])
assert worst[0] >= 4
theta = 0.0; maxratio = 0.0; arg = None; prev = None
for p in range(2, XMAX+1):
    if s[p]:
        # just below p: theta = old value, x -> p^-
        if p > 599:
            b = math.sqrt(p)*math.log(p)**2/(8*math.pi)
            r = abs(theta - p)/b
            if r > maxratio: maxratio, arg = r, (p,'-')
        theta += math.log(p)
        if p >= 599:
            b = math.sqrt(p)*math.log(p)**2/(8*math.pi)
            r = abs(theta - p)/b
            if r > maxratio: maxratio, arg = r, (p,'+')
print("2. max |theta(x)-x| / (sqrt(x) log^2 x/(8 pi)) on [599, %d]: %.4f at x=%s  (must be < 1)" % (XMAX, maxratio, arg))
assert maxratio < 1
ok = all(3*n*n+3*n+1 - 0.78*(n*n+(n+1)**2) > 9*(n+1) for n in range(9, 10**6))
print("3. analytic inequality for 9<=n<10^6:", ok, "; at n=8:", 3*64+25 - 0.78*(64+81) > 81)
