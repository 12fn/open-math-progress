#!/usr/bin/env python3
"""Reproduce the guesses in rows.csv. No part of the verification imports this.

Heuristic for locating G: look at the terms of degree divisible by 5 in
u^b (1-u^8+u^16)^e (1+u^8+...+u^32) and divide those degrees by 5.
The proof establishes the resulting identities by direct differentiation.
"""
from collections import Counter

print("r,s,k,offset,reflected,c,m,b,j,l,t,d,alpha,beta")
for r,s,k in [(5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5),
              (5,3,2),(4,5,5),(1,3,2),(4,1,9)]:
    m = -r*k % 25
    b = (s-r)*k % 25
    j = (m+r*k)//25
    l = (b+(r-s)*k)//25
    if m % 5 == 0 and b % 5 == 0:
        t,d,alpha,beta = m//5,b//5,1,0
    else:
        e = next(i for i in range(5) if (m-4+8*i)%5 == 0)
        t = (m-4+8*e)//5 + 4
        numerator = Counter({b+8*i: 1 for i in range(5)})
        for _ in range(e):
            out = Counter()
            for i, v in numerator.items():
                out[i] += v
                out[i+8] -= v
                out[i+16] += v
            numerator = out
        terms = {i//5:v%5 for i,v in numerator.items() if i%5 == 0 and v%5}
        d = min(terms)
        alpha, beta = terms[d], terms.get(d+8,0)
    off, other, c = (10,15,1) if (r,s,k) in {
        (5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5)} else (20,5,-1)
    print(r,s,k,off,other,c,m,b,j,l,t,d,alpha,beta,sep=",")
