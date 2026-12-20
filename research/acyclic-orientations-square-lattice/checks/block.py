#!/usr/bin/env python3
"""Independently scan all direction assignments. No rank or search input."""
import sys
from itertools import product

def require(ok, why):
    if not ok:
        sys.exit("REJECT: "+why)

possible=set()
rooted={}
for mask in range(4096):
    bits=format(mask,'012b')
    h=list(map(int,bits[:6]))
    v=list(map(int,bits[6:]))
    incoming=[set() for i in range(9)]
    def orient(i,j,b):
        if b: incoming[j].add(i)
        else: incoming[i].add(j)
    for y in range(3):
        for x in range(2):
            i=3*y+x
            orient(i,i+1,h[2*y+x])
    for i in range(6):
        orient(i,i+3,v[i])
    available={i for i in range(9) if not incoming[i]}
    unique=(available=={0})
    removed=set()
    while available:
        removed.update(available)
        available={i for i in range(9) if i not in removed and incoming[i]<=removed}
    if len(removed)<9:
        continue
    word=''.join(str(2+h[2*y+x]-h[2*y+2+x]+v[3*y+x+1]-v[3*y+x])
                 for y in range(2) for x in range(2))
    possible.add(word)
    if unique:
        require(word not in rooted,'duplicate corner-root signature')
        rooted[word]=bits
expected={''.join(w) for w in product('123',repeat=4)}-{'1111','3333'}
require(len(expected)==79 and possible==set(rooted)==expected,'block identity')
require(sys.stdin.read()==''.join(w+' '+rooted[w]+'\n' for w in sorted(expected)),
        'certificate disagrees with enumeration')
require(79<3**4 and 930550*100000**13<287829**13 and 287829<3*100000,'power comparisons')
print('PASS all 4096 orientations, exact block list and 79 witnesses, both power tests')
