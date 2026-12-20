#!/usr/bin/env python3
"""Independent signed expansion using blocks of site bit sets, no machine limit."""
import sys

W=14
def require(b, why):
    if not b:
        sys.exit("REJECT: "+why)

# A partition is a sorted tuple of bit sets, one per block.
def decode(s):
    require(len(s)==W and s.isascii() and s.islower() and s.isalpha(),
            'word')
    data={}
    for j,c in enumerate(s):
        if c not in data:
            require(ord(c)==ord('a')+len(data),'new letter')
        data[c]=data.get(c,0) | (1<<j)
    require(all((b & (b<<1)) == 0 for b in data.values()),'adjacent')
    return tuple(sorted(data.values()))

witness={}
for line in sys.stdin:
    name,count=line.split()
    key=decode(name)
    val=int(count)
    require(val>0 and key not in witness,'weight or duplicate')
    witness[key]=val
require(tuple(1<<i for i in range(W)) in witness,'missing initial state')
require(len(witness)==41835,'size')

def sign(n):
    return -1 if n%2 else 1

def contribute(target,p,delta):
    target[p]=target.get(p,0)+delta

def horizontal(d,i):
    """Multiply by (1 - equality on the old edge from i to i+1)."""
    e={}
    for p,x in d.items():
        if not x:
            continue
        a=next(b for b in p if b & (1<<i))
        b=next(b for b in p if b & (2<<i))
        contribute(e,p,x)
        if a==b:
            contribute(e,p,-x)
        else:
            q=[c for c in p if c!=a and c!=b]
            q.append(a|b)
            contribute(e,tuple(sorted(q)),-x)
    return e

def vertical(d,i):
    """Add site in next row, multiply by 1 - equality, sum out old
    site with constant term at q=0 (a closed block gives factor q)."""
    e={}
    s=1<<i
    for p,x in d.items():
        if not x:
            continue
        contribute(e,p,-x)
        a=next(b for b in p if b&s)
        if a!=s:
            q=[c for c in p if c!=a]+[s,a^s]
            contribute(e,tuple(sorted(q)),x)
    return e

# Two columns at a time, right to left. In each pair integrate the left
# site before the right. After each pair prune any state on which a future
# factor 1 - equality vanishes (old or new row).
d={p:sign(len(p))*x for p,x in witness.items()}
for i in range(W-2,-1,-2):
    d=horizontal(d,i)
    if i:
        d=horizontal(d,i-1)
    d=vertical(d,i)
    d=vertical(d,i+1)
    pending=((1<<W)-1) ^ (1<<i)
    d={p:x for p,x in d.items() if x and
       not any(b & (b<<1) & pending for b in p)}

for p,x in d.items():
    require(p in witness,'new coordinate')
    # The inserted W sites and the change in block count fix the parity.
    value=x * sign(W-len(p))
    require(0<value<930550*witness[p],'failed comparison')
require(930550*100000**13<287829**13,'power comparison')
print('PASS signed row and integer bound')
