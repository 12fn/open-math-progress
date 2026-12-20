"""Check the row table against fresh exact enumeration."""
import sys
import json
from math import comb

def require(b):
    if not b:
        sys.exit("finite verification failed")

with open("certificate.json") as f:
    table = json.load(f)
with open("base/certificate.json") as f:
    require(all(table.get(d) == row for d,row in json.load(f).items()))
require(set(table)==set(map(str,range(2,19))))
for n in range(3,20):
    num,*coef = map(int,input().split())
    row=table[str(n-1)]
    require(num==n and len(row)==n+1)
    require(all(type(x) is int and x>0 for x in row))
    require(coef==[comb(n,k)*x for k,x in enumerate(row)])
    for x,y,z in zip(row,row[1:],row[2:]):
        require(x*z<y*y)
        if n>=7:
            require(n*n*(y*y-x*z)<y*y)
    require((n-1)*row[1]*row[-2] <= n*row[0]*row[-1])
require(not sys.stdin.read())
print("N = 3..19 verified, including every coefficient, strict minor and spread bound")
