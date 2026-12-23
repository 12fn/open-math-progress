#!/usr/bin/env python3
"""Develops every row and counts all ordered pairs at distances 1, 2 and 3 from the definition. usage: check_rows.py [file]   default rows.txt
A line "v c_0 ... c_(v-2)" gives the circle  (v-1, c_0+j, ..., c_(v-2)+j)  for j = 0, ..., v-2, with the c's modulo v-1."""
import os,sys
from collections import Counter
name=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),"rows.txt")
per=Counter()
for number,l in enumerate(open(name),1):
    v,*c=map(int,l.split()); m=v-1; w=[]
    if len(c)!=m: sys.exit("REJECTED: line %d has the wrong length"%number)
    for j in range(m): w.append(m); w+=[(x+j)%m for x in c]
    n=len(w)
    for d in (1,2,3):
        k=Counter((w[i],w[(i+d)%n]) for i in range(n))
        if any(k[x,y]!=(x!=y) for x in range(v) for y in range(v)): sys.exit("REJECTED: line %d (order %d) is not balanced at distance %d"%(number,v,d))
    if not any(len({w[(i+j)%n] for j in range(6)})==6 for i in range(n)): sys.exit("REJECTED: line %d has no window of six different letters"%number)
    if n<=272 and number==1: print("order %d, the first %d of %d plots: %s"%(v,v,n,' '.join(map(str,w[:v]))))
    per[v]+=1
orders=sorted(per)
if len(sys.argv)<2 and orders!=list(range(17,40))+[41,43]: sys.exit("REJECTED: orders missing")
print(sum(per.values()),"rows pass, each with a window of six different letters. Orders:",*orders)
