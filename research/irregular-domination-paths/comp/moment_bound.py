#!/usr/bin/env python3
"""Second-moment lower bound: a labelling of P_n with k labels needs g=n-k to satisfy g^2+6(n+1)g+2 <= 3n^2.
LB(n) = n - max such g. Compare with every computed optimum on disk (modes a: 0 optional, z: 0 mandatory)."""
import re,glob
def LB(n):
    g=0
    while (g+1)**2+6*(n+1)*(g+1)+2<=3*n*n: g+=1
    return n-g
def conj(n): return (n+4)//2 if n not in(6,10) else (n+2)//2
vals={'a':{},'z':{}}
for f in glob.glob('gamma_*.out'):
    for L in open(f):
        m=re.match(r'n=(\d+) mode=(\w) gamma=(\d+)',L)
        if m: vals[m[2]].setdefault(int(m[1]),set()).add(int(m[3]))
for f in glob.glob('ilp*.out'):
    for L in open(f):
        m=re.match(r'ilp n=(\d+) mode=(\w): optimal=True value=(\d+)',L)
        if m: vals[m[2]].setdefault(int(m[1]),set()).add(int(m[3]))
if __name__=='__main__':
    for n in range(4,56):
        s=n*(3*n)-((n-LB(n))**2+6*(n+1)*(n-LB(n))+2)
        print(n,'LB',LB(n),'conj',conj(n),'a',vals['a'].get(n),'z',vals['z'].get(n),'slack',s)
    print('LB>conj fails for n in',[n for n in range(4,400) if LB(n)<=conj(n)])
    for B in range(1,6): print('excess >=',B,'for all n from',1+max(n for n in range(4,2000) if LB(n)-conj(n)<B))
