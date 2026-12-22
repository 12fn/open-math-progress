"""Brute force exceptions of max degree <=4: count and sum 1/|Aut|."""
import networkx as nx, math, sys
from fractions import Fraction as Q
from math import factorial
def f(i,j): return math.sqrt((i+j-2)/(i*j))-math.sqrt((i+j-2)/(i+j))
def aut(T):
    c=nx.center(T)
    def rec(v,p):
        ch=sorted((rec(u,v) for u in T[v] if u!=p),key=lambda t:t[0]); s='('+''.join(c[0] for c in ch)+')'; g=1
        run=1
        for i,(cs,cg) in enumerate(ch):
            g*=cg
            if i and ch[i-1][0]==cs: run+=1; g*=run
            else: run=1
        return s,g
    if len(c)==1: return rec(c[0],None)[1]
    x=rec(c[0],c[1]);y=rec(c[1],c[0]); return x[1]*y[1]*(2 if x[0]==y[0] else 1)
if __name__=='__main__':
    for n in range(3,int(sys.argv[1])+1):
        c=0;s=Q(0)
        for T in nx.nonisomorphic_trees(n):
            d=dict(T.degree())
            if max(d.values())<=4 and math.fsum(f(d[u],d[v]) for u,v in T.edges())>=0:
                c+=1; s+=Q(1,aut(T))
        print(n,c,s,flush=True)
