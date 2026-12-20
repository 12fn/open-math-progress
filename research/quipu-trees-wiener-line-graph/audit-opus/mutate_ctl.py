"""Negative controls: perturb a built D=10 tree (pattern kept, total length kept)
and write it out; checkers must report DIFF."""
import sys, build
S,L,info = build.choose(10,1,'small')
kind = sys.argv[1]
L = list(L)
if kind=='transfer': L[0]+=1; L[12]-=1      # site1 -> an ordinary site
if kind=='hubswap': L[2]+=1; L[0]-=1        # site3 hub cord vs site1 cord
if kind=='plus1': L[5]+=1                    # one extra vertex
N,E = build.edges(S,L)
with open(sys.argv[2],'w') as f:
    f.write(f"{N}\n"); f.writelines(f"{u} {v}\n" for u,v in E)
