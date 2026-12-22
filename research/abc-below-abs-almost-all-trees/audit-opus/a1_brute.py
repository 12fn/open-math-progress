"""Brute force, networkx free trees: total score, counts, exceptions; checks census of Ali et al."""
import networkx as nx, math, sys, json
def f(i,j): return math.sqrt((i+j-2)/(i*j))-math.sqrt((i+j-2)/(i+j))
N=int(sys.argv[1]); out={}
for n in range(3,N+1):
    tot=0;c=0;neg=0;t4=0;c4=0;ex4=0;mn=9; var=0
    for T in nx.nonisomorphic_trees(n):
        d=[0]*n
        E=list(T.edges())
        for u,v in E: d[u]+=1; d[v]+=1
        s=math.fsum(f(d[u],d[v]) for u,v in E)
        mn=min(mn,abs(s)); c+=1; tot+=s; neg+=s<0; var+=s*s
        if max(d)<=4: c4+=1; t4+=s; ex4+= s>=0
    out[n]=dict(T=c,neg=neg,sum=tot,sq=var,T4=c4,sum4=t4,ex4=ex4,minabs=mn)
    print(n,out[n],flush=True)
json.dump(out,open('brute.json','w'))
