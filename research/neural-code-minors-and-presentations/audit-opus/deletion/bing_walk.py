"""Bing's house has a collapsible blowup: random walk of 'duplicate a vertex, then collapse'.
Each step is a real blowup followed by a real collapse, so (deletion.md, third collapse rule) reaching a
point proves that some blowup of the house itself collapses."""
import random, sys, importlib.util, os, io, contextlib
s=importlib.util.spec_from_file_location("b",os.path.join(os.path.dirname(__file__),"big_examples.py")); b=importlib.util.module_from_spec(s)
with contextlib.redirect_stdout(io.StringIO()): s.loader.exec_module(b)
from collections import defaultdict
rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def core(F):
    up=defaultdict(set)
    for f in F:
        for x in f:
            if len(f)>1: up[f-{x}].add(f)
    Y=set(F); st=[f for f in Y if len(up[f])==1]
    while st:
        i=rnd.randrange(len(st)); st[i],st[-1]=st[-1],st[i]; f=st.pop()
        if f not in Y or len(up[f])!=1: continue
        g=next(iter(up[f])); Y-={f,g}
        for h in (f,g):
            for x in h:
                if len(h)>1:
                    k=h-{x}; up[k].discard(h)
                    if len(up[k])==1 and k in Y: st.append(k)
    return Y
F=b.B; c=0
for step in range(60000):
    v=rnd.choice(sorted((next(iter(f)) for f in F if len(f)==1),key=str)); c+=1
    G=core(b.dup(F,v,c))
    if len(G)<=len(F)+rnd.choice((0,0,2,4)): F=G
    if len(F)==1: print("reached a point after",step+1,"tried duplications"); break
else: print("stopped at",len(F),"faces")
