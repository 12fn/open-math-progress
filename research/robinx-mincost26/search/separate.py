# Separation for odd subsets of exact-cover constraints.
from itertools import combinations
from collections import defaultdict
import sys
pre=sys.argv[1]
cuts=set()
if len(sys.argv)>2:
 for s in open(sys.argv[2]): cuts.add(tuple(map(int,s.split())))
f=iter(open(pre+'.frac'))
support=[]
for e,(a,b) in enumerate(combinations(range(26),2)):
 for r in range(25):
  p=float(next(f).split()[0])
  if p>0.00001:support.append(((e,325+r*26+a,325+r*26+b),p))
viol={}
ix=defaultdict(list)
for t,p in support:
 for i in t:ix[i].append((t,p))
def check(S):
 if len(S)%2==0 or len(S)<3:return
 t=tuple(sorted(S))
 if t in cuts or t in viol:return
 z=0
 for i in S:
  for a,p in ix[i]:
   if sum(k in S for k in a)==1:z+=p
   if z>.99995:return
   if i==a[0] and all(k in S for k in a):z+=p
 if z<.99995:viol[t]=(1-z)*.5
def separate_round(r):
 q=325+26*r
 edges=[[0.]*26 for _ in range(26)]
 for (_,a,b),p in support:
  if q<=a<q+26:edges[a-q][b-q]=edges[b-q][a-q]=p
 par=[0]*26
 for i in range(1,26):
  j=par[i]
  c=[row[:] for row in edges]
  while True:
   path={i:None};queue=[i]
   for k in queue:
    if j in path:break
    for l,v in enumerate(c[k]):
     if v>1e-8 and l not in path:path[l]=k;queue.append(l)
   if j not in path:break
   d=1.
   k=j
   while k!=i:d=min(d,c[path[k]][k]);k=path[k]
   k=j
   while k!=i:c[path[k]][k]-=d;c[k][path[k]]+=d;k=path[k]
  S=set(path)
  if len(S)>13:S=set(range(26))-S
  check({q+k for k in S})
  for k in range(i+1,26):
   if k in path and par[k]==j:par[k]=i
  if par[j] in path:par[i]=par[j];par[j]=i
for r in range(25):separate_round(r)
print('round',len(viol),file=sys.stderr)
# Randomized local exploration to find sparse parity boundaries
if len(sys.argv)>3:
 import random
 random.seed(0)
 def grow(seed):
  S=set(seed)
  def update(i):
   plus=0
   for a,p in ix[i]:
    other=[j for j in a if i!=j]
    if (other[0] in S)!=(other[1] in S):plus+=p
   return plus
  for _ in range(12):
   neigh={k for i in S for a,p in ix[i] for k in a}
   cand=sorted(((update(j) if j not in S else 1-update(j),j) for j in neigh), reverse=True)
   if not cand or cand[0][0]<.45:return
   j=max(cand[:6],key=lambda v:v[0]+.18*random.random())[1]
   S.symmetric_difference_update([j])
   check(S)
 for a,p in support:
  if .16<p<.9999:
   for i,j in combinations(a,2):grow([i,j])
print('all',len(viol),file=sys.stderr)
for t in sorted(cuts):print(*t)
for t in sorted(viol,key=lambda v:-viol[v])[:80]:print(*t)
