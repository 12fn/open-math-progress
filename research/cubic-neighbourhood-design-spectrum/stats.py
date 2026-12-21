from collections import Counter
def cyc(g):
 a=[set(j for j in range(28) if m>>j&1) for m in g]
 def go(i,t,v):
  if i in a[v] and len(t)>3:yield frozenset(t)
  if len(t)<8:
   for j in a[v]-t:
    if j>i:yield from go(i,t|{j},j)
 return list(set(t for i in range(28) for t in go(i,{i},i)))
def stats(line):
 g=list(map(int,line.split()))
 r=cyc(g)
 T=set(x|y for x in r for y in r if x!=y and len(x|y)<=9)
 if not T or min(map(len,T))<9:return
 a=[set(j for j in range(28) if m>>j&1) for m in g]
 q=Counter()
 for t in T:
  b=set.union(*(a[i] for i in t))-t
  q[len(b),sum(len(a[i]&b) for i in b)//2]+=1
 return len(T),min(x for x,y in q),max(y for x,y in q)
if __name__=='__main__':
 for f in ['hard','samp','base/cert/g7.txt']:
  d=Counter(stats(line) for line in open(f))
  print(f,d.most_common(40))
