"""Compare actual small games by recursively comparing all options.
No canonical reductions and no periodicity assumptions in building the heaps."""
from functools import cache
trees=[]
@cache
def tree(L,R):
 trees.append((L,R))
 return len(trees)-1
def game(L,R):
 return tree(frozenset(L),frozenset(R))
zero=game([],[])
star=game([zero],[zero])
down=game([star],[zero])
@cache
def le(x,y):
 return not any(le(y,t) for t in trees[x][0]) and not any(le(t,x) for t in trees[y][1])
@cache
def add(x,y):
 if x==zero:return y
 if y==zero:return x
 if x>y:return add(y,x)
 return game(*[{add(t,y) for t in trees[x][j]}|{add(x,t) for t in trees[y][j]} for j in (0,1)])
def partitions(n,m,lo=1):
 if m==1:
  if n>=lo:yield (n,)
 else:
  for a in range(lo,n//m+1):
   for p in partitions(n-a,m-1,a):yield (a,)+p
def total(parts):
 s=zero
 for t in parts:s=add(s,t)
 return s
def test(d,cuts,N):
 heaps=[zero]
 for n in range(1,N+1):
  def options(j):
   return {total(heaps[i] for i in p) for p in partitions(n,j+1)}
  L=options(1)
  R=L.union(*(options(j) for j in cuts if j<n))
  x=game(L,R)
  heaps.append(x)
  q,r=divmod(n-1,d)
  y=total([down]*q+[star]*(r%2))
  assert le(x,y) and le(y,x),(n,cuts)
for d in (2,4,6,8,10):
 for C in ({d},{d,d+1,d+3},set(range(d,14))):test(d,C,14)
print('210 heap comparisons passed, sizes 1..14,',len(trees),'distinct game trees')
