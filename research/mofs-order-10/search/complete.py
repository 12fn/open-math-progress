import re
from itertools import combinations,product
Y=list(map(int,re.search(r'int first\[\]=\{(.+?)\}',open('search/trans.cpp').read())[1].split(',')))
X=[[1-2*(x>>i&1) for i in range(20)]for x in Y]
def add(x,y,d=1):return [2*a+d*b for a,b in zip(x,y)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def solve(A):
 seq=[]
 for t in [2,1,0]:
  for a in product(combinations(range(5),t),repeat=4):
   y=[1-2*(i%5 in a[i//5]) for i in range(20)]
   if all(dot(y,x)==0 for x in A):
    seq.append(sum(1<<i for i,b in enumerate(y) if b<0))
 best=[]
 def expand(r,c):
  nonlocal best
  if len(r)>len(best):best=r
  while len(r)+len(c)>len(best):
   x=c.pop()
   expand(r+[x],[y for y in c if (x^y).bit_count()==10])
 n=len(seq)
 expand([],seq)
 print(n,len(best),best)
if __name__=='__main__':
 solve(X[:4]+[add(X[4],X[6]),add(X[5],X[7])])
