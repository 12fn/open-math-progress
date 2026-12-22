from itertools import combinations,product
def norm(x,y):
 a,u=divmod(x,9)
 b,v=divmod(y,9)
 return min((a,b,(v-u)%9),(b,a,(u-v)%9))
def diffs(p):
 return [norm(x,y) for x,y in combinations(p,2)]
def solve(st):
 cols={norm(i,j) for i,j in combinations(range(18),2)}-set(diffs(st))
 edges=[(a*9,b*9+c) for a,b,c in sorted(cols)]
 opts={}
 for (x,y),(u,v),z in product(edges,edges,range(9)):
  p=(x,y,u//9*9+18+(u+z)%9,v//9*9+18+(v+z)%9)
  labels=frozenset(diffs(p))
  if len(labels)==6:opts[labels]=p
 X={(x,y,d) for x in range(2) for y in range(2,4) for d in range(9)}
 covers={l:[b for b in opts if l in b] for l in X}
 def rec(rem,used,path):
  if not rem:return path
  choices=min(([b for b in covers[l] if not b&used] for l in sorted(rem)),key=len)
  for b in choices:
   ans=rec(rem-b,used|b,path+[opts[b]])
   if ans:return ans
 return rec(X,set(),[])
if __name__=='__main__':
 ans=solve((0,1,9,11))
 print(ans)
