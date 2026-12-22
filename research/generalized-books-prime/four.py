from math import gcd
# A row avoids a prime automatically unless its offset lies in a bad class.
def build(m,prior):
 ps=[p for p in range(2,m+1) if all(p%d for d in range(2,p)) and m%p]
 def go(row,mask,bad):
  if not mask:return row,bad
  i=len(row)+1
  for x in range(1,m+1):
   if not(mask>>x&1):continue
   new=bad.copy()
   for p in range(2,m+1):
    if (i%p==0 or (row and (x-row[-1])%p==0)) and all(p%d for d in range(2,p)):
     if m%p==0:
      if x%p==0:break
     elif x%p in prior[p] or (p in new and x%p!=new[p]):break
     else:new[p]=x%p
   else:
    sol=go(row+[x],mask^(1<<x),new)
    if sol:return sol
  return None
 return go([],(2<<m)-2,{})
if __name__=='__main__':
 m=12
 prior={p:set() for p in range(2,m+1)}
 for i in range(4):
  row,bad=build(m,prior)
  print(row,bad,flush=True)
  for p,x in bad.items():prior[p].add(x)
