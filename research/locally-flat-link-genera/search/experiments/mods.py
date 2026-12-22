from more import *
def check(V,k):
 n=V.nrows();S=V-V.transpose()
 xs=[M([x]) for x in itertools.product([0,1],repeat=n) if any(x)]
 def mask(x):return sum(int(a%2)<<i for i,a in enumerate(x.entries()))
 U=[x for x in xs if not (x*V*x.transpose())[0,0]%2 and mask(x*S)]
 def rec(C,W,k):
  if k==0:return True
  for i,(x,j,l,m) in enumerate(C):
   if j not in W and rec([b for b in C[i+1:] if not ((b[0]&l).bit_count()%2 or (b[0]&m).bit_count()%2)],W|{w^j for w in W},k-1):return True
  return False
 return rec([(mask(x),mask(x*S),mask(x*V),mask(x*V.transpose())) for x in U],{0},k)
if __name__=='__main__':
 cnt=collections.Counter()
 for name in ds:
  if name in lower:continue
  d,V,H,D,r,n,k=inv(name)
  U=check(V,k)
  assert U or name not in upper
  cnt[r,k,U,name in upper]+=1
 print(cnt)
