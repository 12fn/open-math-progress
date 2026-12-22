from more import *
def arf(V):
 return sum((-1)**int((M([x])*V*M([x]).transpose())[0,0]) for x in itertools.product([0,1],repeat=V.nrows()))
if __name__=='__main__':
 cnt=collections.Counter()
 for name in ds:
  d,V,H,D,r,n,k=inv(name)
  a=arf(V)
  if a<0 and n-2*k==r-1:
   cnt[r,d['arf_invariant'],name in lower,d['smooth_four_genus']]+=1
   assert name not in upper
   if name not in lower:lower[name]=['arf']
  elif name not in lower and name not in json.load(open('upper.json')):print(name,r,n,k,d['smooth_four_genus'],D,a)
 print(cnt,len(lower))
 json.dump(lower,open('low2.json','w'))
