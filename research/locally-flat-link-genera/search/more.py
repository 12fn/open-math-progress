from search import *
from sympy import factorint
fs=json.load(open('forms.json'));upper=json.load(open('upper.json'));lower=json.load(open('lower.json'))
ds={d['name']:d for d in json.load(open('selected.json'))}
def inv(name):
 d=ds[name];V=M(fs[name]);H=V+V.transpose();D=abs(int(H.det()));r=d['components'];n=V.nrows();k=(n+1-r)//2-json.loads(d['topological_four_genus'])[0]
 return d,V,H,D,r,n,k
if __name__=='__main__':
 cnt=collections.Counter()
 for name in ds:
  d,V,H,D,r,n,k=inv(name)
  if name in upper or name in lower:continue
  cnt[r,d['signature'],d['nullity'],k,d['alternating']]+=1
  if r==2 or (r==3 and k==1):print(name,r,n,k,D,d['signature'],d['nullity'],d['smooth_four_genus'],d['conway_polynomial'])
 print(cnt)
 print('overlap',upper.keys()&lower.keys())
