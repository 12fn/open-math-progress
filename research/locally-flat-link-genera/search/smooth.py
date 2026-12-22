import regina as R
import json,itertools,collections
ds={d['name']:d for d in json.load(open('selected.json'))}
def get(d):
 return R.Link.fromPD(json.loads(d['pd_notation_vector'].replace('{','[').replace('}',']')))
def test(L,g):
 # resolve r-1 bands to get knot then unknot via crossing changes
 if L.size()==0:return [] if L.countComponents()==1 else None
 for i in range(L.size()):
  for k in [1,2]:
   N=R.Link(L)
   if (N.r1 if k==1 else N.r2)(N.crossing(i)):
    a=test(N,g)
    return [[k,i]]+a if a!=None else None
 if L.countComponents()==1 and not g:return None
 for i in range(L.size()):
  N=R.Link(L)
  if L.countComponents()>1:
   N.resolve(N.crossing(i))
   if N.countComponents()>=L.countComponents():continue
   a=test(N,g);op=0
  else:
   N.change(N.crossing(i))
   a=test(N,g-1);op=4
  if a!=None:return [[op,i]]+a
def main():
 cnt=collections.Counter();results={}
 for name,d in ds.items():
  if d['topological_four_genus']!='[0,1]':continue
  L=get(d)
  assert sorted(L.pdData())==sorted(json.loads(d['pd_notation_vector'].replace('{','[').replace('}',']')))
  g=int(d['smooth_four_genus']!=0)
  a=test(L,g)
  if a!=None:results[name]=a
  cnt[g,d['components'],a!=None]+=1
 print(cnt)
 json.dump(results,open('smooth.json','w'))
if __name__=='__main__':main()
