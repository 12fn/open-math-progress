from smooth3 import *
A=json.load(open('smooth2.json'));lower=json.load(open('low2.json'))
for n,d in ds.items():
 if n in A:continue
 if n not in lower and not n.startswith('L11n247'):continue
 g=int(d['topological_four_genus'][3])
 L=get(d)
 a=None
 for h,e,b in [(0,0,1),(1,0,1),(0,0,2),(2,0,2)]:
  a=band(L,g+d['components']-1,h,e,b)
  if a!=None:break
 print(n,a,flush=True)
 if a!=None:A[n]=a;json.dump(A,open('morepaths.json','w'))
