from easy import *
def neighbors(B):
 n=B.nrows()
 for C in [B,B.transpose()]:
  for bits in itertools.product([0,1],repeat=n):
   if not any(bits):continue
   x=M([bits]);z=(x*C).entries()
   if any(k%2 for k in z):continue
   w=[-k//2 for k in z]
   for k in [0,1,-1]:
    E=M([[0,1]+[0]*n,[0,k]+w]+[[0,0]+r for r in C.tolist()])
    if B!=C:E=E.transpose()
    for T,D in reductions2(E):
     yield E,T,D
    for T,D in reductions(E):
     yield E,T,D
ans=json.load(open('congruences.json'))
for d in json.load(open('selected.json')):
 name=d['name']
 if name in ans:continue
 A,u=red(M(json.load(open('forms.json'))[name]))
 B,v=red(M(field(d,'seifert_matrix')))
 seen=set()
 for E,T,D in neighbors(B):
  if str(D) in seen:continue
  seen.add(str(D))
  R=find(A,D,[1,2])
  if R:
   ans[name]=[u,v+[{'up':E.tolist()},T.tolist()],*R]
   print('bridged',name,len(seen),flush=True);break
 else:print('failed',name,len(seen))
json.dump(ans,open('congruences.json','w'),default=int,separators=(',',':'))
