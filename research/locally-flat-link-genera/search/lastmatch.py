from easy import *
ans=json.load(open('easy.json'));fs=json.load(open('forms.json'))
for d in json.load(open('selected.json')):
 name=d['name']
 if name in ans:continue
 for func in [red,reduce]:
  A,u=func(M(fs[name])); B,v=func(M(field(d,'seifert_matrix')))
  R=find(A,B,[2,3] if A.nrows()<=5 else [2])
  if R:ans[name]=[u,v,*R];break
 print(name,A.nrows(),R!=None,flush=True)
print(len(ans))
json.dump(ans,open('congruences.json','w'),default=int,separators=(',',':'))
