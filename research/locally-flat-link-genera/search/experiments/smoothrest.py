from smoothplus import *
C=json.load(open('certificates.json'))
results={}
for n,c in C.items():
 if n in targets or 'movie' in c:continue
 g=ds[n]['smooth_four_genus']
 if type(g)==str:g=1
 L=get(ds[n])
 for h,e in [(0,0),(2,0),(0,1)]:
    a=solve(L,g,h,e)
    if a!=None:break
 if a!=None:results[n]=a
 else:print(n,g,flush=True)
json.dump(results,open('rest.json','w'))
