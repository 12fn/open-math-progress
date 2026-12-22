import json,collections,itertools
from flint import fmpz_mat as M

def field(d,k):
 return json.loads(d[k].replace('{','[').replace('}',']'))
def oriented(d):
 pd=field(d,'pd_notation_vector')
 groups=[{a,c} for a,b,c,h in pd]+[{b,h} for a,b,c,h in pd]
 parts=[]
 while groups:
  g=groups.pop()
  while any(g&h for h in groups):
   h=next(h for h in groups if g&h);groups.remove(h);g|=h
  parts.append(sorted(g))
 parts.sort()
 assert len(parts)==d['components']
 succ={i:j for g in parts for i,j in zip(g,g[1:]+g[:1])}
 comp={i:j for j,g in enumerate(parts) for i in g}
 link=field(d,'linking_matrix')
 mat=[[0]*len(parts) for g in parts]
 rows=[]
 for a,b,c,h in pd:
  assert succ[a]==c and (succ[b]==h) != (succ[h]==b)
  s=1 if succ[h]==b else -1
  i,j=comp[a],comp[b]
  if i!=j:mat[i][j]+=s;mat[j][i]+=s
  rows.append((a,c,h,b,s) if s==1 else (a,c,b,h,s))
 assert mat==[[2*x for x in r] for r in link], (mat,link)
 return rows

def build(rows):
 n=len(rows)
 sm={}; pos={}; signs=[]
 for i,(a,c,b,h,s) in enumerate(rows):
  sm[a]=h;sm[b]=c
  pos[a]=(i,1,s);pos[b]=(i,-1,-s);signs.append(s)
 circles=[]; ends={}
 while sm:
  v=min(sm); seq=[]
  while v in sm:
   i,t,l=pos[v];ends[i,t]=len(circles);seq.append((i,t,l));v=sm.pop(v)
  circles.append(seq)
 # spanning forest
 adj=[[] for c in circles]; cycles=[]
 for i in range(n):
  u,v=ends[i,1],ends[i,-1]
  todo=[(v,[0]*n)];seen=set()
  while todo:
   w,path=todo.pop()
   if w==u:
    path[i]=1;cycles.append(path);break
   seen.add(w)
   for j,t,z in adj[w]:
    if z not in seen:
     q=path.copy();q[j]=t;todo.append((z,q))
  else:
   adj[u].append((i,1,v));adj[v].append((i,-1,u))
 assert len(cycles)==n-len(circles)+1
 def form(x,y):
  sym=-sum(a*b*s for a,b,s in zip(x,y,signs))
  skew=0
  for seq in circles:
   X=Y=A=B=0
   for i,t,l in seq:
    if x[i]: A=l
    if y[i]: B=l
    skew+=(X*y[i]-Y*x[i])*t
    X+=x[i]*t;Y+=y[i]*t
   if A*B==-1:
    assert not sym
    return 0 if A==1 else skew//2
  assert (2*sym+skew)%4==0
  return (2*sym+skew)//4
 return M([[form(x,y) for y in cycles] for x in cycles])
if __name__=='__main__':
 counts=collections.Counter();forms={}
 for d in json.load(open('selected.json')):
  try:
   V=build(oriented(d));m=V.nrows();r=d['components'];g=(m-r+1)//2
   assert abs((V+V.transpose()).det())==d['determinant'],'det'
   W=M(field(d,'seifert_matrix'));h=(W.nrows()-r+1)//2
   for t in range(2,max(g,h)+3):
    a=(V*t-V.transpose()).det()*t**h;b=(W*t-W.transpose()).det()*t**g
    assert a==b,('alex',a,b)
   counts[m,r,g-json.loads(d['topological_four_genus'])[0]]+=1
   forms[d['name']]=V.tolist()
  except Exception as e:print(d['name'],type(e),e)
 print(counts,len(forms))
 json.dump(forms,open('forms.json','w'),default=int)
