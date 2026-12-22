from equiv import *
import functools
def improve(A):
 n=A.nrows();P=M([[int(i==j) for i in range(n)] for j in range(n)])
 for _ in range(8):
  K=M([x+y for x,y in zip(A.tolist(),A.transpose().tolist())])
  if K.rank()<n:break
  _,F=K.lll(transform=True)
  C=F*A*F.transpose()
  if sum(x*x for x in C.entries())>=sum(x*x for x in A.entries()):break
  P=F*P;A=C
 return A,P
@functools.cache
def vectors(n,b):
 return [M([x]) for x in sorted(itertools.product(range(-b,b+1),repeat=n),key=lambda x:sum(t*t for t in x)) if math.gcd(*x)==1]
def forms(A):
 yield A
 yield A.transpose()
 if A.det():
  T=A.inv().transpose()*A
  B=A
  for _ in range(A.nrows()//2):
   B=B*T
   yield B*int(A.det())**(_+1)
def iso(A,B,b):
 # P B P^t = A
 n=A.nrows()
 Fs=list(forms(A));Gs=list(forms(B))
 ds=[tuple(F[i,i] for F in Fs) for i in range(n)]
 allowed={s:[] for s in ds}
 seen=set(t[:1] for t in ds)
 for v in vectors(n,b):
  w=v.transpose()
  diag=((v*B*w)[0,0],)
  if diag not in seen:continue
  d=diag*2+tuple((v*G*w)[0,0] for G in Gs[2:])
  if d in allowed:allowed[d].append(v)
 U=[allowed[d] for d in ds]
 limit=5000
 def dfs(J,cols,D):
  nonlocal limit
  if not J:
   P=M([cols[i].entries() for i in range(n)])
   if abs(P.det())==1:return P
   return
  limit-=1
  if limit<=0:return
  i=min(J,key=lambda j:len(D[j]))
  for v in D[i]:
   if limit<=0:return
   E=D.copy()
   for j in J-{i}:
    E[j]=[w for w in D[j] if (v*B*w.transpose())[0,0]==A[i,j] and (w*B*v.transpose())[0,0]==A[j,i]]
    if not E[j]:break
   else:
    Z=dfs(J-{i},cols|{i:v},E)
    if Z!=None:return Z
 return dfs(set(range(n)),{},U)
def find(A,B,ranges):
 for b in ranges:
  for change in [True,False]:
   n=A.nrows()
   if b>=2 and n>=8:continue
   for flip in [False,True]:
    X,Y=(A,B) if not flip else (B,A)
    if change:X,U=improve(X);Y,T=improve(Y)
    for rev in [False,True]:
     P=iso(X,Y.transpose() if rev else Y,b)
     if P!=None:
      if change:P=U.inv(integer=True)*P*T
      if flip:P=P.inv(integer=True)
      assert P*(B.transpose() if rev else B)*P.transpose()==A
      return rev,P.tolist()
if __name__=='__main__':
 fs=json.load(open('forms.json'));ans={}
 for d in sorted(json.load(open('selected.json')),key=lambda d:d['name'] not in minor4.keys()|annulus9.keys()):
  name=d['name']
  A,u=reduce(M(fs[name]));B,v=reduce(M(field(d,'seifert_matrix')))
  R=find(A,B,range(1,3) if name in minor4.keys()|annulus9.keys() else [1])
  if R:ans[name]=[u,v,*R]
  if not R or name in minor4.keys()|annulus9.keys():print(name,A.nrows(),R!=None,flush=True)
  if len(ans)%20==0:json.dump(ans,open('match.json','w'),default=int)
 print(len(ans))
 json.dump(ans,open('match.json','w'),default=int)
