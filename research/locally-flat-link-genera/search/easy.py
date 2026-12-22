from match import *
def reductions2(A):
 n=A.nrows()
 for V in [A,A.transpose()]:
  if V.det():return
  H,U=V.hnf(transform=True)
  for x in M(U.tolist()[V.rank():]).lll().tolist():
   z=(V*M([x]).transpose()).entries()
   for i,j in itertools.product(range(n),repeat=2):
    if i==j or abs(z[i])!=1 or abs(x[j])!=1:continue
    y=[int(k==i)*z[i] for k in range(n)]
    R=M([y,x]+[[int(k==l)-z[l]*y[k] for k in range(n)] for l in range(n) if l not in (i,j)])
    assert abs(R.det())==1
    B=R*A*R.transpose()
    yield R,M([r[2:] for r in B.tolist()[2:]])
def red(A):
 L=[]
 while True:
  a=min(reductions2(A),key=lambda a:sum(t*t for t in a[1].entries()),default=None)
  if a==None:a=next(reductions(A),None)
  if a==None:return A,L
  U,A=a;L.append(U.tolist())
if __name__=='__main__':
 ans=json.load(open('match.json'));fs=json.load(open('forms.json'))
 for d in json.load(open('selected.json')):
  name=d['name']
  if name in ans:continue
  A,u=red(M(fs[name])); B,v=red(M(field(d,'seifert_matrix')))
  R=find(A,B,[1,2,3] if A.nrows()<=4 else [1])
  if R:ans[name]=[u,v,*R]
  if not R or name in annulus9.keys()|minor4.keys():print(name,A.nrows(),R!=None,flush=True)
 print(len(ans))
 json.dump(ans,open('easy.json','w'),default=int)
