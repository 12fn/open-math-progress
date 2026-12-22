exec(open('ta.py').read().split('for name,q')[0])
import cmath
def slope(L,q,k):
 v,rows=fox(L,q);s,N=raw(L)
 z=cmath.exp(2j*cmath.pi*k/q)
 def mat(b):return S.Matrix([[0,z**v[b]],[z**-v[b],0]])
 I=S.eye(2)
 X=[S.Matrix([S.eye(2*len(v)).row(2*i),S.eye(2*len(v)).row(2*i+1)]) for i in range(len(v))]
 eq=[]
 for j,a,b,h in rows:
  if h==-1:j,a=a,j
  eq.append(X[b]+mat(b)*X[a]-X[j]-mat(j)*X[b])
 periods=[];long=[]
 for c in L.components():
  i=c.id()
  while i%2:i=N[i]
  m=i//2
  periods.append(((I+mat(m))*X[m]).row(0))
  a=N[i];A=S.zeros(2,2*len(v));e=0
  while True:
   if not a%2:
    j,_,b,h=rows[a//2];e+=h
    A=mat(b)*A+(I if h>0 else -mat(b))*X[b]
   if a==i:break
   a=N[a]
  if e%2:A=mat(m)*A+X[m];e+=1
  long.append(A.row(0)-periods[-1]*(e//2))
 M=S.Matrix.vstack(*eq,*periods)
 F=S.Matrix.vstack(*long)
 D=[[complex(t) for t in r]+[complex(j==u) for u in [M.rows-2,M.rows-1]] for j,r in enumerate(M.tolist())]+[[complex(t) for t in r]+[0j,0j] for r in F.tolist()]
 p=0
 for i in range(M.cols):
  j=next((j for j in range(p,M.rows) if abs(D[j][i])>1e-6),None)
  if j==None:continue
  D[j],D[p]=D[p],D[j];u=D[p][i]
  r=D[p]=[x/u for x in D[p]]
  for j in range(p+1,len(D)):
   D[j]=[x-D[j][i]*y for x,y in zip(D[j],r)]
  p+=1
 print(p,max(abs(x) for r in D[p:M.rows] for x in r),max(abs(x) for r in D[-2:] for x in r[:-2]))
 print([[-x for x in r[-2:]] for r in D[-2:]])
for name,q in [('L11a192{0}',5),('L11n118{1}',3)]:
 for k in range(1,(q+1)//2):slope(get(ds[name]),q,k)
