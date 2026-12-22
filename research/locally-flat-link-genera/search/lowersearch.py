from form import *
from sympy import factorint
def screen(d,V):
 n=V.nrows();k=(n+1-d['components'])//2-json.loads(d['topological_four_genus'])[0]
 H=V+V.transpose();D=abs(int(H.det()))
 if n==2*k+1 and D:
  for p,e in factorint(D).items():
   if e==1 and p>2:
    B=H.inv()*D
    for i in range(n):
     b=int(B[i,i])
     if pow(b*d['signature'],(p-1)//2,p)==p-1:return ['minor',p,i]
 # H+i a J
 for t in [0,1,2,3,4,5,7,10,20,50,100]:
  J=(V-V.transpose())*t
  R=M([a+b for a,b in zip(H.tolist(),J.tolist())]+[a+b for a,b in zip((-J).tolist(),H.tolist())])
  f=R.charpoly().coeffs()
  def var(l):
   s=[x>0 for x in l if x]
   return sum(a!=b for a,b in zip(s,s[1:]))
  if min(var(f),var([(-1)**i*x for i,x in enumerate(f)]))<2*k:return ['sig',t]
if __name__=='__main__':
 fs=json.load(open('forms.json'));ans={};cnt=collections.Counter()
 for d in json.load(open('selected.json')):
  name=d['name'];S=screen(d,M(fs[name]))
  if S:ans[name]=S
  cnt[d['components'],d['topological_four_genus'][1],S[0] if S else 'upper' if name in json.load(open('upper.json')) else '?']+=1
  if d['components']==2 and not S and name not in json.load(open('upper.json')):print(name,d['topological_four_genus'])
 print(cnt,len(ans))
 json.dump(ans,open('lower.json','w'))
