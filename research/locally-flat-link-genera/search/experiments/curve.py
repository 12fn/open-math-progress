import regina as R
def matchs(seq):
 if not seq:yield {};return
 a,t=seq[0]
 for i in range(1,len(seq),2):
  b,s=seq[i]
  if s+t:continue
  for l in matchs(seq[1:i]):
   for r in matchs(seq[i+1:]):
    yield l|r|{a:b,b:a}
def curve(s,f):
 # B1 B2, Q, B3 B4, R, P1 P2
 # signs on Q P R from boundary neg -> along parallel cores positive
 sig=[1,-1,-1,s,s]
 # on B at outward endpoint 3,4 (bottom ordering oriented ccw in D). travel to 0,1, reverse? half twist per band, 2 bands -> ordering reversed
 # at B other disk the two endpoints join reversed. visits exchange places twice
 # Q coming in, B runs from 3 to 0 over Q
 # E connects P6 to Q and P7 to R (or vice). E cyclic order reversed. B winds two.
 for m in matchs(list(enumerate([-1,-1,-1,1,1,-1,1,1]))):
  for u in [2,5]:
   for a in [1,-1]:
    for b in [1,-1]:
     for q in [[-4,-5],[-5,-4]]:
      for t in [True,False]:
       arcs={3:(1,[-2*b,4,3*b]),4:(0,[2*b,5,-3*b]),6:(u,[a]+(q if u==2 else [])),7:(7-u,[-a]+(q if u==5 else []))}
       if not t:arcs={i:(j,l[1:]+l[:1] if i==3 or i==4 else l) for i,(j,l) in arcs.items()}
       i=3;seen=[];v=[]
       while i not in seen:
        seen.append(i);j,l=arcs[i];v+=l;i=m[j]
       if len(seen)!=4:continue
       p={v[(k+1)%len(v)]:x for k,x in enumerate(v)}
       rot={}
       for i,h in enumerate(sig,1):
        c=[(p[-i],-1),(i,1),(-i,1),(p[i],-1)]
        for x,y in zip(c,c[1:]+c[:1]):
         if h==1:rot[x[0],-x[1]]=y
         else:rot[y[0],-y[1]]=x
       n=0
       while rot:
        n+=1;i=next(iter(rot))
        while i in rot:i=rot.pop(i)
       if n!=7:continue
       L=R.Link.fromData(sig,[v]);L.intelligentSimplify()
       if f or L.size()==0:print(s,m,u,a,b,q,t,L.size(),v)
if __name__=='__main__':
 for s in [-1,1]:curve(s,True)
