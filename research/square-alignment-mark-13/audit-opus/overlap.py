import sys
g=[l.strip() for l in open(sys.argv[1]) if l.strip()]
n=len(g); assert all(len(r)==n and set(r)<= set('01') for r in g)
P=[(i,j) for i in range(n) for j in range(n) if g[i][j]=='1']
S=set(P); w=len(P)
best=0; arg=[]; cnt={}
R=range(-(n+2),n+3)   # deliberately beyond the 25x25 box
for a in R:
  for b in R:
    if a==0 and b==0: continue
    ov=sum(1 for (i,j) in P if (i+a,j+b) in S)
    cnt[(a,b)]=ov
    if ov>best: best,arg=ov,[(a,b)]
    elif ov==best: arg.append((a,b))
out=[k for k,v in cnt.items() if v and (abs(k[0])>n-1 or abs(k[1])>n-1)]
print("n",n,"weight",w,"maxsidelobe",best,"distance",w-best,"#argmax",len(arg),"nonzero outside box",out)
print("argmax",sorted(arg))
# transpose / symmetries
T=[''.join(g[j][i] for j in range(n)) for i in range(n)]
print("transpose-symmetric",T==g)
