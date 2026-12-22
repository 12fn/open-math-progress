from game import *
conf,order,edges,L=build(1,(1,1),(2,2));K=3
pages=[(i,x) for i in range(2) for x in range(2)]
hole=[next(q for q in pages if not any(q in s for s in c)) for c in conf]
bad=0
for q in range(1,9):
  for p in range(0,K*q+1):
    ok,H=feasible(edges,Fraction(p,q)) if p else (True,[0]*len(edges))
    # feasible uses reduced fraction; rescale
    f=Fraction(p,q); sc=q//f.denominator
    for (on,w),h in zip(order,H):
        c=conf[on]; m=[]
        for i in (0,1):
            a=next(iter(c[1+i])); m.append(min(w[j] for j in range(len(conf)) if hole[j]==a))
        t=next(iter(c[0]))[0]; m.append(min(w[j] for j in range(len(conf)) if hole[j][0]==t))
        F=int(sum(m));E=m.count(2)
        g=max(0,p-q*(K+1-F+E),2*p-q*(2*K+1-F))
        if g!=int(h)*sc: bad+=1
print("n=1 formula mismatches",bad,"states",len(order))
assert bad == 0 and len(order) == 896
