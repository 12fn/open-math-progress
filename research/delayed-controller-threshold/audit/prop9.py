from fractions import Fraction as F
def mul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def ev(p,x):
    s=F(0)
    for c in reversed(p): s=s*x+c
    return s
def run(w,n):
    d=F(1,100); hist=[([F(30)],d),([F(0)],1-d)]  # v^2 on the previous unit
    v=F(1); vals=[v]
    for _ in range(n):
        new=[]
        for sq,L in hist:
            p=[v]+[-w*c/(k+1) for k,c in enumerate(sq)]; new.append((p,L)); v=ev(p,L)
        vals.append(v); hist=[(mul(p,p),L) for p,L in new]
    return vals
for w in (F(5,3),F(14,5),F(4)):
    V=run(w,4); print(w,[float(x) for x in V])
w=F(14,5);V=run(w,4);D=V[3]-w*V[2]**2-w*V[3]**2
print('D',float(D),'q bound',float(w*V[3]**2/D),'3 w v(3)',float(3*w*V[3]),'v(4)>=v3-w v2^2',V[4]>=V[3]-w*V[2]**2); assert D>0 and w*V[3]**2<=D and 3*w*V[3]<1
V=run(F(5,3),3);assert V[3]<0; assert run(F(4),1)[1]==F(-1,5)
