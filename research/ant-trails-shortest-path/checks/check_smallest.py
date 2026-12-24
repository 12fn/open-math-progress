"""Corollary P1: s->v->d with s->x->v and v->y->d, 1-delta<=.07, any survivals. From the definition, written separately from check_series.cpp."""
import sys,random,math
if not __debug__: sys.exit("no -O")
rnd=random.Random(5)
def run(eps,mv,mx,my,f,b,p,T):
    E=[('s','v'),('s','x'),('x','v'),('v','d'),('v','y'),('y','d')]; m=dict(s=1,d=1,v=mv,x=mx,y=my)
    F={k:0. for k in m}; B={k:0. for k in m}; G=[-math.log(mx),-math.log(my)]; pr=[((0,1),(0,2)),((3,4),(3,5))]
    L=lambda:[(math.log(p[a[0]]/p[a[1]]),math.log(p[c[0]]/p[c[1]])) for a,c in pr]
    LAG=2; tw=0
    old=L(); om=eps*(1-eps)**-7; hist=[9.]*4; worst=0; act_ok=0
    for t in range(T):
        F['s']=f;B['d']=b
        o={k:sum(p[i] for i,e in enumerate(E) if e[0]==k) for k in m}; n={k:sum(p[i] for i,e in enumerate(E) if e[1]==k) for k in m}
        y=[F[e[0]]*(p[i]/o[e[0]]) for i,e in enumerate(E)]; z=[B[e[1]]*(p[i]/n[e[1]]) for i,e in enumerate(E)]
        q=p; p=[(1-eps)*p[i]+eps*(y[i]+z[i]) for i in range(6)]
        F={k:m[k]*sum(y[i] for i,e in enumerate(E) if e[1]==k) for k in m}; B={k:m[k]*sum(z[i] for i,e in enumerate(E) if e[0]==k) for k in m}
        new=L()
        if t>80/eps:
            M=max(hist)
            for j in (0,1):
                X,Y=old[j]; Z=Y-X
                dX=new[j][0]-X; dY=new[j][1]-Y
                (e0,e1),(l0,l1)=pr[j]     # theta measured from the arrivals
                th=(math.log(z[e1]/q[e1]/(z[e0]/q[e0]))+G[j]+Z, math.log(y[l1]/q[l1]/(y[l0]/q[l0]))+G[j]-Z)
                for h in th:
                    assert abs(h)<=LAG*M+1e-9,('theta',h,M)
                    if M>1e-6: tw=max(tw,abs(h)/(2*M))
                for D,a in ((dX,G[j]+Z),(dY,G[j]-Z)):
                    hi=max(0,a+2*M)*om*1.001+1e-12; lo=min(0,a-2*M)*om*1.001-1e-12
                    assert lo<=D<=hi,(eps,mv,mx,my,f,b,t,D,lo,hi)
                    worst=max(worst,abs(D)/(om*(abs(a)+2*M)+1e-12))
            if t>T/2:
                act=[j for j in (0,1) if min(old[j])<21]
                if act:
                    j=max(act,key=lambda j:G[j]); assert min(new[j])>min(old[j])-1e-13; act_ok+=1
        hist=hist[1:]+[max(abs(new[j][k]-old[j][k]) for j in (0,1) for k in (0,1))]; old=new
        if max(max(q) for q in new)>600: break   # e^-745 underflows; shares are formed before multiplying
    return old,worst,act_ok,tw
w=0;ok=0;tw=0;un=0
for r in range(60):
    g=10**rnd.uniform(-2,0); a=run(rnd.choice([.07,.07,rnd.uniform(.02,.07)]),rnd.uniform(.3,1),math.exp(-g),math.exp(-g*rnd.uniform(.05,1)),10**rnd.uniform(-.7,.7),10**rnd.uniform(-.7,.7),[10**rnd.uniform(-2,2) for _ in range(6)],150000)
    w=max(w,a[1]);ok+=a[2];tw=max(tw,a[3]);un+=min(min(q) for q in a[0])<math.log(99)
assert un==2 and tw<=.5+1e-6,(un,tw)
print("60 starts; measured theta up to %.3f of 2M; step bound used up to %.3f; late steps checked %d; starts with a best share still below .99 at the end (for the largest gap in use, min(X,Y) is asserted to rise): %d"%(tw,w,ok,un)); print("ALL OK")
