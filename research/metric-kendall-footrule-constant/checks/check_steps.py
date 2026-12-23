# Exact check of every counting step in proof.md, sections 2 to 5, on all permutations of n<=N and on random larger ones. A test, not part of the proof. usage: check_steps.py N seconds
# Steps: (i) sum over S(v) of 1-beta >= G for x<=v<z; (ii) reweighted sum <= concave bound; (iii) counts for |Y|,|W|,q,r; (iv) true load <= scalar bound; (v) K <= sum load*d+(1+p)(M+N) for random metrics.
from fractions import Fraction as Q
from itertools import permutations
import sys,random,time
p,l=Q(83,200),Q(23,40);one=Q(1);stat=[0,0,Q(0)]
def peak(al,e):
    s=e+p*al
    if s<=0:return Q(0)
    w=s/(2*p);return al*e if w>=al else s*w/2
def side(lt,L,U):
    S={x:[z for z in U if lt(x,z)] for x in L};P={z:[x for x in L if lt(x,z)] for z in U};c={x:len(S[x]) for x in L};cu={z:len(P[z]) for z in U}
    a={x:sum(lt(u,x) for u in L) for x in L};b={z:sum(lt(z,w) for w in U) for z in U};be={z:Q(b[z],cu[z]) for z in U};rho={z:1-l*be[z] for z in U};cr={x:sum(rho[z] for z in S[x]) for x in L}
    for x in L:assert c[x]>=max(a[x],1)
    for z in U:assert cu[z]>=max(b[z],1)
    D={x:max(Q(0),1+p*Q(a[x],c[x])-p*sum((Q(1,c[y]) for y in L if lt(x,y)),Q(0))) for x in L};ld={};info={}
    for x in L:
        sD=sum((D[u] for u in L if lt(u,x)),Q(0))
        for z in S[x]:
            Y=[y for y in L if lt(x,y) and lt(y,z)];q=sum((Q(1,c[y]) for y in Y),Q(0));A,B,X,Z=a[x],b[z],c[x],cu[z];bz=be[z]
            G=B*(1-bz/2)
            if Y:assert q>=Q(len(Y),X)                                                               # c(y)<=c(x)
            if A>B:
                y_=len(Y);t=max(Q(B),A-(X-y_/q)) if Y else Q(B);G=Q(A,2)+Q(B*B,2)*(Q(1,A)-Q(1,Z))+Q(y_,2*A*(A+y_))*(t*t-B*B)
                if Y:assert X-y_/q>=0 and sum(sum(1 for y in Y if lt(y,w)) for w in S[x])*q>=y_*y_
            for v in Y+[x]:assert sum(1-be[w] for w in S[v])>=G                                      # (i)
            Qt=rho[z]*sum((1/cr[y] for y in Y),Q(0));Qb=rho[z]*q/((1-l)+l*G*q/len(Y)) if Y else Q(0);assert Qt<=Qb   # (ii)
            al=Q(A,X);k=rho[z]/((1-l)+l*G/X)
            load=D[x]*(1+Qt)+rho[z]/cr[x]*sD;bd=max(Q(0),1+p*al-p*q)*(1+Qb)+k*peak(al,1-p*q);assert load<=bd   # one-sided charge
            ld[x,z]=load;info[x,z]=(A,X,len(Y),q,bd)
    return ld,info
def scal(A,B,X,Z,Y,q,r,t,u): # the two one-sided bounds are at most the scalar functions of the certified inequality (units a=1)
    if A==0:return
    b,X,Z,Y,al=Q(B,A),Q(X,A),Q(Z,A),Q(Y,A),Q(A,X);y=1/(1+Y);be=b/Z;W=min(X-b,r*Z);assert r<=X-1+(1-b)*y and X>=1 and Z>=1+Y and q<=Y<=q*X
    d=X-Y/q if Y else Q(0);h=max(b,1-d);G=(1+b*b*(y-1/Z)+(1-y)*h*h)/2 if Y else (1+b*b*(1-1/Z))/2;H=1-al/2
    s1=max(Q(0),1+p*al-p*q)*(1+((1-l*be)*q/(1-l+l*G*q/Y) if Y else 0))+(1-l*be)/(1-l+l*G*al)*peak(al,1-p*q)
    s2=max(Q(0),1+p*be-p*r)*(1+((1-l*al)*r/(1-l+l*H*r/W) if W else 0))+(1-l*al)/(1-l+l*H/Z)*peak(be,1-p*r)
    assert t<=s1 and u<=s2,(t,s1,u,s2);assert 1+s1+s2<=Q(253,50)
def check(w,rng,costs):
    n=len(w);pos=[0]*n
    for k,i in enumerate(w):pos[i]=k
    r=[[i<j and pos[i]>pos[j] for j in range(n)] for i in range(n)]
    pr=[sum(r[i][j] for i in range(n)) for j in range(n)];su=[sum(t) for t in r];V=[i for i in range(n) if pr[i]+su[i]];L=[i for i in V if pr[i]<=su[i]];U=[i for i in V if pr[i]>su[i]]
    if not V:return
    f,fi=side(lambda i,j:r[i][j],L,U);g,gi=side(lambda i,j:r[j][i],U,L);load={}
    for x,z in f:
        (A,X,Y,q,t),(B,Z,W,s,u)=fi[x,z],gi[z,x];load[x,z]=1+f[x,z]+g[z,x];stat[0]+=1;stat[2]=max(stat[2],load[x,z])
        assert Z>=A+Y and X>=B+W                                                                          # (iii)
        for a,b,x_,z_,y_,w_,q_,r_ in ((A,B,X,Z,Y,W,q,s),(B,A,Z,X,W,Y,s,q)):
            if a>=b and a>0:assert a*q_<=y_ and (a+y_)*r_<=w_+Q((x_-a)*y_,a)
        assert 1+t+u<=Q(253,50),(w,x,z,1+t+u);scal(*((A,B,X,Z,Y,q,s) if A>=B else (B,A,Z,X,W,s,q)),t if A>=B else u,u if A>=B else t)                                                              # (iv)
    for _ in range(costs):
        k=rng.randrange(1,5);pt=[[rng.randrange(4) for _ in range(k)] for _ in range(n)];d=lambda i,j:sum(abs(s-t) for s,t in zip(pt[i],pt[j]))
        if rng.random()<.5:
            m=[[0 if i==j else rng.randrange(1,3) for j in range(n)] for i in range(n)];d=lambda i,j:m[min(i,j)][max(i,j)]
        K=sum(d(i,j) for i in range(n) for j in range(n) if r[i][j]);bal=[sum(d(i,j)*(r[i][j]-r[j][i]) for j in range(n)) for i in range(n)]
        MN=sum(max(0,-bal[i]) for i in L)+sum(max(0,bal[i]) for i in U);C=sum(d(x,z) for x,z in load);assert C+MN==sum(max(0,v) for v in bal)
        assert K<=sum(load[e]*d(*e) for e in load)+(1+p)*MN                                               # (v)
        stat[1]+=1
rng=random.Random(5)
for n in range(2,int(sys.argv[1])+1):
    for w in permutations(range(n)):check(w,rng,1)
    print('all permutations of',n,'crossing pairs',stat[0],'costs',stat[1],'largest load',float(stat[2]),flush=True)
t0=time.time();c=0
while time.time()-t0<float(sys.argv[2]):
    n=rng.randrange(8,45);w=list(range(n));h=rng.random()*n*rng.random();w.sort(key=lambda i:-i+rng.random()*h)
    if rng.random()<.3:
        k=rng.randrange(n);w=w[:k]+rng.sample(w[k:],n-k)
    check(w,rng,2);c+=1
print('random orders',c,'crossing pairs',stat[0],'costs',stat[1],'largest load',float(stat[2]),'ALL STEPS PASSED')
