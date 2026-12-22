# Written by the referee.
from windows import *
N=int(sys.argv[1])
# Section 3, folded family; also the criterion: attains B iff r in {0,1}
cnt=0;crit=0
def folded(n,k):
    K=k if k%2==0 else n-k; h=K//2; s=inv(n,K); t=inv(k,n); m=(n-1)//2
    F=[2*x+1 if x<=m else 2*(n-x) for x in range(n)]
    u=t if (K*t+1)%n==0 else -t; assert (K*u+1)%n==0
    return [F(i*u%n) if callable(F) else F[i*u%n] for i in range(n)],h,s
for n,k in pairs(N):
    if n%2==0: continue
    p,h,s=folded(n,k); D=disc2(p,k)//2; r=h%s; c=-(-h//s); assert 2*c==B2(n,k); 
    assert (D==c)==(r in(0,1)),(n,k,D,c,r); crit+=1; cnt+= r in(0,1)
print('folded: pairs',crit,'family members',cnt)
for n,k in ((2171,402),(507,127),(23,10)):
    p,h,s=folded(n,k); print(n,k,'s',s,'r',h%s,'D',disc2(p,k)/2,'B',B2(n,k)/2)
for k in range(3,100,2):
    n=4*k-1;p,h,s=folded(n,k);assert s==(3) and h%3==1 and disc2(p,k)==k+1==B2(n,k)
for s in range(3,30,2):
  for q in range(1,6):
    k=2*(q*s+1)
    for n in range(2*k+1,6*k,2):
        if n*s%k in(1,k-1):
            p,h,ss=folded(n,k);assert ss==s and disc2(p,k)==2*(q+1)==B2(n,k)
# LOOPS.md, parts 1-2
def rising(n,c):
    A=list(range(0,3*c,3))+list(range(3*c,n,2)); S=set(A); return A+[x for x in range(n-1,-1,-1) if x not in S]
c1=c2=0;one=[];viol=[]
for n,k in pairs(N):
    t=inv(k,n); d,c=divmod(n,2*t); assert d>=1 and 1<=c<2*t and c!=t
    B=B2(n,k); 
    if n%2 and c==1:
        assert B==2*d and k==2*d; one.append((n,k,B/2))
    elif n%2: assert B==2*(d+1)
    else: assert B==(2*d+1 if c<=t+1 else 2*d+3)
    if c<t or d>=2:
        P=rising(n,c); p=[1+P[i*t%n] for i in range(n)]; D=disc2(p,k)
        # explicit H word
        De=[P[(i+1)%n]-P[i] for i in range(n)]
        for i in range(n):
            f=(2+(i<c)-(i==d*t-1)) if i<d*t else (-2+(i>=2*d*t-c and (i-(2*d*t-c))%2==0)+(i==n-1)); assert f==De[i],(n,k,i)
        H=[0]*(n+t)
        for r in range(t):
            E=0 if c%2 else -(-1)**r   # doubled
            Fr_=sum(1 for s in range(-c,0) if (s-r)%t==0 and (s+c)%2==0)
            H[r]=-2*d+E-2*Fr_+2*(r==t-1)
        for i in range(n): H[i+t]=H[i]+2*De[i]
        assert all(H[n+r]==H[r] for r in range(t)); assert max(map(abs,H[:n]))==D
        if c<t:
            c1+=1
            if D>(B if n%2 else B+2): viol.append((n,k,t,c,D/2,B/2))
        else:
            c2+=1; assert D<=(2*(d+2) if n%2 else 2*d+3),(n,k)
            if n%2==0 and c>t+1: assert D==B
            assert D<=B+2
print('LOOPS.md, parts 1 and 2:',c1,c2,'; odd n with c=1:',len(one),one[:4],'; construction above B for odd n, above B+1 for even n:',len(viol),viol[:4], 'all have c=1:',all(v[3]==1 for v in viol))
# part 3
c3=0
for k in range(5,N//2,2):
  for t in range(2,N//k+1):
    for dl in (1,-1):
        n=k*t+dl
        if n<=2*k or n>N: continue
        A=list(range(0,3*t,3))+list(range(3*t,n,2));S=set(A);P=A+[x for x in range(n-1,-1,-1) if x not in S]
        p=[1+P[i*t%n] for i in range(n)];D=disc2(p,k);l=(k-3)//2
        assert D==B2(n,k)==(2*l+4 if n%2 else 2*l+3) or (D<=B2(n,k)),(n,k,D,B2(n,k)); assert B2(n,k)==(2*l+4 if t%2==0 else 2*l+3)
        N0=k*t;u=(l+1)*t
        S_=[2*sum(P[(i+j*t)%n] for j in range(k))-k*(n-1) for i in range(n)]
        e=lambda r:(r%2)+((t-r)%2) # doubled
        if dl==1: assert all(S_[r]==2*l+4-e(r) and S_[(u+r)%n]==S_[r]-2*k for r in range(1,t+1)) and max(S_)==max(S_[r] for r in range(1,t+1)) and min(S_)==min(S_[(u+r)%n] for r in range(1,t+1))
        else:
            assert all(S_[r]==-2*l-2-e(r)+2*(r==t-1) for r in range(t)),(n,k); assert all(S_[u+r]==S_[r]+2*k for r in range(t-1)) and S_[u-1]==S_[t-1]+2*k-4
            assert min(S_)==min(S_[:t]) and max(S_)==max(S_[u-1:u+t-1])
        c3+=1
print('LOOPS.md, part 3, ok',c3)
