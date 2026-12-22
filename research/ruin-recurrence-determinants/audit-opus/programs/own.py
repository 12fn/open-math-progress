import random
from fractions import Fraction as F
random.seed(20261222)
def law(L,zero=0.35,sub=False,mustmin=None):
    while True:
        w=[0 if random.random()<zero else random.choice([1,2,3,7,50,1000]) for _ in range(L)]
        if mustmin is not None:
            for i in range(mustmin): w[i]=0
            if w[mustmin]==0: w[mustmin]=random.choice([1,1,5])
        if sum(w): break
    t=sum(w)+(random.randint(1,9) if sub else 0)
    return [F(a,t) for a in w]
g=lambda p,i: p[i] if 0<=i<len(p) else F(0)
def det(M):
    M=[r[:] for r in M]; n=len(M); d=F(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return F(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            for k in range(c,n): M[r][k]-=f*M[c][k]
    return d
def solve(M,b):
    n=len(M); D=det(M); out=[]
    for j in range(n):
        A=[r[:] for r in M]
        for i in range(n): A[i][j]=b[i]
        out.append(det(A)/D)
    return out
def homog(h,N):                        # GJ (5),(6)
    x=[F(1),F(0)]; y=[F(0),F(1)]
    for n in range(2,N+3):
        for q in (x,y): q.append((q[n-2]-sum(g(h,n-i)*q[i] for i in range(1,n)))/h[0])
    return x,y
def seas(X,Y,N):
    s=[sum(g(X,i)*g(Y,k-i) for i in range(k+1)) for k in range(len(X)+len(Y))]
    x=lambda i:g(X,i); y=lambda i:g(Y,i); S=lambda k:sum(s[:k+1]); Xb=lambda k:1-sum(X[:k+1])
    return s,x,y,S,Xb
def eight(X,Y,N):                      # AG p5 table and recursions, all four columns
    s,x,y,S,Xb=seas(X,Y,N); s0=s[0]
    a=[F(1),F(0),F(0),-1/s0]; b=[F(0),F(1),F(0),-(S(2)+Xb(2)*y(0)+Xb(1)*y(1))/s0]
    c=[F(0),F(0),F(1),-(S(1)+Xb(1)*y(0))/s0]; e=[F(0)]*3+[1/s0]
    for n in range(4,N+4):
        sm=lambda q:sum(g(s,n-k)*q[k] for k in range(1,n))
        A=(a[n-4]-sm(a))/s0; B=(b[n-4]-sm(b)+x(n-1)*y(0)+x(n-2)*y(1))/s0
        C=(c[n-4]-sm(c)+x(n-2)*y(0))/s0; E=(e[n-4]-sm(e))/s0
        a.append(A);b.append(B);c.append(C);e.append(E)
    return a,b,c,e
def nine(X,Y,N):                       # AG p6 table and recursions
    s,x,y,S,Xb=seas(X,Y,N); L=s[1]+Xb(1)*y(0)
    a=[F(1),F(0),-1/L]; b=[F(0),F(1),-(S(2)+Xb(2)*y(0)+Xb(1)*y(1))/L]; e=[F(0),F(0),1/L]
    for n in range(3,N+3):
        sm=lambda q:sum(g(s,n+1-k)*q[k] for k in range(1,n))
        A=(a[n-3]-sm(a)+x(n-1)*y(0)*a[2])/s[1]
        B=(b[n-3]-sm(b)+x(n)*y(0)+x(n-1)*y(1)+x(n-1)*y(0)*b[2])/s[1]
        E=(e[n-3]-sm(e)+x(n-1)*y(0)*e[2])/s[1]
        a.append(A);b.append(B);e.append(E)
    return a,b,e
def diffdet(cols,n): 
    d=len(cols); return det([[q[n+i]-q[n] for q in cols] for i in range(1,d+1)])
def mono(T): return all(1<=T[i] for i in range(len(T))) and all(T[i]<=T[i+1] for i in range(len(T)-1))
def mean(p): return sum(i*q for i,q in enumerate(p))
if __name__=="__main__":
    N=32; st={}
    def rec(k,ok,big): 
        r=st.setdefault(k,[0,0,0]); r[0]+=1; r[1]+=not ok; r[2]+=big
    for t in range(150):
        L=random.choice([1,2,3,6,7,9,13]); h=law(L,mustmin=0,sub=t%10==9)
        x,y=homog(h,N); D=[x[n]*y[n+1]-y[n]*x[n+1] for n in range(N+1)]
        rec('H',mono([(-1)**n*D[n] for n in range(N+1)]) and D[1]==-1/h[0],mean(h)>=2)
    for t in range(110):
        X=law(random.choice([1,2,3,6,8,11]),mustmin=0,sub=t%10==9);Y=law(random.choice([1,2,3,6,7,10]),mustmin=0)
        a,b,c,e=eight(X,Y,N); D=[diffdet((a,b,c),n) for n in range(N+1)]
        rec('8 corrected sign',mono([(-1)**(n+1)*D[n] for n in range(N+1)]),mean(X)+mean(Y)>=4)
        rec('8 printed sign (fail count)',mono([(-1)**n*D[n] for n in range(N+1)]),mean(X)+mean(Y)>=4)
    for t in range(140):
        if t%2: X=law(random.choice([2,3,6,8,11]),mustmin=1);Y=law(random.choice([1,2,3,7,10]),mustmin=0)
        else:   Y=law(random.choice([2,3,6,8,11]),mustmin=1);X=law(random.choice([1,2,3,7,10]),mustmin=0)
        a,b,e=nine(X,Y,N); D=[diffdet((a,b),n) for n in range(N+1)]
        rec('9 '+('X' if t%2 else 'Y')+' min 1',mono(D),mean(X)+mean(Y)>=4)
    print('key: [cases, failures, cases violating mean condition], n=0..%d'%N); print(st)
