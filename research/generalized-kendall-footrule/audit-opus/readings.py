# independent referee checker: several readings
from fractions import Fraction as Fr
from itertools import permutations, combinations
def inv(s):
    t=[0]*len(s)
    for i,x in enumerate(s): t[x-1]=i+1
    return tuple(t)
def pbar(s,p):
    return [Fr(1) if s[i]==i+1 else Fr(p[i]-p[s[i]-1], (i+1)-s[i]) for i in range(len(s))]
def K(s,D,w,p):
    a=[x*y for x,y in zip(w,pbar(s,p))]; n=len(s)
    return sum(a[i]*a[j]*D[i][j] for i in range(n) for j in range(i+1,n) if s[i]>s[j])
def Fp(s,D,w,p):
    a=[x*y for x,y in zip(w,pbar(s,p))]; n=len(s)
    return sum(a[i]*abs(sum(a[j]*D[i][j] for j in range(n) if j<=i)-sum(a[j]*D[i][j] for j in range(n) if s[j]<=s[i])) for i in range(n))
def Tslot(s,D,w,p):   # items occupying crossed slots of ranking 2 (slide 32, sec 4.3)
    a=[x*y for x,y in zip(w,pbar(s,p))]; n=len(s); r=0
    for i in range(n):
        lo,hi=sorted((i+1,s[i]))
        r+=sum(a[i]*a[j]*D[i][j] for j in range(n) if lo<=s[j]<=hi)
    return r
def Tpos(s,D,w,p):  # items labelled by crossed slots of ranking 1
    a=[x*y for x,y in zip(w,pbar(s,p))]; n=len(s); r=0
    for i in range(n):
        lo,hi=sorted((i+1,s[i]))
        r+=sum(a[i]*a[j]*D[i][j] for j in range(n) if lo<=j+1<=hi)
    return r
def move(s,D,w):  # data travels
    t=inv(s); n=len(s)   # item with rank k carries data of t[k]
    return t,[[D[t[a]-1][t[b]-1] for b in range(n)] for a in range(n)],[w[t[a]-1] for a in range(n)]
def two(cls,q): 
    n=len(cls); return [[0 if i==j else (1 if cls[i]==cls[j] else q) for j in range(n)] for i in range(n)]
def rep(name,s,D,w,p):
    n=len(s); si=inv(s); st,Dt,wt=move(s,D,w)
    f=Fp(s,D,w,p)
    print(name,s,'K',K(s,D,w,p),'K(inv) fixed',K(si,D,w,p),'moved',K(st,Dt,wt,p),"| F'",f,'F fixed',(f+Fp(si,D,w,p))/2,'F moved',(f+Fp(st,Dt,wt,p))/2,
      '| Tslot',Tslot(s,D,w,p),'fixed-sym',Fr(Tslot(s,D,w,p)+Tslot(si,D,w,p),2),'box-sym',Fr(Tslot(s,D,w,p)+Tpos(s,D,w,p),2))
    assert Tpos(s,D,w,p)==Tslot(st,Dt,wt,p)
if __name__=='__main__':
    s=(6,3,2,5,4,1); D=two([1,0]*3,101); w=[1]*6
    rep('six p=i',s,D,w,[1,2,3,4,5,6])
    rep('six delta=all ones literal p=(1,1,2..)',s,D,w,[1,1,2,3,4,5])
    rep('six talk p=(0,1,..)',s,D,w,[0,1,2,3,4,5])
    for q in range(2,12): 
        D=two([1,0]*3,q); a=[1,2,3,4,5,6]
        print(q,K(s,D,w,a),Fp(s,D,w,a),end='; ')
    print()
    rep('rot5',(2,3,4,5,1),two([1,0,0,0,0],101),[1]*5,[1,2,3,4,5])
    rep('rot4 q5',(2,3,4,1),two([1,0,0,0],5),[1]*4,[1,2,3,4])
    D=[[0,0,1],[0,0,1],[1,1,0]]
    rep('paper tight ex',(3,1,2),D,[1]*3,[1,2,3])
    for n in range(3,8):
        # paper example extended: last item = c far from others, items 1..n-1 mutually 0; order: b c .. a
        D=[[0 if (i==j or (i<n-1 and j<n-1)) else 1 for j in range(n)] for i in range(n)]
        rep('ext%d'%n,(n,)+tuple(range(1,n)),D,[1]*n,list(range(1,n+1)))
    for m in range(1,9):
        n=2*m+2; s=[n]+[0]*(n-2)+[1]
        for r in range(1,m+1): s[2*r-1]=2*r+1; s[2*r]=2*r
        for q in (1,2,7,101):
            D=two([i%2 for i in range(n)],q); p=list(range(1,n+1)); w=[1]*n
            assert K(s,D,w,p)==(3*m+1)*q+2*m and Fp(s,D,w,p)==2*(m+1)*q+4*m and inv(s)==tuple(s)
            st,Dt,wt=move(tuple(s),D,w); assert Dt==D
