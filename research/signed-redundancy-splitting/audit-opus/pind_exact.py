# P-hat-ind (Def 4.3) misinformation failure: exact search, S ternary, A,B bits; ps=w/W, P(A=1|s)=a/10, P(B=1|s)=b/10
from fractions import Fraction as F
from math import log2
import random
def ev(w,a,b,D=10):
    W=sum(w);q={}
    for s in range(len(w)):
        for i in(0,1):
            for k in(0,1):
                q[s,i,k]=F(w[s],W)*(F(a[s],D) if i else 1-F(a[s],D))*(F(b[s],D) if k else 1-F(b[s],D))
    m=lambda f:(lambda d:[d.__setitem__(f(k),d.get(f(k),0)+v) for k,v in q.items()] and d)({})
    s=m(lambda k:k[0]);A=m(lambda k:k[1]);B=m(lambda k:k[2]);sa=m(lambda k:k[:2]);sb=m(lambda k:(k[0],k[2]));ab=m(lambda k:k[1:])
    out={}
    for d in(1,-1):
        R=[];Bt=[]
        for (S,i,k),v in q.items():
            
            if v==0: continue
            X=sa[S,i]/s[S]/A[i];Y=sb[S,k]/s[S]/B[k];J=v/s[S]/ab[i,k];C=X*Y/J
            assert C==ab[i,k]/A[i]/B[k]
            if all(d*(t-1)>0 for t in(X,Y,J,C)):R.append(((S,i,k),v,C))
        for (S,k),v in sb.items():
            if v==0: continue
            Y=v/s[S]/B[k]
            if d*(Y-1)>0:Bt.append(((S,k),v,Y))
        out[d]=(d*sum(float(v)*log2(c) for _,v,c in R),d*sum(float(v)*log2(c) for _,v,c in Bt),R,Bt)
    return out
if __name__=='__main__':
    random.seed(2);best=[]
    for _ in range(300000):
        w=[random.randint(1,9) for _ in range(3)];a=[random.randint(1,9) for _ in range(3)];b=[random.randint(1,9) for _ in range(3)]
        # quick float path
        W=sum(w);p=[t/W for t in w];A1=sum(p[i]*a[i]for i in range(3))/10;B1=sum(p[i]*b[i]for i in range(3))/10
        AB={}
        P=lambda t,i:t/10 if i else 1-t/10
        for i in(0,1):
            for k in(0,1):AB[i,k]=sum(p[s]*P(a[s],i)*P(b[s],k)for s in range(3))
        R=B_=0
        for s in range(3):
            for k in(0,1):
                y=P(b[s],k)/P(B1*10,k)
                if y<1-1e-12:
                    B_-=p[s]*P(b[s],k)*log2(y)
                    for i in(0,1):
                        x=P(a[s],i)/P(A1*10,i);c=AB[i,k]/P(A1*10,i)/P(B1*10,k);
                        if x<1-1e-12 and c<1-1e-12 and x*y/c<1-1e-12:R-=p[s]*P(a[s],i)*P(b[s],k)*log2(c)
        if B_>1e-6 and R>B_*1.02: best.append((R/B_,w,a,b))
    best.sort(reverse=True);print(len(best))
    if best:
        t=best[0];print(t);o=ev(*t[1:]);print(o[-1],o[1][:2])
        t=min(best,key=lambda t:sum(t[1]));print(t);print(ev(*t[1:])[-1])
