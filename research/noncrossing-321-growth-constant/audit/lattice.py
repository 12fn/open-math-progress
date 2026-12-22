# Own exclusion test. rho from MY enclosure (half-width 1e-42), scale 10^40, own bound, sympy-free exact GSO.
import sys
from fractions import Fraction as Fr
from math import isqrt
lo=Fr('6.457862287591128550130933221016753293460379435');hi=Fr('6.457862287591128550130933221016753293460462844')
sys.path.insert(0,'.')
def dot(u,v): return sum(x*y for x,y in zip(u,v))
def lll(B):   # integral exact LLL, recomputing nothing clever: d_i / lambda_ij form (Cohen 2.6.7)
    n=len(B);d=[1]+[0]*n;lam=[[0]*n for _ in range(n)]
    def gs(k):
        for j in range(k+1):
            u=dot(B[k],B[j])
            for i in range(j): u=(d[i+1]*u-lam[k][i]*lam[j][i])//d[i]
            if j<k: lam[k][j]=u
            else: d[k+1]=u
    def red(k,l):
        if 2*abs(lam[k][l])<=d[l+1]: return
        q=(2*lam[k][l]+d[l+1])//(2*d[l+1])
        B[k]=[x-q*y for x,y in zip(B[k],B[l])]
        lam[k][l]-=q*d[l+1]
        for i in range(l): lam[k][i]-=q*lam[l][i]
    gs(0);k=1;kmax=0
    while k<n:
        if k>kmax: kmax=k;gs(k)
        red(k,k-1)
        if 100*(d[k+1]*d[k-1]+lam[k][k-1]**2)<99*d[k]**2:
            B[k],B[k-1]=B[k-1],B[k]
            for j in range(k-1): lam[k][j],lam[k-1][j]=lam[k-1][j],lam[k][j]
            l=lam[k][k-1];b=(d[k-1]*d[k+1]+l*l)//d[k]
            for i in range(k+1,kmax+1):
                t=lam[i][k];lam[i][k]=(d[k+1]*lam[i][k-1]-l*t)//d[k]
                lam[i][k-1]=(b*t+l*lam[i][k])//d[k+1]
            d[k]=b;k=max(1,k-1)
        else:
            for l in range(k-2,-1,-1): red(k,l)
            k+=1
    return B
def gso(B):
    st=[];L=[]
    for b in B:
        w=[Fr(x) for x in b]
        for s,l in zip(st,L):
            t=dot(b,s)/l; w=[x-t*y for x,y in zip(w,s)]
        st.append(w);L.append(dot(w,w))
    return L
claimed={1:45093288870547297,2:83778218719,3:80618898,4:1734087,5:104066,6:11179,8:940,10:157,12:42}
K=10**39
for name,x0,x1 in (('rho',1/hi,1/lo),('mu',lo,hi)):
    for d in claimed:
        if name=='mu' and d>6: continue
        num=[round(K*x0**i) for i in range(d+1)]
        # rigorous per-coordinate error of num[i] against K x^i over the interval
        err=[max(abs(num[i]-K*x0**i),abs(num[i]-K*x1**i)) for i in range(d+1)]
        B=lll([[int(i==j) for j in range(d+1)]+[num[i]] for i in range(d+1)])
        assert all(dot(r[:-1],num)==r[-1] for r in B)
        L=gso(B); v=Fr(1)
        for t in L: v*=t
        assert v==1+dot(num,num)
        q=min(L)/(d+1+sum(err)**2); h=isqrt((q.numerator-1)//q.denominator)
        print(name,'deg',d,'excluded height',h,'claimed',claimed[d],'implied' if h>=claimed[d] else 'NOT IMPLIED',flush=True)
