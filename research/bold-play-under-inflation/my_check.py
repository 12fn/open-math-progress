# independent: exact forward tree of alive states, bold = min(f,(1+a-f)/r)
from fractions import Fraction as F
from collections import defaultdict
def run(f,r,a,w,N,first=None):
    st={f:F(1)}; won=F(0); out=[]
    for k in range(N):
        n=defaultdict(F)
        for x,p in st.items():
            s=min(x,(1+a-x)/r)
            if k==0 and first is not None: s=first
            assert 0<=s<=x
            for y,q in(((x+r*s)/(1+a),w),((x-s)/(1+a),1-w)):
                if y>=1: won+=p*q
                elif y>0: n[y]+=p*q
        st=n; out.append((won,won+sum(st.values())))
    return out
for f,r,a,w,s in[(F(199,300),F(3,4),F(1,6),F(57,100),F(1,2)),(F(1234971593784,1885747578125),F(7,10),F(7,50),F(587,1000),F(1173402364743,3771495156250))]:
    assert 0<a<r<1 and F(1,2)<w<=1/(1+r)
    A=run(f,r,a,w,15,s);B=run(f,r,a,w,15)
    print([float(x[0]) for x in A][6:15:4],'bold upper',float(B[14][1]),'lower',float(B[14][0]),'gap',float(max(x[0] for x in A)-B[14][1]))
