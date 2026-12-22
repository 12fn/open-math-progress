"""Literal enumeration of one generation of the section 2.1 model. No partitions, no shared code with check.py.
W[draw] = number of successful one-locus inheritance words; A = E[(W/2^m)^L]. Also a fully literal version
that enumerates every inheritance pattern at every locus, used at the smallest sizes to test the conditional independence step."""
import numpy as np
from fractions import Fraction as Fr
from itertools import product
def match(a,p):
    if p==1: return a[0]==a[1]
    return ((a[0]==a[2])&(a[1]==a[3]))|((a[0]==a[3])&(a[1]==a[2]))
def A(mode,p,N,L):
    m=2*p; D=2*N; n,s=(D,2*m) if mode=='U' else (N,m)
    tot=0; idx=np.arange(n**s,dtype=np.int64)
    for ch in np.array_split(idx,max(1,len(idx)//2000000)):
        dig=[(ch//n**i)%n for i in range(s)]
        c=np.zeros(len(ch),dtype=np.int64)
        for w in product((0,1),repeat=m):
            lab=[dig[2*i+w[i]] if mode=='U' else 2*dig[i]+w[i] for i in range(m)]
            c+=match(lab,p)
        for v,k in zip(*np.unique(c,return_counts=True)): tot+=int(k)*int(v)**L
    return Fr(tot,n**s*2**(m*L))
def literal(mode,p,N,L):
    m=2*p; D=2*N; n,s=(D,2*m) if mode=='U' else (N,m); good=0
    for d in product(range(n),repeat=s):
        for W in product((0,1),repeat=m*L):
            good+=all(match([d[2*i+W[l*m+i]] if mode=='U' else 2*d[i]+W[l*m+i] for i in range(m)],p) for l in range(L))
    return Fr(good,n**s*2**(m*L))
def ff(d,k):
    r=1
    for i in range(k): r*=d-i
    return r
ROWS={('U',1):{1:{4:1},2:{2:6},3:{1:4}},('U',2):{1:{16:1},2:{4:24,6:40,8:48,16:2},3:{1:16,2:192,3:128,4:376,8:24},4:{1:256,2:656,4:88},5:{1:272,2:96},6:{1:32}},
 ('M',1):{1:{2:1}},('M',2):{1:{6:1},2:{4:2}}}   # typed in from the table in proof.md
def eq2(mode,p,N,L):
    m=2*p; d,s=(2*N,2*m) if mode=='U' else (N,m)
    return Fr(sum(v*ff(d,k)*c**L for k,r in ROWS[mode,p].items() for c,v in r.items()),d**s*2**(m*L))
if __name__=='__main__':
    for a in [('U',1,1,2),('U',1,2,2),('M',1,2,2),('U',1,2,3),('M',1,3,3),('M',2,2,2),('M',2,3,2)]:
        assert literal(*a)==A(*a)==eq2(*a); print('literal ok',a)
    for p,Ns in ((1,range(1,8)),(2,range(2,5))):
        for N in Ns:
            D=2*N; out=[]
            for L in range(1,9):
                u,m=A('U',p,N,L),A('M',p,N,L)
                assert u==eq2('U',p,N,L) and m==eq2('M',p,N,L)
                out.append(m/u)
            f=Fr(2*D,D+3) if p==1 else Fr(2*D**3*(4*D+1),2*D**4+11*D**3+28*D**2-30*D+5)
            assert out[0]==1 and out[1]==f and all(out[L-1]<2**(p*(L-1)) for L in range(2,9))
            print('p',p,'N',N,'L=2,3:',out[1],out[2],' floats L=1..8',[round(float(x),4) for x in out])
    # length shape, population monotonicity
    F=lambda p,N,L: eq2('M',p,N,L)/eq2('U',p,N,L)
    for p in (1,2):
        for N in range(p,40):
            s=[F(p,N,L) for L in range(1,40)]; d=[b-a for a,b in zip(s,s[1:])]
            sg=[(x>0)-(x<0) for x in d]; assert sg==sorted(sg,reverse=True) and sg.count(0)<=1
            assert all(F(p,N+1,L)>F(p,N,L) for L in range(2,16))
    print('shape and N-monotonicity ok N<40; genotype N=2:',[round(float(F(2,2,L)),3) for L in range(1,8)])
    for t in range(1,12):
        W=[F(2,N,t+1)/F(1,N,t+1)**2 for N in range(2,30)]; assert all(a>b>1 for a,b in zip(W,W[1:]))
    for N in range(2,30):
        W=[F(2,N,t+1)/F(1,N,t+1)**2 for t in range(0,25)]; assert W[0]==1 and all(a<b for a,b in zip(W,W[1:]))
    print('section 8 pattern ok on grid')
    N=10000
    print('N=10000 haplotype limits, slide 33 comparison:')
    slide={2:1.995,3:3.992,4:7.977,5:15.929,6:31.768,7:63.210,8:125.190,9:245.708}
    for L in range(2,10):
        z=2**(L-1); D=2*N; assert F(1,N,L)==Fr(z)/(1+Fr(3*(z-1),D)+Fr((z-1)*(z-2),D*D))
        print(L,'limit',round(float(F(1,N,L)),4),'first order',round(z-3*z*(z-1)/D,4),'slide at u=0.1',slide[L])
    for L in (2,3,5): print('N*(2^(L-1)-F)',L,[round(float(N*(2**(L-1)-F(1,N,L))),4) for N in (10,100,10**4,10**6)],'-> 3z(z-1)/2 =',1.5*2**(L-1)*(2**(L-1)-1))
