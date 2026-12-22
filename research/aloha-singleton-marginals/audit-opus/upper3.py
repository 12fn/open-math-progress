"""Test of the N-1 upper bound for N=3, where only the order-3 interaction is varied and all queues interact.
Persistent users; success prob .9 alone, .6 (independent) with two, and with three uniform bits with
parity term eps in {-.9,.9}. Nested-coupled (every proper subvector is independent, thin). Predicted
threshold for user 3 at rates (.3,.3,.) is the saturated mean m_3({1,2}), blind to eps. Vectorised simulation."""
import numpy as np
L=70;a=.3
P=np.zeros((L,L));P[0,0]=1
def sh(P,s,t):
    X=np.zeros_like(P)
    if s: X[0]+=P[0]; X[:-1]+=P[1:]
    else: X=P.copy()
    Y=np.zeros_like(X)
    if t: Y[:,0]+=X[:,0]; Y[:,:-1]+=X[:,1:]
    else: Y=X
    Z=(1-a)*Y; Z[1:]+=a*Y[:-1]; W=(1-a)*Z; W[:,1:]+=a*Z[:,:-1]; return W
one=np.arange(L)>0
def split(P):
    b=np.outer(one,one)*P; s=P-b; return b,s
for _ in range(4000):
    b,s=split(P)
    # both backlogged + user 3: succ .5 each independent (pair marginal); at most one nonempty: .6
    N=sum(.25*sh(b,x,y) for x in(0,1) for y in (0,1))
    # at most one of 1,2 nonempty: use same shift pair (the empty one is unaffected)
    N+=.6*sh(s,1,1)+.4*sh(s,0,0); P=N
n=np.add.outer(one*1,one*1); m3=(P*np.choose(n,[.9,.6,.5])).sum(); print("m_3({1,2}) =",m3,"mass",P.sum())
rng=np.random.default_rng(11);R=4000;Tm=60000
for eps in (-.9,.9):
    for dl in (-.015,.015):
        lam=np.array([.3,.3,m3+dl]);Q=np.zeros((R,3),dtype=np.int32)
        half=None
        for t in range(Tm):
            if t==Tm//2: half=Q[:,2].mean()
            T=Q>0;k=T.sum(1);u=rng.random((R,3));pr=np.array([0,.9,.6,.5])[k]
            B=u<pr[:,None]
            f=k==3; # parity: P(prod of signs=+1)=(1+eps)/2, given two uniform bits
            plus=rng.random(R)<(1+eps)/2; b3=(B[:,0]==B[:,1])==plus
            B[:,2]=np.where(f,b3,B[:,2])
            Q-= (B&T); Q+= rng.random((R,3))<lam
        print(f"eps={eps:+} lambda3-m3={dl:+}: mean Q3 at T/2 {half:.1f}, at T {Q[:,2].mean():.1f} (dl*T={dl*Tm:.0f}); mean Q1,Q2 {Q[:,0].mean():.2f},{Q[:,1].mean():.2f}",flush=True)
