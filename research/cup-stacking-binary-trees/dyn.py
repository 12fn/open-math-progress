# continuous exploration of the mix dynamics on kind distributions
import random, sys
import numpy as np
def phi(c,vpar,Y,Z):
    """float version of roles: returns receiver vectors a,b or None"""
    E=[j for j in range(4) if (j-vpar)%2==0]; O=[j for j in range(4) if (j-vpar)%2]
    rows=[];rhs=[]
    for j in range(4):
        if j not in (c,c+1): r=[0]*8; r[j]=1; rows.append(r); rhs.append(Y[j])
        if j not in (c+1,c+2): r=[0]*8; r[4+j]=1; rows.append(r); rhs.append(Z[j])
    def eq(mc,kind,rc,kinds):
        r=[0]*8
        for j in kinds: r[(0 if rc==1 else 4)+j]+=1
        if 0<=kind<=3:
            r[(0 if mc==1 else 4)+kind]+=1; rows.append(r); rhs.append(Y[kind] if mc==1 else Z[kind])
        else: rows.append(r); rhs.append(0)
    eq(1,c,1,E); eq(1,c+1,2,E); eq(2,c+1,1,O); eq(2,c+2,2,O)
    A=np.array(rows,float); b=np.array(rhs,float)
    if A.shape[0]!=8: return None
    try: s=np.linalg.solve(A,b)
    except np.linalg.LinAlgError: return None
    if (s<-1e-12).any(): return None
    return s[:4],s[4:]
def out(c,vpar,f,g,tau):
    r=phi(c,vpar,tau*f,(1-tau)*g)
    if r is None: return None
    n=r[0]+r[1]; return n/n.sum()
CASE={0:(0,0),1:(1,1),2:(0,1),3:(1,0)}   # h mod 4 -> (c, v parity)
if __name__=="__main__":
    rng=np.random.default_rng(1)
    for r,(c,vp) in CASE.items():
        ok=0; outs=[]
        for _ in range(20000):
            f=rng.dirichlet([1]*4); g=rng.dirichlet([1]*4); tau=rng.uniform()
            o=out(c,vp,f,g,tau)
            if o is not None: ok+=1; outs.append(o)
        outs=np.array(outs)
        print('case h mod 4 =',r,'c,vpar',c,vp,'feasible frac',ok/20000,'out mean',outs.mean(0).round(3),'min',outs.min(0).round(3),'max',outs.max(0).round(3))
