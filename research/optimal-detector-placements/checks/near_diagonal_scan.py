"""Floating-point evidence for Conjecture C of CONJECTURES.md: best partitions as PD->PF at PF=mu/M. numpy."""
import math
def parts(n,m=None):
    if m is None or m>n: m=n
    if n==0: yield (); return
    for a in range(m,0,-1):
        for r in parts(n-a,a): yield (a,)+r
def phi_all(M,mu):
    f=mu/M; vals=sorted({round(a-v*f,12) for v in range(1,M+1) for a in range(v+1) if a-v*f>0}|{0.0})
    # E max = sum (x_{k+1}-x_k) P(max> x_k)
    cdf={v:[sum(math.comb(v,a)*f**a*(1-f)**(v-a) for a in range(v+1) if a-v*f<=x+1e-9) for x in vals] for v in range(1,M+1)}
    import numpy as np
    d=np.diff(np.array(vals)); C={v:np.array(c)[:-1] for v,c in cdf.items()}
    best=(-1,None)
    def rec(n,m,p,t):
        nonlocal best
        if n==0:
            s=float((d*(1-p)).sum())
            if s>best[0]+1e-13: best=(s,t)
            return
        for a in range(min(m,n),0,-1): rec(n-a,a,p*C[a],t+(a,))
    rec(M,M,np.ones(len(d)),()); return best[1]
for mu in (1.0,2.0):
  for M in range(13,27): v=phi_all(M,mu); print(mu,M,v,"ones/M",round(v.count(1)/M,3),"ln2/mu",round(math.log(2)/mu,3),flush=True)
