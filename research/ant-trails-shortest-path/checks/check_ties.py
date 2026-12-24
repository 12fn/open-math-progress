"""Theorem R from the definition: random networks without directed cycles in which all s-d paths tie (losses anywhere). First derivatives by exact
rational dual numbers sent through the model rule. Checks (i) the fixed point, (ii) the energy identity (R.2) exactly, (iii) multiplicity and spectrum (floating point).
usage: check_ties.py NUMBER [SEED]"""
import sys, random
if not __debug__: sys.exit("run without -O")
from fractions import Fraction as Fr
import numpy as np
rnd=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
def rf(a=1,b=9): return Fr(rnd.randint(a,b),rnd.randint(a,b))
class Du:                                        # value + derivative
    def __init__(s,a,b=Fr(0)): s.a,s.b=a,b
    def __add__(s,o): return Du(s.a+o.a,s.b+o.b)
    def __mul__(s,o): return Du(s.a*o.a,s.a*o.b+s.b*o.a)
    def __truediv__(s,o): return Du(s.a/o.a,(s.b*o.a-s.a*o.b)/(o.a*o.a))
def make():
    k=rnd.randint(2,5); M=[Fr(1)]; 
    for i in range(1,k): M.append(M[-1]*rnd.choice([Fr(1),Fr(rnd.randint(1,9),10)]))
    mu=M[-1]*rnd.choice([Fr(1),Fr(rnd.randint(1,9),10)]); M.append(mu); n=k+1; E=[]; mv=[None]*n; mv[0]=mv[k]=Fr(1)
    # junction v gets loss mv[v]; direct edges allowed only if M[u]*mv[v]==M[v]
    for v in range(1,k): mv[v]=rnd.choice([Fr(1),M[v]/M[v-1]])
    prs=[(i,i+1) for i in range(k)]+[tuple(sorted(rnd.sample(range(k+1),2))) for _ in range(rnd.randint(1,5))]
    for (u,v) in prs:
        need=M[v]/(M[u]*mv[v])
        if need>1: return None
        if need==1 and (u,v) not in E and rnd.random()<.6: E.append((u,v)); continue
        L=rnd.randint(2,4); x=u; ms=[]; 
        for i in range(L-2): ms.append(rnd.choice([Fr(1),need])); need/=ms[-1]
        ms.append(need); rnd.shuffle(ms); cur=M[u]
        for q in ms: E.append((x,n)); x=n; n+=1; mv.append(q); cur*=q; M.append(cur)
        E.append((x,v)); assert cur*mv[v]==M[v]
    return E,n,mv,M,mu,k
def step(E,n,m,f,b,s,d,e,p,F,B):
    z0=Du(Fr(0)); F=list(F);B=list(B);F[s]=Du(f);B[d]=Du(b);o=[z0]*n;i=[z0]*n
    for (u,v),q in zip(E,p): o[u]=o[u]+q;i[v]=i[v]+q
    F2=[z0]*n;B2=[z0]*n;p2=[]
    for (u,v),q in zip(E,p):
        y=F[u]*q/o[u];z=B[v]*q/i[v];F2[v]=F2[v]+Du(m[v])*y;B2[u]=B2[u]+Du(m[u])*z;p2.append(Du(1-e)*q+Du(e)*(y+z))
    return p2,F2,B2,F,B,o,i
def one():
    r=None
    while r is None: r=make()
    E,n,m,M,mu,d=r; s=0; f,b=rf(),rf(); e=Fr(rnd.randint(1,100),100); K=len(E)
    # random positive unit-type flow pi: sum of random weights over random s-d walks until every edge is used
    pi=[Fr(0)]*K; out={};inn={}
    for j,(u,v) in enumerate(E): out.setdefault(u,[]).append(j);inn.setdefault(v,[]).append(j)
    for j in range(K):
        w=rf();pi[j]+=w;x=E[j][0]
        while x!=s: q=rnd.choice(inn[x]);pi[q]+=w;x=E[q][0]
        x=E[j][1]
        while x!=d: q=rnd.choice(out[x]);pi[q]+=w;x=E[q][1]
    tot=sum(pi[j] for j in out[s]); pi=[q*f/tot for q in pi]                       # value f: pi_e = y_e/M_u
    Nv=[sum(pi[j] for j in inn.get(v,out.get(v))) for v in range(n)]; Nv[s]=f
    p=[pi[j]*(M[E[j][0]]+(b/f)*mu/M[E[j][0]]) for j in range(K)]; F=[Nv[v]*M[v] for v in range(n)]; B=[(b/f)*Nv[v]*mu*m[v]/M[v] for v in range(n)]
    c=[M[u]/(M[u]+(b/f)*mu/M[u]) for u,v in E]
    x=[Fr(rnd.randint(-9,9),rnd.randint(1,5)) for _ in E]; S=[Fr(rnd.randint(-9,9),3) for _ in range(n)]; T=[Fr(rnd.randint(-9,9),3) for _ in range(n)]; S[s]=Fr(0);T[d]=Fr(0);S[d]=T[s]=Fr(0)
    P=[Du(a,a*q) for a,q in zip(p,x)]; FF=[Du(a,a*q) for a,q in zip(F,S)]; BB=[Du(a,a*q) for a,q in zip(B,T)]
    p2,F2,B2,F0,B0,o,i=step(E,n,m,f,b,s,d,e,P,FF,BB)
    I=[v for v in range(n) if v not in(s,d)]
    assert all(a.a==q for a,q in zip(p2,p)) and all(F2[v].a==F[v] and B2[v].a==B[v] for v in I)
    # perturbations after the step, arrivals at d and s included
    x2=[a.b/a.a for a in p2]; S2=[F2[v].b/F2[v].a if v!=s else Fr(0) for v in range(n)]; T2=[B2[v].b/B2[v].a if v!=d else Fr(0) for v in range(n)]
    psi=[None if v==d else (F0[v]/o[v]).b/(F0[v]/o[v]).a for v in range(n)]; chi=[None if v==s else (B0[v]/i[v]).b/(B0[v]/i[v]).a for v in range(n)]
    avin=lambda g,v: sum(pi[j]*g(j) for j in inn[v])/Nv[v]; avout=lambda g,u: sum(pi[j]*g(j) for j in out[u])/Nv[u]
    def V(x,S,T): return sum(Nv[v]*(S[v]**2+T[v]**2) for v in I)+sum(pi[j]*((x[j]-avin(lambda q:x[q],E[j][1]))**2/c[j]+(x[j]-avout(lambda q:x[q],E[j][0]))**2/(1-c[j])) for j in range(K))/e
    dis=sum(pi[j]*((1-e*c[j])*(psi[E[j][0]]-avin(lambda q:psi[E[q][0]],E[j][1]))**2+(1-e*(1-c[j]))*(chi[E[j][1]]-avout(lambda q:chi[E[q][1]],E[j][0]))**2) for j in range(K))
    lhs=V(x2,S2,T2)-V(x,S,T); assert lhs==-dis-Nv[d]*S2[d]**2-Nv[s]*T2[s]**2, (lhs,dis)
    # spectrum: Jacobian columns by the same dual step
    if K+2*len(I)<=45:
        cols=[]
        for j in range(K+2*len(I)):
            X=[Fr(0)]*K;Y=[Fr(0)]*n;Z=[Fr(0)]*n
            if j<K: X[j]=Fr(1)
            elif j<K+len(I): Y[I[j-K]]=Fr(1)
            else: Z[I[j-K-len(I)]]=Fr(1)
            a,b2,c2,*_=step(E,n,m,f,b,s,d,e,[Du(q,q*t) for q,t in zip(p,X)],[Du(q,q*t) for q,t in zip(F,Y)],[Du(q,q*t) for q,t in zip(B,Z)])
            cols.append([float(q.b/q.a) for q in a]+[float(b2[v].b/b2[v].a) for v in I]+[float(c2[v].b/c2[v].a) for v in I])
        J=np.array(cols).T; w=np.linalg.eigvals(J); dim=K-n+1; assert (abs(w-1)<1e-6).sum()==dim,(sorted(abs(w-1))[:dim+2],dim)
        assert np.linalg.matrix_rank(J-np.eye(len(J)),1e-9)==len(J)-dim
        o=w[abs(w-1)>=1e-6]; return max(abs(o)) if len(o) else 0
    return 0
N=int(sys.argv[1]); r=[one() for _ in range(N)]; assert max(r)<1; print(N,"random tied states: identity (R.2) exact in all; largest other eigenvalue has modulus %.6f"%max(r)); print("ALL OK")
