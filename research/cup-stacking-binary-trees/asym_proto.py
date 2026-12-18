import json, itertools, sys
from fractions import Fraction as Fr
def edges(par,d,m):
    E=[]
    for s in range(m):
        for s2 in range(m):
            i=s+s2-d
            if not 0<=i<=3: continue
            for j in range(4):
                if (j-par-s)%2==0: E.append((s,i,s2,j))
    return E
def matinv(M):
    n=len(M); A=[list(r)+[Fr(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0)
        A[c],A[p]=A[p],A[c]; pv=A[c][c]; A[c]=[x/pv for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [r[n:] for r in A]
def mm(X,Y): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*Y)] for r in X]
def build(par,d,m,xf):
    E=edges(par,d,m); nE=len(E)
    A=[[Fr(0)]*nE for _ in range(4*m)]; B=[[Fr(0)]*nE for _ in range(4)]
    for k,(s,i,s2,j) in enumerate(E):
        A[4*s+i][k]+=1; A[4*s2+j][k]+=1; B[j][k]+=1
    C=A+[B[0]]
    D=[Fr(x).limit_denominator(1024) for x in xf]
    DCt=[[D[k]*C[r][k] for r in range(len(C))] for k in range(nE)]
    CDCt=mm(C,DCt)
    R=mm(DCt,matinv(CDCt))
    return E,A,B,C,R
def analyse(case,eps,V,N,verbose=True):
    par,d,m=case['par'],case['d'],case['m']; th=[Fr(t,case['den']) for t in case['theta']]
    E,A,B,C,R=build(par,d,m,case['x']); nE=len(E)
    CR=mm(C,R); assert all(CR[i][j]==(1 if i==j else 0) for i in range(len(C)) for j in range(len(C)))
    p=Fr(1,4)
    rho=[[[R[e][4*c+j]+R[e][4*m]/8 for j in range(4)] for c in range(m)] for e in range(nE)]
    BR=mm(B,R)
    Dm=[[[BR[j][4*c+q]+BR[j][4*m]/8-Fr(1,8) for q in range(4)] for c in range(m)] for j in range(4)]
    x0=[sum(th[c]*sum(rho[e][c])*p for c in range(m)) for e in range(nE)]
    assert all(v>0 for v in x0),min(x0)
    for j in range(4): assert sum(th[c]*sum(Dm[j][c])*p for c in range(m))==0,(j,)
    assert all(v==0 for c in range(m) for v in Dm[0][c])
    n1=lambda v: sum(abs(z) for z in v)
    E0=[[sum(Dm[j][c])*p for j in (2,3)] for c in range(m)]
    gam=(Fr(7,2)+6*eps)/(V-2); eta=(1+gam)*eps+gam/4
    best=None
    for u in itertools.product((-1,0,1),repeat=m):
        if sum(u)!=0 or not any(u): continue
        for w in itertools.product((-1,0,1),repeat=m):
            if sum(w)!=0 or not any(w) or w<=u: continue
            M0=[[sum(u[c]*E0[c][r] for c in range(m)),sum(w[c]*E0[c][r] for c in range(m))] for r in range(2)]
            det=M0[0][0]*M0[1][1]-M0[0][1]*M0[1][0]
            if det==0: continue
            inv=[[M0[1][1]/det,-M0[0][1]/det],[-M0[1][0]/det,M0[0][0]/det]]
            ninv=max(abs(inv[r][0])+abs(inv[r][1]) for r in range(2))
            dM=max(eta*(sum(abs(u[c])*n1(Dm[j][c]) for c in range(m))+sum(abs(w[c])*n1(Dm[j][c]) for c in range(m))) for j in (2,3))
            if ninv*dM>=1: continue
            mu=ninv/(1-ninv*dM)
            e0=max(eta*sum(th[c]*n1(Dm[j][c]) for c in range(m)) for j in (2,3))
            astar=mu*e0
            zeta=[(abs(u[c])+abs(w[c]))*(astar+Fr(1,2**N)) for c in range(m)]
            if any(th[c]-zeta[c]<=0 for c in range(m)): continue
            worst=None
            for e in range(nE):
                lb=0
                for c in range(m):
                    mid=sum(rho[e][c])*p; rad=eta*n1(rho[e][c])
                    lo=mid-rad
                    lb+= (th[c]-zeta[c])*lo if lo>=0 else (th[c]+zeta[c])*lo
                if worst is None or lb<worst: worst=lb
            kM=max(abs(M0[r][0])+abs(M0[r][1]) for r in range(2))+dM
            d23=Fr(1,2**N)*kM
            Gmin=Fr(2**N)*(1-Fr(3,V))
            dev=(2*2*d23)/(1-4*eta)+Fr(4*nE)/(Gmin*(1-4*eta))
            if best is None or worst>best[0]: best=(worst,u,w,float(mu),float(astar),float(dev),[float(z) for z in zeta])
    if verbose: print('case',(par,d,m),'theta',case['theta'],'edges',nE,'min x0 %.5f'%float(min(x0)),'eta %.5f'%float(eta),'best: posLB %.6f'%float(best[0]),'u',best[1],'w',best[2],'mu %.2f astar %.5f dev %.2e'%best[3:6],flush=True)
    return best
if __name__=="__main__":
    nom=json.load(open('asym_nom_16.json'))
    eps=Fr(sys.argv[1]); V=int(sys.argv[2]); N=int(sys.argv[3])
    for r in '0123': analyse(nom[r],eps,V,N)
