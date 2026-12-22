"""NUMERICAL (double precision) test of CONJECTURES.md: G(s,S) = least cost over ALL emergency maps i->y(i)>=i for the regular
pair (s,S), claimed instance, by policy improvement. usage: patterns.py Smax L"""
import numpy as np, sys
def G(p,s,S,L):
    lam,mu,nu,h,b,Ko,Ke,co,ce=p; n=L+1; lev=np.arange(n); em=lev.copy(); I=lev; J=I[s+1:]
    for it in range(80):
        A=np.zeros((2*n+1,2*n+1)); c=np.zeros(2*n+1)
        A[I[1:],I[1:]]-=lam; A[I[1:],I[:-1]]+=lam; c[:n]=h*lev; c[0]+=lam*b
        A[I,I]-=nu; R=np.where(I<=s,S,I); np.add.at(A,(I,n+R),nu); c[:n]+=np.where(I<=s,nu*(Ko+co*(S-I)),0)
        A[n+I[:s+1],n+I[:s+1]]=1                       # unused rows
        A[n+J,n+J]-=lam+mu; np.add.at(A,(n+J,n+np.where(J==s+1,S,J-1)),lam); np.add.at(A,(n+J,em[J]),mu)
        c[n+J]=h*J+np.where(J==s+1,lam*(Ko+co*(S-s)),0)+mu*np.where(em[J]>J,Ke+ce*(em[J]-J),0)
        A[I,2*n]=-1; A[n+J,2*n]=-1; A[2*n,n+S]=1
        x=np.linalg.solve(A,-c); F=x[:n]; new=em.copy()
        for i in J:
            v=F[i:]+np.where(lev[i:]>i,Ke+ce*(lev[i:]-i),0); m=int(v.argmin())
            if v[m]<v[em[i]-i]-1e-9: new[i]=i+m
        if (new==em).all(): break
        em=new
    o=[i for i in range(s+1,n) if em[i]>i]
    thr=(not o) or (o==list(range(s+1,max(o)+1)) and len(set(em[o]))==1 and em[o[0]]>=max(o))
    return x[2*n],(max(o),int(em[o[0]])) if o else None,thr
if __name__=='__main__':
    M,L=int(sys.argv[1]),int(sys.argv[2]); p=(1,.1,.1,1,50,4,29,1,8); bad=[]; nt=[]; mn=9e9; pats={}
    for S in range(1,M+1):
        g=[G(p,s,S,L) for s in range(S)]
        for s,x in enumerate(g):
            pats.setdefault(x[1],[]).append((s,S))
            if not x[2]: nt.append((s,S))
        for s in range(S-1):
            d=g[s+1][0]-g[s][0]; mn=min(mn,d)
            if d<=1e-9: bad.append((s,S,g[s][0],g[s+1][0]))
    print('pairs',M*(M+1)//2,'non-increasing cases:',len(bad),bad[:6],'least increase',mn); print('non-threshold inner optima:',len(nt),nt[:6])
    print({k:len(v) for k,v in pats.items()})
