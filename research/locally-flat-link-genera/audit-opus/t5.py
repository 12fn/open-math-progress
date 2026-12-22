"""Fully independent proof data for the 9 + 4: braid Seifert matrix -> own S-reduction -> own block search."""
from t3 import *
def pair(V,x,y):return sum(a*b*v for a,row in zip(x,V) for b,v in zip(y,row) if a and b and v)
def xgcd_vec(c):
    """integer u with u.c = gcd, and basis of kernel lattice, by unimodular ops"""
    n=len(c);U=[[int(i==j) for j in range(n)] for i in range(n)];c=list(c)
    while sum(1 for x in c if x)>1:
        i=min((i for i in range(n) if c[i]),key=lambda i:abs(c[i]))
        for j in range(n):
            if j!=i and c[j]:
                q=c[j]//c[i];c[j]-=q*c[i];U[j]=[a-q*b for a,b in zip(U[j],U[i])]
    i=next((i for i in range(n) if c[i]),None)
    return (0,None,U) if i is None else (c[i],U[i],[U[j] for j in range(n) if j!=i])
def kernel(M):  # integer left kernel of M (rows x with xM=0), saturated
    n=len(M);U=[[int(i==j) for j in range(n)] for i in range(n)]
    for col in range(len(M[0])):
        c=[sum(u[i]*M[i][col] for i in range(n)) for u in U]
        g,u,K=xgcd_vec(c);
        # K expressed in terms of current U
        U=[[sum(k[a]*U[a][i] for a in range(len(U))) for i in range(n)] for k in K]
        if not U:return []
    return U
def size_red(V,B):
    """greedy shorten basis B using entries of form"""
    return B
def reduce1(V):
    n=len(V);T=[list(r) for r in zip(*V)]
    for M,left in((V,True),(T,False)):
        K=kernel(M)                      # x with V(x,-)=0  (or V(-,x)=0)
        for x in K:
            c=[pair(V,e,x) if left else pair(V,x,e) for e in [[int(i==j) for j in range(n)] for i in range(n)]]
            g,u,Kc=xgcd_vec(c)
            if abs(g)!=1:continue
            # W = {z: pairing with x zero}/x ; x in W since V(x,x)=0
            # express x in basis Kc -> quotient
            import sympy
            sol=sympy.Matrix(Kc).T.gauss_jordan_solve(sympy.Matrix(x))[0]
            co=[int(v) for v in sol]
            gg,uu,Kq=xgcd_vec(co)
            assert abs(gg)==1
            # quotient basis: need complement of co vector in Z^{n-1}: complete co to unimodular
            m=len(co);comp=complement(co)
            Q_=[[sum(k[a]*Kc[a][i] for a in range(m)) for i in range(n)] for k in comp]
            return [[pair(V,p,q) for q in Q_] for p in Q_]
    return None
def complement(co):
    """vectors completing primitive co to a Z-basis: track inverse of ops"""
    n=len(co);c=list(co);I=[[int(i==j) for j in range(n)] for i in range(n)]  # I = inverse-transpose tracking: co = sum c_i I_i
    while sum(1 for x in c if x)>1:
        i=min((i for i in range(n) if c[i]),key=lambda i:abs(c[i]))
        for j in range(n):
            if j!=i and c[j]:
                q=c[j]//c[i];c[j]-=q*c[i];I[i]=[a+q*b for a,b in zip(I[i],I[j])]
    i=next(i for i in range(n) if c[i])
    return [I[j] for j in range(n) if j!=i]
def shorten(V):
    n=len(V);ch=True
    w=lambda V:sum(abs(x) for r in V for x in r)
    while ch:
        ch=False
        for i in range(n):
            for j in range(n):
                if i==j:continue
                for e in(1,-1):
                    U=[r[:] for r in V]
                    U[i]=[a+e*b for a,b in zip(U[i],U[j])]
                    for r in U:r[i]+=e*r[j]
                    if w(U)<w(V):V=U;ch=True
    return V
def search(V,H=3):
    """full-rank Alexander-trivial kernel of a covector, all |entries|<=H"""
    n=len(V)
    for h in range(1,H+1):
        for w in itertools.product(range(-h,h+1),repeat=n):
            if max(map(abs,w))!=h:continue
            f=next(x for x in w if x)
            if f<0:continue
            gg=0
            for x in w:gg=gcd(gg,x)
            if gg!=1:continue
            K=xgcd_vec(w)[2]
            A=[[pair(V,x,y) for y in K] for x in K]
            if moddet([r[:] for r in A],10007)!=0:continue
            if poly_ok(A,(n-1)//2):return w,K,A
    return None
if __name__=='__main__':
    nine=['L10n14{1}','L11n15{0}','L11n15{1}','L11n30{0}','L11n30{1}','L11n39{0}','L11n112{0}','L11n113{1}','L11n139{1}']
    for nme in nine:
        r=R[nme];nb,w=J(r['braid_notation']);V=braidV(nb,w);p=PD(r);sz=[len(V)]
        V=shorten(V)
        while True:
            U=reduce1(V)
            if U is None:break
            V=shorten(U);sz.append(len(V))
        assert same_alex(p.alex,lambda t:valex(V,t));i=inertia(sym(V))
        print(nme,'comps',r['components'],'lk',r['linking_matrix'],'sizes',sz,'sig',i,'LI',r['signature'],r['determinant'],'detV',bdet(V),flush=True)
        f=search(V)
        print('   block:',f and (f[0],f[2]),flush=True)
    for nme in ['L9a20{1}','L9a30{1}','L10a63{1}','L11a2{0}']:
        r=R[nme];nb,w=J(r['braid_notation']);V=braidV(nb,w);H=sym(V);g=(len(V)-1)//2;i=inertia(H)
        o,_=lower_annulus(H,g,i[0]-i[1]);print(nme,'braid g',g,i,'D',abs(bdet(H)),'arf',PD(r).fuse_arf() if all(sum(x)%2==0 for x in PD(r).lk) else 'improper',o[:3])
        # brute force linking form comparison at p: values of lambda on Sylow-p of coker H vs that of [sD]
        D=abs(bdet(H));s=i[0]-i[1]
        for p in primes(D):
            if p==2:continue
            e=val(D,p);HH=[[Q(x) for x in rr] for rr in H];import sympy
            Hi=sympy.Matrix(H).inv();m=D//p**e
            S=set()
            for z in itertools.product(range(p),repeat=len(H)) if p**len(H)<3e4 else [tuple(int(a==b)*c for a in range(len(H))) for b in range(len(H)) for c in range(1,p)]:
                v=[m*x for x in z];q=sum(v[a]*v[b]*Hi[a,b] for a in range(len(H)) for b in range(len(H)));S.add(q%1)
            T={sympy.Rational(s*m*m*x*x,D)%1 for x in range(p**e)}
            print('    p',p,'e',e,'link form values H',sorted(S)[:6],'annulus',sorted(T)[:6],'compatible',S<=T)
    # double rows with braid forms
    for nme in ['L11a412{0,0}','L11a412{1,1}']:
        r=R[nme];nb,w=J(r['braid_notation']);V=braidV(nb,w)
        for V in (V,C[nme]['V']):
            H=sym(V);n=len(H);g=(n-2)//2;D=bdet(H)
            import numpy as np
            rk=n-sum(1 for _ in kernel_mod(H,3)) if False else None
            m2=all(minor(H,a,b)%3==0 for a in range(n) for b in range(n))
            mm=set()
            for I in itertools.combinations(range(n),2):
                x=bdet([[H[a][b] for b in range(n) if b not in I] for a in range(n) if a not in I])
                if x%3:mm.add((-1)**g*x%3)
            print(nme,'g',g,'det',D,'corank>=2',m2,'(-1)^g unit minors mod3',mm,'(-1)^g D/9 mod 3',(-1)**g*(D//9)%3)
