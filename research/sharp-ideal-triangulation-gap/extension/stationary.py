"""Direct certificates on the original triangulations, including the nonorientable one.
A common set of angle variables and an exact row-space test prove volume equality.
No peripheral equations or SnapPy input.
"""
from tables import A,b,example,decode
from itertools import combinations
import numpy as np
from sympy import Matrix,zeros,diag
from flint import ctx,arb,arb_mat,acb,fmpq
ctx.prec=240
pi=arb.pi()
def lob(z):
    return acb(0,2*z).exp().polylog(2).imag/2
v3=3*lob(pi/3)
def constraints(s):
    g=decode(s)
    n=len(g)//4
    X=zeros(2*n,3*n)
    for i in range(n):
        X[i,3*i:3*i+3]=Matrix([[1,1,1]])
    unused={(i,f,h) for i in range(n) for f,h in combinations(range(4),2)}
    row=n
    while unused:
        start=min(unused)
        i,f,h=start
        # f,h are missing vertices. Keep track of both endpoints.
        a,c=base=tuple(sorted(set(range(4))-{f,h}))
        while True:
            unused.remove((i,min(f,h),max(f,h)))
            slot=next(j for j in [1,2,3] if (0 in (a,c))==(j in (a,c)))
            X[row,3*i+slot-1]+=1
            i,p=g[4*i+f]
            f,h,a,c=p[h],p[f],p[a],p[c]
            if (i,f,h)==start:
                assert (a,c)==base
                break
        row+=1
    assert row==2*n
    return X,Matrix([1]*n+[2]*n)
def solve(X,rhs):
    R,piv=X.row_join(rhs).rref()
    assert X.cols not in piv
    const=zeros(X.cols,1)
    for i,j in enumerate(piv): const[j]=R[i,X.cols]
    K=Matrix.hstack(*X.nullspace())
    assert X*const==rhs and (X*K).is_zero_matrix
    return const,K
def double(A): return np.array(A,dtype='float64')
def seed(c,K):
    S=double(K)
    h=double(c).ravel()
    x=np.linalg.lstsq(S,1/3-h,rcond=None)[0]
    for _ in range(12):
        a=np.pi*(h+S@x)
        assert np.min(a)>0
        x-=np.linalg.solve(S.T@((np.pi/np.tan(a))[:,None]*S),S.T@np.log(np.sin(a)))
    return x,h+S@x
def ball(M):
    return arb_mat(M.rows,M.cols,[arb(fmpq(int(t.p),int(t.q))) for t in M])
def mid(M):
    return arb_mat(M.nrows(),M.ncols(),[t.mid() for t in M.entries()])
def certify(c,K,H,num,goal):
    # z=c+K*x, H log(2 sin(pi z))=0
    d=K.cols
    assert H.rows==d and H.cols==K.rows
    print('variables',K.rows,'free',d,'log rank',H.rank())
    x=arb_mat(d,1,[arb(float(t)) for t in seed(c,K)[0]])
    C,S,L=map(ball,(c,K,H))
    def angles(x): return ((C+S*x)*pi).entries()
    def F(x): return L*arb_mat(K.rows,1,[(2*t.sin()).log() for t in angles(x)])
    def J(x):
        B=arb_mat(K.rows,K.rows)
        for i,t in enumerate(angles(x)): B[i,i]=pi*t.cot()
        return L*B*S
    for _ in range(5): x=mid(x-J(x).solve(F(x)))
    Y=mid(J(x).inv())
    assert not Y.det().contains(0)
    rad=arb(2)**-144
    box=x+arb_mat(d,1,[arb(0,rad)]*d)
    z=angles(box)
    assert all(0<t<pi for t in z)
    D=ball(diag(*([1]*d)))-Y*J(box)
    contraction=max(sum(abs(t).abs_upper() for t in row).abs_upper() for row in D.tolist())
    err=max(t.abs_upper() for t in (Y*F(x)).entries())
    print('sup residual',err,'Lipschitz',contraction)
    assert contraction<arb(1)/4 and err<rad/4
    v=sum(u*lob(t) for u,t in zip(num,z,strict=True))
    m=sum(num)//3
    delta=m*v3-v
    assert delta>0 and delta<arb(goal)/10000
    print('V',v.str(36),'deficit',delta.str(36))
    return z
def oriented(s,L):
    # Compatible signs for the labelled tetrahedra determine cyclic order
    # of opposite pairs. Permit one simultaneous change of orientation.
    G=decode(s)
    signs={0:1}
    todo=[0]
    for i in todo:
        for j,p in G[4*i:4*i+4]:
            sign=-signs[i]*(-1)**sum(p[a]>p[b] for a,b in combinations(range(4),2))
            if j not in signs:
                signs[j]=sign
                todo.append(j)
            assert signs[j]==sign
    ret=[]
    for i in range(len(signs)):
        t=L[3*i:3*i+3][::signs[i]]
        ret.append(min(tuple(t[k:]+t[:k]) for k in range(3)))
    assert len(ret)==len(L)//3
    return sorted(ret)
def shared():
    eq=[]
    kernels=[]
    # Guess slot identifications. Exact subsequent checks suffice regardless
    # of the quality of the initial numerical angle fits.
    labels=[]
    for s in A:
        X,r=constraints(s)
        eq.append((X,r))
        c,K=solve(X,r)
        kernels.append(K)
        z=seed(c,K)[1]
        labels.append([round(t,9) for t in z])
    print('distinct slots',list(map(lambda L:len(set(L)),labels)))
    vals=sorted(set(sum(labels,[])))
    print(vals)
    projections=[]
    for sig,l in zip(A,labels):
        P=zeros(len(l),len(vals))
        for i,t in enumerate(l): P[i,vals.index(t)]=1
        projections.append(P)
        types=oriented(sig,[vals.index(t) for t in l])
        if len(projections)==1: first=types
        reverse=sorted((x,z,y) for x,y,z in types)
        assert first==types or first==reverse
        assert sorted(types.count(t) for t in set(types))==[1,1,2,2,2,4,4]
        print('cyclic types',types,'reverse to match first?',types!=first)
    W=Matrix.vstack(*(X*P for (X,r),P in zip(eq,projections)))
    C=Matrix.vstack(*(r for X,r in eq))
    c,K=solve(W,C)
    logs=Matrix.vstack(*(N.T*P for N,P in zip(kernels,projections)))
    H=Matrix.vstack(*logs.rowspace())
    print('common affine rank',W.rank(),'projected log rank',logs.rank())
    assert logs.col_join(H).rank()==H.rows==K.cols
    mult=[labels[0].count(t) for t in vals]
    z=certify(c,K,H,mult,893)
    assert all(a<b for a,b in zip(z,z[1:]))
    for v in z: print((v/pi).str(16),end=' ')
    print()
if __name__=='__main__':
    for s in (b,example):
        print(s)
        c,K=solve(*constraints(s))
        certify(c,K,K.T,[1]*K.rows,869 if s==b else 893)
    shared()
