import random, sympy as sp, itertools
from fractions import Fraction as F
random.seed(4)
def reach(E,tg):
    S=set(tg)
    while True:
        N={j for j,i in E if i in S}-S
        if not N: return S
        S|=N
s=sp.symbols('s')
def coeffs(A,E,In,Out):
    r=[]
    for j in Out:
        H=sorted(reach(E,[j])); M=s*sp.eye(len(H))-A.extract(H,H)
        r.append(sp.Poly(M.det(method='berkowitz'),s).all_coeffs())
        for i in In:
            if i in H:
                N=M.copy(); N.row_del(H.index(i)); N.col_del(H.index(j))
                r.append(sp.Poly(N.det(method='berkowitz') if N.rows else 1,s).all_coeffs())
    return r
def mk(n,E,leak):
    A=sp.zeros(n,n); q=lambda: sp.Rational(random.randint(1,9),random.randint(1,9))
    for j,i in E: A[i,j]=q()
    for v in range(n): A[v,v]=-(q() if v in leak else 0)-sum(A[i,v] for i in range(n) if i!=v)
    return A
leaks=lambda A:[-sum(A[:,v]) for v in range(A.rows)]
cnt=bad=withC=0
for _ in range(250):
    n=random.randint(2,5); P=[(a,b) for a in range(n) for b in range(n) if a!=b]
    E=random.sample(P,random.randint(1,min(len(P),n+3)))
    In=random.sample(range(n),random.choice([1,1,2])); Out=random.sample(range(n),random.choice([1,1,2])); T=set(In)|set(Out)
    L=T|{v for v in range(n) if random.random()<.25}
    C=[v for v in range(n) if v not in reach(E,L)]; R=[v for v in range(n) if v not in L and v not in C]; K=[v for v in range(n) if v not in R]
    withC+=bool(C); cnt+=1
    A=mk(n,E,range(n)); d=sp.ones(1,n)
    if R:
        b=sp.Matrix(1,len(R),lambda _,c:sum(A[k,R[c]] for k in K)); x=-b*A.extract(R,R).inv()
        for a,r in enumerate(R): d[r]=x[a]
    B=sp.diag(*d)*A*sp.diag(*d).inv()
    for v in C: B[v,v]=-sum(B[i,v] for i in range(n) if i!=v)
    lk=leaks(B); ok=all(0<x<=1 for x in d) and all((lk[v]>0) if v in L else lk[v]==0 for v in range(n)) and coeffs(A,E,In,Out)==coeffs(B,E,In,Out)
    # converse
    B=mk(n,E,L); B2=B.copy()
    for v in C: B2[v,v]-=1
    e=sp.ones(1,n); eps=sp.Rational(1,2)
    while True:
        if R:
            b=sp.Matrix(1,len(R),lambda _,c:sum(B2[k,R[c]] for k in K)); y=-(b+eps*sp.ones(1,len(R)))*B2.extract(R,R).inv()
            for a,r in enumerate(R): e[r]=y[a]
        A2=sp.diag(*e)*B2*sp.diag(*e).inv()
        if all(x>0 for x in leaks(A2)): break
        eps/=4
    ok=ok and all(x>0 for x in e) and coeffs(A2,E,In,Out)==coeffs(B,E,In,Out)
    if not ok: bad+=1; print('BAD',E,In,Out,L)
print('Theorem A part 2, exact, both directions:',cnt,'models,',withC,'with C nonempty, failures',bad)
def H(n,E,T,L):
    W=[v for v in range(n) if v not in L]; st=lambda v:-1 if v in T else v
    return all(len({st(v) for v in X}|{st(i) for j,i in E if j in X})>len(X) for r in range(1,len(W)+1) for X in itertools.combinations(W,r))
def dim(n,E,In,Out,L):
    a={e:sp.Symbol(f'a{e[1]+1}{e[0]+1}') for e in E}; l={v:sp.Symbol(f'l{v+1}') for v in L}
    A=sp.zeros(n,n)
    for (j,i),x in a.items(): A[i,j]=x
    for v in range(n): A[v,v]=-l.get(v,0)-sum(A[i,v] for i in range(n) if i!=v)
    cs=[c for r in coeffs(A,E,In,Out) for c in r if sp.sympify(c).free_symbols]; X=list(a.values())+list(l.values())
    pt={x:random.randint(1,10**6) for x in X}
    return sp.Matrix(cs).jacobian(X).subs(pt).rank()
z=lambda E:[(a-1,b-1) for a,b in E]
import re
for name,E,In,Out in [('Ex 3.21 first',z([(1,2),(1,3),(3,1),(1,4),(4,1)]),None,None),('Ex 3.21 second',z([(1,2),(3,1),(4,1),(1,3),(2,4)]),None,None)]:
  for In,Out in (([0],[1]),([1],[0])):
    print(name,'In',In[0]+1,'Out',Out[0]+1,'full dim',dim(4,E,In,Out,range(4)),{(a+1,b+1):(dim(4,E,In,Out,(a,b)),H(4,E,{0,1},(a,b))) for a,b in itertools.combinations(range(4),2)})
E=z([(1,2),(3,2)]); print('Ex 5.3 unreduced dim',dim(3,E,[0],[1],range(3)),'max',2+2)
print('E empty, In 1 Out 2: dims',dim(2,[],[0],[1],[0,1]),dim(2,[],[0],[1],[1]),'max 2, H',H(2,[],{0,1},(1,)))
E=z([(1,2),(2,1)]); print('stated example dims',dim(2,E,[1],[0],[0,1]),dim(2,E,[1],[0],[0]),'max 4, H',H(2,E,{0,1},(0,)))
a11,a22,a33,a21,a23=sp.symbols('a11 a22 a33 a21 a23')
red=[a11+a22,a11*a22,a21]; print('Ex 5.3 after cancelling (s-a33): dim',sp.Matrix(red).jacobian([a11,a22,a33,a21,a23]).rank())
