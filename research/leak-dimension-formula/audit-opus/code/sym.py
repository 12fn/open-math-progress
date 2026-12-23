"""Symbolic (over Q(rates)) ranks for the counterexamples marked exact in CONJECTURES.md, plus exact integer-point ranks for the submodularity one."""
import sympy as sp, sys
s=sp.Symbol('s')
def up(E,o):
    S={o}
    while True:
        T=S|{j for j,i in E if i in S}
        if T==S: return S
        S=T
def J(E,In,Out,L,n):
    e=sp.symbols('e0:%d'%len(E)); l=sp.symbols('l0:%d'%len(L)); A=sp.zeros(n)
    for x,(j,i) in zip(e,E): A[i,j]+=x; A[j,j]-=x
    for x,v in zip(l,L): A[v,v]-=x
    c=[]
    for o in Out:
        H=sorted(up(E,o)); M=s*sp.eye(len(H))-A.extract(H,H); c+=sp.Poly(M.det(method='berkowitz'),s).all_coeffs()
        for i in In:
            if i in H:
                m=M.copy(); m.row_del(H.index(i)); m.col_del(H.index(o)); c+=sp.Poly(m.det(method='berkowitz') if m.rows else 1,s).all_coeffs()
    v=list(e)+list(l); return sp.Matrix([[sp.expand(sp.diff(f,x)) for x in v] for f in c]),v,l
def r(M):
    from sympy.polys.matrices import DomainMatrix
    return DomainMatrix.from_Matrix(M).to_field().rank()
A=[(0,1),(1,2)]
print('row1 d({0}) =',r(J(A,(1,),(0,2),(0,),3)[0]),' d(V) =',r(J(A,(1,),(0,2),(0,1,2),3)[0]),'(claimed 2, 4)')
B=[(0,1),(0,2),(1,0),(1,2),(2,0)]
for L,c in (((),4),((2,),6)): print('row2 d',L,'=',r(J(B,(0,2),(0,),L,3)[0]),'claimed',c)
M,v,l=J(B,(0,2),(0,),(2,),3); print('row3 at no-leak point =',r(M.subs(l[0],0)),'claimed 5')
C=[(0,1),(0,2),(1,0)]
print('row5 d({2}) =',r(J(C,(1,),(2,),(2,),3)[0]),'d(V) =',r(J(C,(1,),(2,),(0,1,2),3)[0]),'(claimed 3, 4)')
print('row6 d({1}) =',r(J([(0,1)],(0,),(1,),(1,),2)[0]),'d(V) =',r(J([(0,1)],(0,),(1,),(0,1),2)[0]),'(claimed 2, 3)')
src=open('ref_exact.py').read().split("if mode=='all'")[0]; sys.argv=['x','1','0','77']; exec(src)
E6=[(1,4),(5,1),(5,3),(1,2),(4,0),(2,5),(3,2),(1,3),(2,3),(3,4),(0,3),(2,0),(0,2),(0,1),(5,2)]
print('row4 exact ranks at 3 integer points:',{L:[dim(list(range(6)),E6,(0,2,4),(2,5),L) for _ in range(3)] for L in ((2,),(2,4),(2,5),(2,4,5),tuple(range(6)))})
