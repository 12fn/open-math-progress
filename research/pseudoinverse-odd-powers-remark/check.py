"""Exact check. Solve normal equations on the orthogonal complement of the kernel."""
from fractions import Fraction as Q
from itertools import product, permutations

def tr(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def reduce_rows(A):
    B=[list(map(Q,r)) for r in A]
    piv=[]
    for j in range(len(B[0])):
        k=len(piv)
        h=next((i for i in range(k,len(B)) if B[i][j]),None)
        if h is None:continue
        B[k],B[h]=B[h],B[k]
        B[k]=[v/B[k][j] for v in B[k]]
        for i in range(len(B)):
            if i!=k and B[i][j]:B[i]=[x-B[i][j]*y for x,y in zip(B[i],B[k])]
        piv.append(j)
    return B,piv

def pinv(A):
    R,piv=reduce_rows(A)
    n=len(A)
    G=mul(tr(A),A)
    for j in set(range(n))-set(piv):
        v=eye(n)[j]
        for i,k in enumerate(piv):v[k]=-R[i][j]
        G=[[x+y*z for x,z in zip(row,v)] for row,y in zip(G,v)]
    B,cols=reduce_rows([r+s for r,s in zip(G,tr(A))])
    assert cols==list(range(n))
    X=[r[n:] for r in B]
    U,W=mul(A,X),mul(X,A)
    assert mul(U,A)==A and mul(W,X)==X and tr(U)==U and tr(W)==W
    return X

def operator(n,inputs):
    def mat(v):return [list(v[i::n]) for i in range(n)]
    def column(v):
        terms=[mat(a) for a in (*inputs,v)]
        S=[[0]*n for i in range(n)]
        for p in permutations(range(len(terms))):
            sign=(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
            T=eye(n)
            for x in p:T=mul(T,terms[x])
            S=[[x+sign*y for x,y in zip(r,s)] for r,s in zip(S,T)]
        return sum(tr(S),[])
    return tr([column(v) for v in eye(n*n)])

def masks(n,inputs):
    A=operator(n,inputs)
    X=pinv(A)
    H=X
    out=[]
    for q in range(4):
        out.append([H[i][(i%n)*n+i//n] for i in range(n*n)])
        H=mul(mul(H,X),X)
    if len(inputs)%2:assert not any(sum(out,[]))
    return out
B=list(product(range(2),repeat=4))
bad=off=0
for a in B:
    masks(2,[a])
    for b in B:
        c=masks(2,[a,b])[1]
        bad+=any(c)
        if any(c[1:3]):
            if not off:print('off-diagonal example',a,b,list(map(str,c)))
            off+=1
print('even k=2 binary pairs failing at q=1:',bad,'off diagonal:',off)
assert masks(2,[eye(4)[2],eye(4)[1]])[1][0]==Q(2,9)
for n in (2,3):
    for ids in [(0,1,n),(1,n+1,(n+2)%(n*n)),(0,2,3)]:
        inputs=[eye(n*n)[i] for i in ids]
        masks(n,inputs)
        if n==3 and ids==(0,1,3):assert any(sum(operator(n,inputs),[]))
print('odd checks passed')
