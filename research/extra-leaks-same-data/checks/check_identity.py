"""Exact rational test of Theorem A: for random rational A with a leak everywhere, build d, set B = D A D^-1, check that
B keeps the pattern, has zero column sums off L, and gives exactly the same input-output coefficients.  Part 2: positive version both ways.
No assumption on G: vertices that cannot reach L are handled as in the proof.  Usage: check_identity.py SEED TRIALS"""
import sys, random
from flint import fmpq, fmpq_mat, fmpq_poly
rnd=random.Random(int(sys.argv[1])); N=int(sys.argv[2])
def reach(n,E,tgt):
    S=set(tgt); ch=True
    while ch:
        ch=False
        for j,i in E:
            if i in S and j not in S: S.add(j); ch=True
    return S
def polydet(M,s):            # det of (sI - M) type matrices by evaluation: values at given s
    return fmpq_mat(M).det() if M else fmpq(1)
def coeffs(A,n,E,In,Out):    # values of (5) at n+1 points determine every coefficient
    out=[]
    for o in Out:
        H=sorted(reach(n,E,[o]))
        for s in range(len(H)+1):
            M=[[fmpq(s*(x==y))-A[x][y] for y in H] for x in H]; out.append(polydet(M,s))
            for i in In:
                if i in H: out.append(polydet([[M[r][c] for c in range(len(H)) if H[c]!=o] for r in range(len(H)) if H[r]!=i],s))
    return out
def solve_d(A,n,R,w=None):   # d=1 off R, column sums of D A over R equal -w (0 by default)
    d=[fmpq(1)]*n
    if R:
        M=fmpq_mat([[A[x][y] for x in R] for y in R]); b=fmpq_mat([[-sum((A[x][y] for x in range(n) if x not in R),fmpq(0))-(w[k] if w else 0)] for k,y in enumerate(R)])
        s=M.solve(b)
        for k,r in enumerate(R): d[r]=s[k,0]
    return d
def conj(A,d,n): return [[d[i]*A[i][j]/d[j] for j in range(n)] for i in range(n)]
cs=lambda A,j,n: sum((A[i][j] for i in range(n)),fmpq(0))
st=dict(trials=0,not_output_connectable=0,multi_output=0,proper_L=0,singular=0); mx=0
for t in range(N):
    n=rnd.randint(2,8); P=[(j,i) for j in range(n) for i in range(n) if i!=j]
    E=rnd.sample(P,rnd.randint(1,len(P))) if rnd.random()<.5 else rnd.sample(P,min(len(P),rnd.randint(n-1,2*n)))
    In=rnd.sample(range(n),rnd.randint(1,min(3,n))); Out=rnd.sample(range(n),1 if rnd.random()<.6 else rnd.randint(1,min(3,n)))
    T=set(In)|set(Out); L=T|{v for v in range(n) if rnd.random()<.2}
    okv=reach(n,E,L); C=[v for v in range(n) if v not in okv]; R=[v for v in range(n) if v not in L and v in okv]
    q=lambda: fmpq(rnd.randint(1,99),rnd.randint(1,20))
    # part 1: arbitrary signs, free diagonal
    A=[[fmpq(0)]*n for _ in range(n)]
    for j,i in E: A[i][j]=q()*rnd.choice([1,-1])
    for v in range(n): A[v][v]=q()*rnd.choice([1,-1])
    try: d=solve_d(A,n,R)
    except ZeroDivisionError: st['singular']+=1; continue
    if any(x==0 for x in d): st['singular']+=1; continue
    B=conj(A,d,n)
    for v in C: B[v][v]-=cs(B,v,n)          # c does not see these columns
    assert all(cs(B,v,n)==0 for v in range(n) if v not in L); assert all((B[i][j]!=0)==(A[i][j]!=0) for i in range(n) for j in range(n) if i!=j)
    assert coeffs(A,n,E,In,Out)==coeffs(B,n,E,In,Out)
    # part 2: positive rates, both directions
    A=[[fmpq(0)]*n for _ in range(n)]
    for j,i in E: A[i][j]=q()
    lk=[q() for _ in range(n)]
    for v in range(n): A[v][v]=-lk[v]-cs(A,v,n)
    d=solve_d(A,n,R); assert all(0<x<=1 for x in d); B=conj(A,d,n)
    for v in C: B[v][v]-=cs(B,v,n)
    assert all((-cs(B,v,n)>0) if v in L else cs(B,v,n)==0 for v in range(n)); assert all(B[i][j]>=0 for i in range(n) for j in range(n) if i!=j)
    assert coeffs(A,n,E,In,Out)==coeffs(B,n,E,In,Out)
    B2=[r[:] for r in B]
    for v in C: B2[v][v]-=1
    eps=fmpq(1)
    while True:
        e=solve_d(B2,n,R,[eps]*len(R)); Z=conj(B2,e,n)
        if all(x>0 for x in e) and all(-cs(Z,v,n)>0 for v in range(n)): break
        eps/=4; assert eps>fmpq(1,10**30)
    assert coeffs(Z,n,E,In,Out)==coeffs(B,n,E,In,Out)
    st['trials']+=1; st['not_output_connectable']+=len(reach(n,E,Out))<n; st['multi_output']+=len(Out)>1; st['proper_L']+=len(L)<n; mx=max(mx,n)
print("all identities exact;",st,"largest n",mx)
