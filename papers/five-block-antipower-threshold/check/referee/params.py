# Referee: every claim about m, A, B, H and the number of chunks, and the inequalities for two long runs, for k=31..200000.
bad=0; AB=set(); Aset=set()
for k in range(31,200001):
    n=6*k+4; K=2*k-1
    # constant case
    if k<=50:m=3
    elif k<=55:m=5
    else:
        m=(k-1)//11; m-= (m%2==0)
    A=(k-1)//m; B=K//m
    N=60 if A==10 else 6*A-1
    need = (n-2*(m-1)+m-1)//m              # guaranteed number of full chunks
    if not (m%2 and m>=3 and 10<=A<=16 and B in (2*A,2*A+1) and need>=N and n//m-1>=N): bad+=1; print("const",k,m,A)
    Aset.add(A)
    # alternating case
    m=K//20; m-=(m%2==0)
    B=K//m
    if not(m>=3 and 20<=B<=33 and (n-2*(m-1)+m-1)//m>=3*B-1 and n//m-1>=3*B-1): bad+=1;print("alt",k,m,B)
    for L in (K-1,K):
        H=L//m; AB.add((B,H))
        if H not in (B,B-1) or (H==B-1 and (K%m or B%2==0)): bad+=1;print("H",k)
    T=(4*(B+1)+6)//7
    if not 7*T*m>=4*K: bad+=1;print("len",k)
    M=-(-4*K//7)
    if not (M>=35 and 11*m<=M and -(-(K+7-m)//2)>=17 and 2*K+1<n and 2*M>=K): bad+=1;print("geo",k)
print("bad",bad,"A values",sorted(Aset)); print("(B,H) pairs",sorted(AB))
