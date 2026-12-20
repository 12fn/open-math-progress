"""Check the labelling of every n x N grid with 2 <= n <= N <= M, plus a few larger grids:  python3 verify.py M
Written from PROOF.md sections 1-5 alone. The corner repairs are derived from the lost lines, not read from the table.
Then checks the explicit small labellings in base.txt and proves the two exceptions impossible by exhaustive search."""
import pathlib
import sys
def build(N,n):
    K=(n+1)//2; Kp=n//2; d=N-2*K; D=N+n-2; A,B=K-1,K
    x=N//2 if d>=4 else (N-1)//2
    Q,Qp,P,Pp=x+K-1,x+Kp-1,N-2-x+K,N-2-x+Kp
    lab={}; lost=[]
    def put(l,r,c):
        if l in lab or (r,c) in lab.values(): raise ValueError('clash')
        lab[l]=(r,c)
    for i in range(N+n):
        for l,r,c,up,lo in ((3*i+1,A,x+i,2*i+1,2*i),(3*i+2,B,x+i+1,2*i,2*i+1)):
            if up<=Q or lo<=Qp:
                if c<N: put(l,r,c)
                else:
                    if up<=Q: lost.append(('UL',Q-up))
                    if lo<=Qp: lost.append(('LL',Qp-lo))
        if i:
            up,lo=(2*i-1,2*i-2) if i%2==0 else (2*i-2,2*i-1)
            if up<=P or lo<=Pp:
                c=x-1-i
                if c>=0: put(3*i,A if i%2==0 else B,c)
                else:
                    if up<=P: lost.append(('UR',P-up))
                    if lo<=Pp: lost.append(('LR',Pp-lo))
    opp={'UR':lambda o:(n-1,o),'LR':lambda o:(0,o),'UL':lambda o:(n-1,N-1-o),'LL':lambda o:(0,N-1-o)}
    # smallest free label D-t-o for each lost line, by backtracking
    lost.sort(key=lambda z:z[1])
    def rec(k):
        if k==len(lost): return True
        w,t=lost[k]
        for o in range(0,7):
            l=D-t-o; v=opp[w](o)
            if l>=1 and l not in lab and 0<=v[1]<N and v not in lab.values():
                lab[l]=v
                if rec(k+1): return True
                del lab[l]
        return False
    if not rec(0): raise ValueError('no repair')
    return lab,len(lost)
def valid(N,n,lab):
    if any(not 1<=l<=N+n-2 for l in lab) or len(set(lab.values()))!=len(lab): return False
    if any(not(0<=r<n and 0<=c<N) for r,c in lab.values()): return False
    cov=set()
    for l,(r,c) in lab.items():
        for a in range(max(0,r-l),min(n-1,r+l)+1):
            b=l-abs(a-r)
            for cc in {c-b,c+b}:
                if 0<=cc<N: cov.add((a,cc))
    return len(cov)==n*N
if __name__=='__main__':
    M=int(sys.argv[1]) if len(sys.argv)>1 else 60; bad=[]; tot=0; worst=0
    sizes=[(N,n) for n in range(2,M+1) for N in range(n,M+1)]+[(200,200),(201,201),(203,200),(202,199),(150,149),(400,2),(301,150)]
    for N,n in sizes:
        tot+=1
        try: lab,k=build(N,n); ok=valid(N,n,lab); worst=max(worst,k)
        except ValueError: ok=False
        if not ok: bad.append((N,n))
    print('sizes',tot,'construction fails at',len(bad),bad,'max repairs',worst)
    base=pathlib.Path(__file__).resolve().parent.parent/'base.txt'
    T=list(map(int,open(base).read().split())); i=0; good=set()
    while i<len(T):
        N,n,k=T[i:i+3]; i+=3; L={}
        for _ in range(k): L[T[i]]=(T[i+1],T[i+2]); i+=3
        if len(L)==k and valid(N,n,L): good.add((N,n))
    print('base.txt valid for',len(good),'sizes; still uncovered:',sorted(set(bad)-good))
    def possible(N,n):   # exhaustive: each label unused or on some free vertex
        V=[(r,c) for r in range(n) for c in range(N)]
        def go(l,L):
            if l>N+n-2: return valid(N,n,L)
            if go(l+1,L): return True
            for v in V:
                if v not in L.values():
                    L[l]=v
                    if go(l+1,L): return True
                    del L[l]
            return False
        return go(1,{})
    ok=sorted(set(bad)-good)==[(2,2),(4,2)]
    e=possible(2,2),possible(4,2),possible(3,2)
    print('exhaustive: (2,2) possible?',e[0],' (4,2) possible?',e[1],' control (3,2) possible?',e[2])
    sys.exit(0 if ok and e==(False,False,True) else 1)
