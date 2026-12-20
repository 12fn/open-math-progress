"""Second implementation, typed from PROOF.md (not from construct.py)."""
T={(-1,1):(['LR00','UL01','UR20'],['UL00','UR01','LR11','UR12']),
(0,0):(['UR00','LR10','LR21','UR31'],['LR00','UR10','UR21','LR31']),
(0,1):(['LR00','UR01','LR11','UR32'],['UR10','LR20','UR21']),
(1,0):(['UR00','LR10'],['LR00','UR10']),(1,1):(['LR00','UR01'],['UR10']),
(2,0):(['UR00','UR11','LR21'],['LR00','LR11','UR21']),(2,1):(['UR00','LR10','UR11'],['LR00','UR20']),
(3,0):(['UR00'],['LR00']),(3,1):(['UR00'],[])}
def build(N,n):
    K=-(-n//2); Kp=n//2; d=N-2*K; D=N+n-2
    x=N//2 if d>=4 else (N-1)//2
    Q,Qp,P,Pp=x+K-1,x+Kp-1,N-2-x+K,N-2-x+Kp; out=[]
    for i in range(Q//2+1):
        if (2*i+1<=Q or 2*i<=Qp): out.append((3*i+1,K-1,x+i))
        if (2*i<=Q or 2*i+1<=Qp) and not(d==-1 and i==K-1): out.append((3*i+2,K,x+i+1))
    for i in range(1,P//2+2):
        up,lo=(2*i-1,2*i-2) if i%2==0 else (2*i-2,2*i-1)
        if (up<=P or lo<=Pp) and (d>=4 or i<=x-1): out.append((3*i,K-1 if i%2==0 else K,x-1-i))
    if d<=3:
        for s in T[d,n%2][K%2]:
            t,o=int(s[2]),int(s[3]); out.append((D-t-o,)+{'UR':(n-1,o),'LR':(0,o),'UL':(n-1,N-1-o)}[s[:2]])
    return out
def proven(N,n): K=-(-n//2); return N-2*K>=4 or K>=8
