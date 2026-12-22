"""Audit: exact minimum / random valid schedules by CP-SAT (needs ortools).
usage: mincost.py min n [norepeat 0/1] [seconds] [workers] [objective lower hint] | mincost.py sample n count
Every solution returned is re-validated from the definition by check() below (not the author's checker),
together with identity (1), the excess identity and T<=4E of proof.md Section 2."""
import sys,random
from ortools.sat.python import cp_model
def model(n,norepeat=True):
    m=n-1;q=n//2;M=cp_model.CpModel();T=range(1,m+1)
    E=[(i,j) for i in range(n) for j in range(i+1,n)]
    # up[e,t]=1: lower index i home; dn: j home. first half and second half (local slot)
    F={(i,j,t):M.NewBoolVar(f'f{i}_{j}_{t}') for i in range(n) for j in range(n) if i!=j for t in T} # i home v j, 1st half slot t
    G={(i,j,t):M.NewBoolVar(f'g{i}_{j}_{t}') for i in range(n) for j in range(n) if i!=j for t in T}
    S={(i,j):M.NewBoolVar(f's{i}_{j}') for i in range(n) for j in range(n) if i!=j}  # i home in first
    for i,j in E:
        M.AddExactlyOne([S[i,j],S[j,i]])
    for (i,j),s in S.items():
        M.Add(sum(F[i,j,t] for t in T)==s); M.Add(sum(G[j,i,t] for t in T)==s)
    hF={};hG={}
    for i in range(n):
        O=[j for j in range(n) if j!=i]
        for t in T:
            M.AddExactlyOne([F[i,j,t] for j in O]+[F[j,i,t] for j in O])
            M.AddExactlyOne([G[i,j,t] for j in O]+[G[j,i,t] for j in O])
            hF[i,t]=sum(F[i,j,t] for j in O); hG[i,t]=sum(G[i,j,t] for j in O)
        for t in range(1,m-1,2): M.Add(hF[i,t]+hF[i,t+1]==1)
        M.Add(hF[i,m]+hG[i,1]==1)
        for t in range(2,m,2): M.Add(hG[i,t]+hG[i,t+1]==1)
    # symmetry: relabel so slot m of half one is k home v q+k
    for k in range(q): M.Add(F[k,q+k,m]==1)
    if norepeat:
        for i,j in E: M.Add(F[i,j,m]+F[j,i,m]+G[i,j,1]+G[j,i,1]<=1)
    D=[]
    for i,j in E:
        d=M.NewIntVar(0,m-1,''); D.append(d)
        a=sum(t*(F[i,j,t]+F[j,i,t]) for t in T);b=sum(t*(G[i,j,t]+G[j,i,t]) for t in T)
        M.Add(d>=a-b);M.Add(d>=b-a)
        # tightening: cut form of |a-b|
    return M,F,G,D,E
def extract(sol,F,G,n):
    m=n-1;R=[[0]*(2*m) for _ in range(n)]
    for (i,j,t),v in F.items():
        if sol(v): R[i][t-1]=j+1;R[j][t-1]=-(i+1)
    for (i,j,t),v in G.items():
        if sol(v): R[i][m+t-1]=j+1;R[j][m+t-1]=-(i+1)
    return R
def check(R,norepeat=True):
    n=len(R);m=n-1;q=n//2;pos=[[{},{}] for _ in range(n)]
    for i in range(n):
        assert sorted(map(abs,R[i][:m]))==sorted(map(abs,R[i][m:]))==[j+1 for j in range(n) if j!=i]
        for t in range(2*m):
            v=R[i][t];j=abs(v)-1;assert R[j][t]==(-(i+1) if v>0 else i+1)
            if t%2: assert v*R[i][t-1]<0
            if norepeat and t: assert abs(v)!=abs(R[i][t-1])
            pos[i][t>=m][j]=(t+1-(m if t>=m else 0),1 if v>0 else -1)
    B=[1 if R[i][m-1]>0 else -1 for i in range(n)];assert sum(B)==0
    D=same=cr=ident=neg=0;P=lambda t:t%2
    for i in range(n):
        for j in range(n):
            if i==j: continue
            a,s=pos[i][0][j];b,s2=pos[i][1][j];assert s2==-s
            if i<j:
                D+=abs(a-b)
                if B[i]==B[j]: same+=abs(a-b)
            if B[i]==1 and B[j]==-1:
                x=s*(a-b+P(a)-P(m+b));ident+=x;cr+=abs(a-b)+1-x
    assert ident==n*m//2,'identity (1)'
    E=D-q*(q-1);assert E==same+cr,'excess identity'
    TT=sum(R[i][t]*R[i][m+t]>0 for i in range(n) for t in range(m))   # normalized disagreement: H=-J... see below
    # x_t!=y_t  <=> H != J = -(second sign) <=> first and second venue at local t are equal
    assert TT>=2*(n-2),('T',TT); assert TT<=4*E,('T<=4E',TT,E); assert D%2==0 and D>=q*q-1
    return D,TT,E
if __name__=='__main__':
    n=int(sys.argv[2])
    if sys.argv[1]=='min':
        nr=bool(int(sys.argv[3])) if len(sys.argv)>3 else True
        M,F,G,D,E=model(n,nr);M.Minimize(sum(D))
        if len(sys.argv)>6: M.Add(sum(D)<=int(sys.argv[6]))
        s=cp_model.CpSolver();s.parameters.max_time_in_seconds=float(sys.argv[4]) if len(sys.argv)>4 else 600;s.parameters.num_workers=int(sys.argv[5]) if len(sys.argv)>5 else 8
        r=s.Solve(M);print('n',n,'norepeat',nr,s.StatusName(r),'bound',s.BestObjectiveBound(),'time',round(s.WallTime(),1),flush=True)
        if r in(cp_model.OPTIMAL,cp_model.FEASIBLE):
            R=extract(s.Value,F,G,n)
            for row in R: print(*row)
            print('D,T,E =',check(R,nr))
    else:
        c=int(sys.argv[3]);res=[]
        for k in range(c):
            rnd=random.Random(k);M,F,G,D,E=model(n)
            for (i,j,t),v in rnd.sample(list(F.items()),n): M.AddHint(v,1)
            if k%3==1: M.Maximize(sum(rnd.randint(-3,3)*v for v in F.values())+sum(rnd.randint(-3,3)*v for v in G.values()))
            if k%3==2: M.Add(sum(D)<=n*n//2)
            s=cp_model.CpSolver();s.parameters.random_seed=k;s.parameters.randomize_search=True;s.parameters.num_workers=4;s.parameters.max_time_in_seconds=20
            r=s.Solve(M)
            if r in(cp_model.OPTIMAL,cp_model.FEASIBLE): res.append(check(extract(s.Value,F,G,n)))
        print('n',n,'valid schedules',len(res),'of',c,'min D',min(res)[0] if res else None,'max D',max(res)[0] if res else None,'(D,T,E)',sorted(res)[:12])
