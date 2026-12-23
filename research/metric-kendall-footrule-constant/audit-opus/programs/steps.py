# Referee's own exact test of the written argument for 253/100, on random POSETS (not only inversion orders) and random permutations.
# Tests: count split facts, (6'), the per-edge load <= 253/50, the cost inequality A_L+A_U+C <= ..., with costs = extreme rays/random costs satisfying only the two short-side inequalities.
import random,sys
from fractions import Fraction as Q
p,l,T=Q(83,200),Q(23,40),Q(253,50)
def poset(kind,n,R):
    if kind==0: # inversion order of random (possibly nearly reversed) permutation
        s=list(range(n))[::-1]
        for _ in range(R.choice([n//4,n//2,n,3*n])):
            i=R.randrange(n-1);s[i],s[i+1]=s[i+1],s[i]
        if R.random()<.3:R.shuffle(s)
        lt=[[i<j and s[i]>s[j] for j in range(n)] for i in range(n)]
    elif kind==1: # random dag closure
        pr=R.choice([.05,.1,.2,.4]);lt=[[i<j and R.random()<pr for j in range(n)] for i in range(n)]
    else: # random weak-ish layered order
        lev=sorted(R.randrange(max(2,n//4)) for _ in range(n));pr=R.choice([.5,.8,1]);lt=[[lev[i]<lev[j] and R.random()<pr for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            if lt[i][k]:
                for j in range(n):
                    if lt[k][j]:lt[i][j]=True
    return lt
def loads(lt,n):
    pred=[[i for i in range(n) if lt[i][j]] for j in range(n)];succ=[[j for j in range(n) if lt[i][j]] for i in range(n)]
    L={x for x in range(n) if len(pred[x])<=len(succ[x])};U=set(range(n))-L
    def side(L,U,pred,succ,tag):
        c={x:sum(z in U for z in succ[x]) for x in L};cz={z:sum(x in L for x in pred[z]) for z in U}
        act={x for x in L if c[x]>0}
        for x in L:
            assert c[x]>=len(pred[x]) and all(y in L for y in pred[x])
            if c[x]==0:assert not pred[x] and not succ[x]
        rho={z:1-l*Q(len(succ[z]),cz[z]) for z in U if cz[z]}
        cr={x:sum(rho[z] for z in succ[x] if z in U) for x in act}
        q={x:sum((Q(1,c[y]) for y in succ[x] if y in L),Q(0)) for x in act}
        Dv={x:max(Q(0),1+p*Q(len(pred[x]),c[x])-p*q[x]) for x in act}
        out={}
        for x in act:
            low=sum((Dv[u] for u in pred[x]),Q(0))/cr[x]
            for z in succ[x]:
                if z in U:out[(x,z)]=Dv[x]*(1+sum((rho[z]/cr[y] for y in succ[x] if y in L and lt2(y,z,tag)),Q(0)))+rho[z]*low
        # (6')
        for (x,z) in out:
            a,b=len(pred[x]),len(succ[z]);Z=cz[z];X=c[x]
            Y=[y for y in succ[x] if y in L and lt2(y,z,tag)];qq=sum((Q(1,c[y]) for y in Y),Q(0));W=[w for w in pred[z] if w in U and lt2(x,w,tag)]
            r=sum((Q(1,cz[w]) for w in W),Q(0))
            if a>=b and a>0:
                de=X-len(Y)/qq if Y else 0;assert de>=0
                t=max(b,a-de);yy=len(Y)
                G=b*(1-Q(b,2*Z))+(a-b)-Q(a*a-b*b,2*a)+Q(yy,a*(a+yy))*(t*t-b*b)/2
                for v in Y+[x]:assert sum(1-Q(len(succ[w]),cz[w]) for w in succ[v] if w in U)>=G
                assert r*(1+Q(yy,a))<=Q(X-a,a)*(1+Q(yy,a))+Q(a-b,a) and qq<=Q(yy,a) and qq*X>=yy and r*Z>=len(W) and X>=b+len(W) and Z>=a+yy
            elif b>=a: 
                G2=b*(1-Q(b,2*Z)) # the easier side
                for v in Y+[x]:assert sum(1-Q(len(succ[w]),cz[w]) for w in succ[v] if w in U)>=G2
        return out
    def lt2(i,j,tag):return lt[i][j] if tag else lt[j][i]
    e1=side(L,U,pred,succ,True);e2=side(U,L,succ,pred,False)
    tot={k:1+v+e2[(k[1],k[0])] for k,v in e1.items()};assert len(e2)==len(e1)
    return L,U,tot
def costs(lt,n,R):
    # random costs, then repeatedly lowered until d(x,y)<=d(x,z)+d(y,z), d(y,z)<=d(x,y)+d(x,z) on chains; the long side is NOT constrained
    m=R.choice([1,2,9,1000]);d=[[(R.choice([0,1,m,R.randrange(m+1)]) if lt[i][j] else 0) for j in range(n)] for i in range(n)]
    ch=[(x,y,z) for x in range(n) for y in range(n) if lt[x][y] for z in range(n) if lt[y][z]]
    go=True
    while go:
        go=False
        for x,y,z in ch:
            if d[x][y]>d[x][z]+d[y][z]:d[x][y]=d[x][z]+d[y][z];go=True
            if d[y][z]>d[x][y]+d[x][z]:d[y][z]=d[x][y]+d[x][z];go=True
    return d
if __name__=='__main__':
    R=random.Random(int(sys.argv[1]));N=int(sys.argv[2]);mx=Q(0);rat=Q(0);edges=0
    for it in range(N):
        n=R.randrange(2,30);kd=it%3;lt=poset(kd,n,R);L,U,tot=loads(lt,n);edges+=len(tot)
        if tot:mx=max(mx,max(tot.values()))
        assert not tot or max(tot.values())<=T
        for _ in range(3):
            d=costs(lt,n,R);b=[sum(d[i])-sum(d[j][i] for j in range(n)) for i in range(n)];K=sum(map(sum,d));RR=sum(map(abs,b))
            M=sum(max(0,-b[x]) for x in L)+sum(max(0,b[x]) for x in U)
            assert K<=sum(v*d[i][j] for (i,j),v in tot.items())+(1+p)*M
            if RR:rat=max(rat,Q(K,RR))
            else:assert K==0
    print('posets',N,'crossing edges',edges,'largest load',float(mx),'largest K/R seen',float(rat),'ALL OK')
