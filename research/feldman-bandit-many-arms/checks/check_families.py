"""One special arm (good or bad): the rule against the best strategy, exact integers, 2,398 cases.
usage: python3 check_families.py OUT      the cases small enough for check_tree.cpp are written to OUT"""
import sys,random
if sys.flags.optimize: sys.exit("refuses to run under python -O")
if len(sys.argv)!=2 or sys.argv[1].startswith('-'): sys.exit("usage: check_families.py OUT")
from dp import solve
random.seed(7); out=open(sys.argv[1],'w'); N=written=0; big={}; signs={1:0,-1:0}
def emit(m,n,vals,f,g,phi,hyps,sgn,stop,res):
    global written
    if (m*len(vals))**n>300000: return
    written+=1
    lo=n*min(vals+[0]); hi=n*max(vals+[0])
    out.write(' '.join(map(str,[m,n,len(vals),*vals,*f,*g,lo,hi,*[phi(t) for t in range(lo,hi+1)],sgn,int(stop),len(hyps)]+[z for h in hyps for z in h]+list(res)))+'\n')
def run(m,n,vals,f,g,phi,w,sgn):
    global N
    hyps=[(1<<i,w[i]) for i in range(m)]
    a,b=solve(m,n,vals,f,g,phi,hyps,sgn); N+=1; signs[sgn]+=1
    assert a==b,('the rule is not best',m,n,vals,f,g,w,sgn,a,b)
    emit(m,n,vals,f,g,phi,hyps,sgn,False,(a,b)); big[(m)]=max(big.get(m,0),n)
def berns(): # (numerators over D): close, near 1, near 0, spread
    return [(20,11,10),(20,20,19),(20,19,18),(20,1,0),(20,2,1),(20,20,0),(20,13,4),(1000,501,500),(1000,1000,999)]
def priors(m): return [[1]*m,[2]+[1]*(m-1),[3,3]+[1]*(m-2),[100+i for i in range(m)],[1000,1]+[1]*(m-2),[2**i for i in range(m)]]
sizes=[(2,8),(3,3),(3,5),(3,7),(4,4),(4,5),(5,3),(5,4),(6,3),(10,3),(12,3)]
for m,n in sizes:
    for D,a,b in berns():
        for w in priors(m):
            if n>5 and random.random()<.7: continue
            if m>=10 and (D,a,b) not in [(20,11,10),(20,20,19),(20,2,1)]: continue
            k=random.randint(2,n-1); phi=lambda t,k=k:int(t>=k)
            run(m,n,[0,1],[D-a,a],[D-b,b],phi,w,1); run(m,n,[0,1],[D-b,b],[D-a,a],phi,w,-1)
print('Bernoulli families',N,'largest n per m',big,flush=True)
# long horizon, three arms, every k
for (D,a,b),w in [((20,13,10),[3,2,2]),((20,19,18),[5,5,4])]:
    for k in (4,8,11):
        phi=lambda t,k=k:int(t>=k)
        run(3,12,[0,1],[D-a,a],[D-b,b],phi,w,1); run(3,12,[0,1],[D-b,b],[D-a,a],phi,w,-1)
print('long horizon done',N,flush=True)
# condition (1.4) with non-monotone utilities, three-point laws
c14=nonmono=0
while c14<1500:
    m=random.choice([3,3,4]); n=random.choice([2,3,3]); vals=random.choice([[0,1,2],[-1,0,1],[0,1,3]]); D=random.choice([4,10])
    def law():
        a,b=sorted(random.randint(0,D) for _ in range(2)); return [a,b-a,D-b]
    f,g=law(),law()
    if f==g: continue
    T={t:random.randint(0,6) for t in range(-10,30)}; phi=lambda t:T[t]
    reach={0}
    for _ in range(n-1): reach={u+v for u in reach for v in vals}
    c=[sum((f[x]-g[x])*T[u+vals[x]] for x in range(3)) for u in reach]
    if all(z>=0 for z in c): sg=1
    elif all(z<=0 for z in c): sg=-1
    else: continue
    run(m,n,vals,f,g,phi,[random.randint(1,9) for _ in range(m)],sg); c14+=1
    lo,hi=n*min(vals),n*max(vals); s=[T[t] for t in range(lo,hi+1)]; nonmono+= s!=sorted(s) and s!=sorted(s)[::-1]
print('general pay-offs',c14,'non-monotone',nonmono,'total',N,'no failure',flush=True)
assert (N,c14,nonmono,written)==(2398,1500,1249,2386) and min(signs.values())>=1000 and big=={2:8,3:12,4:5,5:4,6:3,10:3,12:3},('case counts',N,c14,nonmono,written,signs,big)
out.close(); print('good/bad special arm',signs,'written for the second program',written)
