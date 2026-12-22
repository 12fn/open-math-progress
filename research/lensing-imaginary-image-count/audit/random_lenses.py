"""random rational lenses, incl. aligned poles, equal-width ties, double/triple poles, polynomial tails A,D"""
from ref_trace import *
import time
random.seed(20261222)
R=lambda a,b: mpf(random.randint(int(a*1000),int(b*1000)))/1000
def rnd(kind):
    n=random.choice([2,3,4]); lower=[]; x0=R(-2,2)
    for j in range(n):
        x=x0 if (kind!='gen' and (j<2 or random.random()<.5)) else R(-3,3)
        while True:
            y=-R(0.4,3)
            if all(abs(mpc(x,y)-p)>.4 for p,_ in lower): break
        m=1 if kind in('gen','al','tie') else random.choice([1,2,2,3])
        cs=[mpc(R(-2,2),R(-2,2)) for _ in range(m)]
        if kind=='tie' and j>0: cs=[lower[0][1][0]]     # equal residues -> equal widths
        if kind=='tie0': cs=[mpc(-abs(R(.3,2)))]        # negative residue: zero leading width for kappa>0
        lower.append((mpc(x,y),cs))
    A=random.choice([1,1,1,mpf('0.6'),-1]);D=random.choice([0,0,mpf('0.7')])
    return Lens(lower,random.choice([1,-1])*R(.3,4),A,D,name=kind)
tot=bad=0;hist={}
for kind,N in [('gen',12),('al',20),('tie',12),('tie0',10),('mult',26)]:
    for q in range(N):
        L=rnd(kind); t=time.time(); row=[];ok=True
        for b in ['1e4','1e7','1e10']:
            try:
                n,E,S=count(L,b); r,K,c=rule(L,b); g=(n==r and same(E,K) and c)
            except Exception as ex: n,r,g=repr(ex),None,False
            row.append(n if g else (n,'rule',r)); tot+=1; bad+=not g
        np=2*len(L.lower); npm=2*sum(len(c) for _,c in L.lower)
        print(kind,q,'k=%s A=%s D=%s'%(mp.nstr(L.k,4),mp.nstr(L.A,3),mp.nstr(L.D,3)),'lower',[(mp.nstr(p,5),len(c)) for p,c in L.lower],'poles',np,npm,'N@1e4,1e7,1e10',row,'%.0fs'%(time.time()-t),flush=True)
print('tests',tot,'disagree',bad)
