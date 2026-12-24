"""Several good arms, prior (P) of proof.md: any weights c_r on the number r of good arms times product odds. The rule against
the best strategy, exact integers, 2,500 cases; utilities with (C) in either direction; laws may contain zeros.
usage: python3 check_several.py OUT       all cases are written to OUT for check_tree.cpp"""
import sys,random
if sys.flags.optimize: sys.exit("refuses to run under python -O")
if len(sys.argv)!=2 or sys.argv[1].startswith('-'): sys.exit("usage: check_several.py OUT")
from math import prod
from dp import solve
random.seed(11); N=nonmono=zeros=several=0; signs={1:0,-1:0}; out=open(sys.argv[1],'w')
while N<2500:
    m=random.choice([2,3,3,4]); n=random.choice([2,3,4] if m<4 else [2,3]); vals=random.choice([[0,1],[0,1,2],[-1,0,1]]); r=len(vals); D=random.choice([3,5,10])
    if r==3 and n==4: continue
    def law():
        z=sorted(random.randint(0,D) for _ in range(r-1)); z=[0]+z+[D]; return [z[i+1]-z[i] for i in range(r)]
    f,g=law(),law()
    if f==g: continue
    lo,hi=n*min(vals+[0]),n*max(vals); T={t:random.randint(0,5) for t in range(lo,hi+1)}
    reach={0}
    for _ in range(n-1): reach={u+v for u in reach for v in vals}
    c=[sum((f[x]-g[x])*T[u+vals[x]] for x in range(r)) for u in reach]
    if all(z>=0 for z in c): sg=1
    elif all(z<=0 for z in c): sg=-1
    else: continue
    cr=[random.choice([0,1,1,3]) for _ in range(m+1)]; q=[random.randint(1,6) for _ in range(m)]; q0=[random.randint(1,4) for _ in range(m)]
    hyps=[(M,cr[bin(M).count('1')]*prod(q[i] if M>>i&1 else q0[i] for i in range(m))) for M in range(1<<m)]
    if sum(w for _,w in hyps)==0: continue
    a,b=solve(m,n,vals,f,g,lambda t:T[t],hyps,sg); assert a==b,('the rule is not best',m,n,vals,f,g,T,hyps,sg,a,b); N+=1; signs[sg]+=1
    zeros+=0 in f+g; several+=sum(x>0 for x in cr)>1
    s=[T[t] for t in range(lo,hi+1)]; nonmono+= s!=sorted(s) and s!=sorted(s)[::-1]
    out.write(' '.join(map(str,[m,n,r,*vals,*f,*g,lo,hi,*s,sg,0,len(hyps)]+[z for h in hyps for z in h]+[a,b]))+'\n')
assert (N,nonmono)==(2500,656) and min(signs.values())>=500 and zeros>=300 and several>=1000,('case counts',N,nonmono,signs,zeros,several)
out.close(); print('several good arms: cases',N,'non-monotone utility',nonmono,'signs',signs,'laws with a zero',zeros,'number of good arms uncertain',several,'no failure')
