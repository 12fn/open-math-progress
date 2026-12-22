from flint import arb, ctx
from ref import root
ctx.prec=600
def Mstar(m):
    x=arb(m); p=(-x).exp(); A=B=arb(0)
    for k in range(1,1500):
        p=p*x/k
        if k>1: A+=p/(k-1); B+=p/(k*(k-1))
    return A/B/2
rule=lambda m: 0 if m<=4 else ((m-1)//2 if m<=15 else m//2-1)
bad=[]
for m in range(1,401):
    r=int(float((Mstar(m)+arb(1)/2).floor().mid()))
    if r!=rule(m): bad.append((m,r,rule(m)))
print('integer means where round(M*) != optimum, m=1..400:',bad)
print('s_2 =',root(2,full=True,guess=4.3,digits=100).str(12,radius=False))
