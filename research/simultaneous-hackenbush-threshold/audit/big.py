from ref import *
print("full labelled-edge matrices (no symmetry quotient), exact:")
for k,r in ((6,2),(16,7),(18,8)):
    t=T(*([TW]*k+[Rr]*r)); g=game(t); print(len(flat(t)),"edges v",val(t),"N",g[0],"S",g[1],"win prob",float(g[2]),"Right sure nonloss",g[4],flush=True)
print("Right's sec-4 strategy vs Left best response (exact), h=1..2")
def br(n,h):
    # state in tip phase: m tips, C so far determines b: rounds T=(2n-m+C)/2, blues left 2n-T, bare = blues-m
    # minimise E C and maximise P(C<=2h), with availability of bare edges respected
    @lru_cache(None)
    def f(m,C):
        if m==0: return Q(C),Q(int(C<=2*h)),Q(1,2**C)
        bare=2*n-(2*n-m+C)//2-m
        a=f(m-1,C+1)
        if m>1:
            d=f(m-2,C); t=tuple(Q(1,m)*x+Q(m-1,m)*y for x,y in zip(a,d))
        else: t=a
        if bare>0: t=(min(t[0],a[0]),max(t[1],a[1]),max(t[2],a[2]))
        return t
    return f(2*n,0)
for h in (1,2):
  for n in (2,4,8,16,32,48):
    if n<h: continue
    EC,P,G=br(n,h); H=sum(Q(1,i) for i in range(1,n+1)); pr=Q(1)
    for i in range(1,n+1): pr*=1-Q(1,4*i)
    assert EC>=H/2 and G<=pr and float(pr)<=2**(-float(H)/4) and P<=4**h*G
    print(h,n,"min EC",float(EC),">= H/2",float(H/2)," max P(D>=0)",float(P)," max E2^-C",float(G),"<=",float(pr))
import math
print("float recursion c_k=E C for uniform/uniform: S(h)=h-c/2")
a,b=0.0,1.0; k=1; N=1<<24; nxt=2
while k<N:
    k+=1; a,b=b,(1+b)/k+(k-1)/k*a
    if k==nxt: print(k, b, b-0.5*math.log(k)); nxt*=8
