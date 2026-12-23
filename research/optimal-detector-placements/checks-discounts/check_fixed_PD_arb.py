"""Second program for Theorem 4: ball arithmetic (python-flint), written from the formulas in discounts-and-large-numbers.md, no shared code.
The gradient is taken by differentiating the series itself, sizes up to 200, exponentials summed term by term to u=200."""
import sys,json
from flint import arb,ctx,fmpq
ctx.prec=200
def q(s): return arb(fmpq(*[int(t) for t in (s.split("/")+["1"])[:2]]))
c=json.load(open(sys.argv[1])); d=q(c["PD"]); p=1-d; N=200; M=arb(c["M0"]); ok=True
def pmf(s,j):
    x=arb(1)
    for i in range(j): x=x*(s-i)/(i+1)
    return x*d**j*p**(s-j)
g=[None]+[(1-sum((pmf(s,j) for j in range(0,min(2,s)+1)),arb(0)))/s for s in range(1,N+1)]
def state(a,th):
    L=arb(0);E=[None,None]
    for u in range(2,N+1):
        L+=a.get(u,arb(0))*(u-1)/2; E.append(d*p**(u-2)*(-th*L).exp())
    tail=[arb(0)]*(N+2); tail[N+1]=(p**(N-1)*(-th*L).exp())
    for u in range(N,1,-1): tail[u]=tail[u+1]+E[u]
    tail[1]=tail[2]
    w=sum((x*g[s] for s,x in a.items()),arb(0))+d*d/th*(1-tail[2])
    return w,[None]+[g[s]+d*d*(s-1)/2*tail[s] for s in range(1,N+1)],L
for cl in c["claims"]:
    pt=c["points"][cl["point"]]; nu=q(pt["nu"]); th=nu*nu; f=nu/M.sqrt()
    ref={int(k):q(v) for k,v in pt["ref"].items()}; wr,_,Lr=state(ref,th)
    err=1/(M*f)*d+d*d/th*p*f/(d-f)+d*d*th/M*(3/(2*d**3)-1/d**2)+2*d*d*f*Lr+M*f**3*(ref.get(3,arb(0))/3+ref.get(4,arb(0)))*(arb(1)/2+9/M)+3/M
    a={int(k):q(v) for k,v in cl["at"].items()}; w,G,_=state(a,th); lam=q(cl["lam"]); t=q(c["t1"] if cl["T"]=="T1" else c["t3"]); sg=-1 if cl["wrong"]=="<=" else 1
    k0=1 if cl["T"]=="T1" else 3
    target=wr-err-(w-sum((x*G[s] for s,x in a.items()),arb(0)))+sg*lam*t
    good=all(bool(G[s]+sg*lam*arb(max(s-k0,0))/s<target) for s in range(1,N+1)) and bool(lam+arb(1)/N<target)
    ok&=good; print(cl["point"],cl["T"],cl["wrong"],"ok" if good else "FAILS")
need={("P","T1","<="),("P","T3",">="),("Q","T1",">="),("Q","T3","<=")}
ok&=need=={(x["point"],x["T"],x["wrong"]) for x in c["claims"]} and all(not x["lam"].startswith("-") for x in c["claims"])
print("VERIFIED" if ok else "REJECTED"); sys.exit(not ok)
