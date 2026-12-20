import sys, math
from fractions import Fraction
def load(name): return {int(l.split()[0]): list(map(int,l.split()[1:])) for l in open(f"../certificates/{name}.txt")}
L=[l for l in open(sys.argv[1]).read().split("\n") if l]
signed = sys.argv[2]=="1"
A = load("A264615" if signed else "A264614"); Bt = load("A264617" if signed else "A264616")
for i in range(0,len(L),2):
    for line, tab, nm in ((L[i],A,"3-break"),(L[i+1],Bt,"4-break")):
        x=list(map(int,line.split())); n=x[0]; obs=x[1:]; N=sum(obs); exp=tab[n]; tot=sum(exp)
        chi=0; df=0; zmax=0
        for o,e in zip(obs,exp):
            p=e/tot; mu=N*p
            if mu>=5: chi+=(o-mu)**2/mu; df+=1; zmax=max(zmax,abs(o-mu)/math.sqrt(mu*(1-p)))
        print(f"n={n} {'signed' if signed else 'unsigned'} {nm}: samples={N} chi2={chi:.1f} on {df-1} df, max|z|={zmax:.2f}")
