"""Finite-field degree check, written from equation (1) of arXiv:1711.06865.
Shares no code with check.py/search.py and does NOT use the margin chart,
complement trick or Newton polytopes.

usage: gb_degree.py n1 n2 mode prime seed outdir
mode full : fix g,h (as the paper does, Section 5.1); unknowns w_ij; equations a_ab for all a,b>=1.
mode one  : additionally impose one assignment: row products r_i and column products c_j.
Coefficients a_ab are the values at a random hidden molecule, or (mode *rand*)
all independent random numbers for the interior.
Writes a Singular script printing vdim(I), and vdim(radical-test) via separating
univariate-free test: dimension of I + (Jacobian determinant) (-1 = empty => all simple).
"""
import sys, random
from itertools import combinations, product
from math import prod
n1,n2,mode,p,seed,out=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),int(sys.argv[5]),sys.argv[6]
random.seed(seed)
rnd=lambda: random.randrange(2,p)
g=random.sample(range(2,p),n1); h=random.sample(range(2,p),n2)
v=lambda i,j:f"w{i}{j}"
R,C=range(n1),range(n2)
def A(a,b,W):
    return sum(prod(g[i] for i in I)*prod(h[j] for j in J)*prod(W[i][j] for i in I for j in J)
               for I in combinations(R,a) for J in combinations(C,b))%p
def Astr(a,b):
    return "+".join(str(prod(g[i] for i in I)*prod(h[j] for j in J)%p)+"*"+"*".join(v(i,j) for i in I for j in J)
               for I in combinations(R,a) for J in combinations(C,b))
W=[[rnd() for j in C] for i in R]
eq=[]
if mode=="full":
    # generic A: independent random values for all a,b>=1
    for a in range(1,n1+1):
        for b in range(1,n2+1):
            eq.append(f"{Astr(a,b)}-{rnd()}")
else:
    r=[prod(W[i][j] for j in C)%p for i in R]; c=[prod(W[i][j] for i in R)%p for j in C]
    eq+=["*".join(v(i,j) for j in C)+f"-{r[i]}" for i in R]
    eq+=["*".join(v(i,j) for i in R)+f"-{c[j]}" for j in C]
    for a in range(1,n1):
        for b in range(1,n2):
            eq.append(f"{Astr(a,b)}-{rnd()}")          # random interior target
names=",".join(v(i,j) for i in R for j in C)
with open(f"{out}/{mode}_{n1}{n2}_{p}_{seed}.sing","w") as f:
    f.write(f"ring R={p},({names}),dp;\noption(redSB);\nideal I=\n"+",\n".join(eq)+";\n"
            "ideal G=slimgb(I);\nprint(\"dim\");dim(G);print(\"vdim\");vdim(G);\n")
    if mode=="full":
        f.write("poly J=det(jacob(I)); ideal K=G,J; ideal L=slimgb(K); print(\"simple iff -1:\"); dim(L);\n")
    f.write("quit;\n")
with open(f"{out}/{mode}_{n1}{n2}_{p}_{seed}.ms","w") as f:
    f.write(names+f"\n{p}\n"+",\n".join(eq)+"\n")
