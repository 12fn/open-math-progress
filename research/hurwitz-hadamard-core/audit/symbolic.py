"""Symbolic checks of the hand proof + adversarial float optimisation over TN multipliers + frequency."""
import sympy as sp, itertools, numpy as np
a,b,c,d,e=sp.symbols('a b c d e',positive=True)
T=sp.Matrix([[a,c,e,0],[1,b,d,0],[0,a,c,e],[0,1,b,d]])
H=sp.Matrix([[a,c,e,0,0],[1,b,d,0,0],[0,a,c,e,0],[0,1,b,d,0],[0,0,a,c,e]])
D=[H[:k,:k].det() for k in range(1,6)]
print([sp.expand(D[1]-(a*b-c)),sp.expand(D[2]-(c*(a*b-c)-a*(a*d-e))),sp.expand(D[3]-((a*b-c)*(c*d-b*e)-(a*d-e)**2)),sp.expand(D[4]-e*D[3])])
x,y,z=c/(a*b),a*d/(b*c),b*e/(c*d)
print("D4/abcd",sp.simplify(D[3]/(a*b*c*d)-((1-x)*(1-z)-y*(1-x*z)**2)))
for R in itertools.combinations(range(4),3):
    for C in itertools.combinations(range(4),3):
        M=T.extract(R,C)
        if any(M[i,i]==0 for i in range(3)): continue
        r=[sp.simplify(M[i,i+1]*M[i+1,i]/M[i,i]/M[i+1,i+1]) for i in (0,1)]
        if 0 in r: continue
        print([i+1 for i in R],[i+1 for i in C],[ [n for n,v in (('x',x),('y',y),('z',z),('xy',x*y),('yz',y*z),('xz',x*z)) if sp.simplify(v-q)==0] for q in r])
B=sp.Matrix(4,4,lambda i,j:sp.Symbol(f'b{i+1}{j+1}'));M=T.multiply_elementwise(B)
m=lambda R,C:M.extract(R,C).det()
print("Laplace",sp.expand(M.det()-(m([0,1],[0,1])*m([2,3],[2,3])-m([0,1],[0,2])*m([2,3],[1,3]))))
X,Z=sp.symbols('X Z');print("prob",sp.integrate(1-(1-X*Z)**2,(X,0,1),(Z,0,1)))
# adversarial: near-boundary in-core quintics; minimise normalised minors over TN B (Whitney/Loewner-Neville parameters)
def descend(p,T,it=1500):
    best=f(p,T);sg=2.
    for k in range(it):
        q=p+sg*rng.normal(size=12)*(rng.random(12)<.4);v=f(q,T)
        if v<best:best,p,sg=v,q,min(sg*1.3,5)
        else:sg=max(sg*.985,.02)
    return best
rng=np.random.default_rng(5)
subs=[(R,C) for k in (3,4) for R in itertools.combinations(range(4),k) for C in itertools.combinations(range(4),k)]
def tn(p):
    p=np.exp(np.clip(p,-25,25)); L=np.eye(4);U=np.eye(4);k=0
    for s in range(3):
        for i in range(2,s-1,-1):
            E=np.eye(4);E[i+1,i]=p[k];L=L@E;E=np.eye(4);E[i,i+1]=p[k+6];U=E@U;k+=1
    return L@U
def f(p,T):
    M=T*tn(p); v=[]
    for R,C in subs:
        S=M[np.ix_(R,C)];g=np.prod(np.diag(S))
        if g>0: v.append(np.linalg.det(S/np.diag(S)[:,None]))
    return min(v)
def mk(x,y,z,a,b):
    c=a*b*x;d=b*c*y/a;e=c*d*z/b
    return np.array([[a,c,e,0],[1,b,d,0],[0,a,c,e],[0,1,b,d]])
for lab,s in (("just inside y=.999*(1-x)(1-z)",.999),("just outside 1.02",1.02)):
    w=[]
    for t in range(12):
        x,z=rng.uniform(.05,.9,2);T0=mk(x,s*(1-x)*(1-z),z,*rng.uniform(.5,3,2))
        w.append(min(descend(rng.normal(0,4,12),T0) for _ in range(2)))
    print(lab,"min normalised minor, 12 polys:",min(w),"max",max(w))
# Monte Carlo of the stated law
xx,zz,uu=rng.random((3,10**6));print("MC",np.mean(uu/(1-xx*zz)**2>1),7/18)
