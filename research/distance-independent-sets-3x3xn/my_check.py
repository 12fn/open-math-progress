import networkx as nx, sympy as sp, itertools
x=sp.symbols('x')
def brute(l,n):
    V=list(itertools.product(range(3),range(3),range(n))); G=nx.Graph(); G.add_nodes_from(V)
    G.add_edges_from((a,b) for a,b in itertools.combinations(V,2) if sum(abs(p-q) for p,q in zip(a,b))>l)
    return sum(1 for _ in nx.find_cliques(G))
def formula(l,N):
    m=l-3; S=lambda j: sum(x**i for i in range(j)); t=x**m*S(m); u=sp.Matrix([S(m),S(m+1),S(m+2)]); W=sp.diag(4,4,1)
    A=sp.Matrix([[(1+x**2)**2,2*x*(1+x**2),x**2],[2*x*(1+x**2),3*x**2+x**4,x**3],[4*x**2,4*x**3,x**4]])
    M=sp.eye(3)-t*A; Q=sp.Poly(sp.expand(M.det()),x); P=sp.Poly(sp.expand((x*u.T*W*M.adjugate()*u)[0]),x)
    q=Q.all_coeffs()[::-1]; p=P.all_coeffs()[::-1]; a=[0]*(N+1)
    for n in range(1,N+1): a[n]=(p[n] if n<len(p) else 0)-sum(q[j]*a[n-j] for j in range(1,min(n,len(q)-1)+1))
    return a[1:],Q.degree(),sp.gcd(P,Q).degree()
for l in (7,8,9):
    N=15 if l==7 else 14
    f,d,g=formula(l,N); b=[brute(l,n) for n in range(1,N+1)]; print(l,f==b,b,'order',d,6*l-9,'gcd',g,flush=True)
print('l=1..6 small brute',{l:[brute(l,n) for n in range(1,(4 if l<3 else 7))] for l in range(1,7)})
from scipy.integrate import quad
q=lambda y: min(1,max(0,2*y/(1-y)-1)) if y<.5 else 1
print('p3',quad(lambda y:2*(1-y)*max(q(y),1-q(y)),0,1,points=[1/3,3/7,.5])[0],20/21)
