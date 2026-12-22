"""Symbolic re-derivation of the section 4 kernel sums and section 7 tail polynomials."""
import sympy as sp
from enumerate_limits import ROWS
D,x,t=sp.symbols('D x t')
# kernel sums by brute force over j at integer D, unordered genotype match at locus 2
for d in (4,5,6,7):
    K=lambda i,j:1+d*(i==j)
    def succ(a,b,c,e):   # locus-1 labels: left (a,b), right (c,e)
        s=0
        for j in range(d):
            for k in range(d):
                for (l,m) in {(j,k),(k,j)}: s+=K(a,j)*K(b,k)*K(c,l)*K(e,m)
        return s
    S=d*(d+3); Be=2*S*S-((d+1)**4+d-1); Bn=S*S+9*d*d-(2*(d+1)**2+d-2)
    assert succ(0,0,0,0)==Be and succ(0,1,0,1)==Bn==succ(0,1,1,0)
    assert sp.Rational(d*Be+2*d*(d-1)*Bn,16*d**8)==sp.Rational(2*d**4+11*d**3+28*d**2-30*d+5,16*d**6)
R=ROWS['U',2]; T=lambda j: sum(sp.Rational(c*v,16)*sp.ff(D,k) for k,r in R.items() for c,v in r.items() if c>=j)
G=lambda n: sum(sp.Rational(c*v,16)*c**n*sp.ff(D,k) for k,r in R.items() for c,v in r.items())
E=lambda e: sp.expand(sp.expand_func(e))
assert E(G(0)-D**5*(2*D-1))==0
assert sp.expand(E(G(1)-G(0))-(12*D**5+28*D**4-30*D**3+5*D**2))==0
for j in (3,4,6,8,16):
    P=E(T(j)); print(j,sp.Poly(sp.expand((5*P-D*sp.diff(P,D)).subs(D,x+4)),x).all_coeffs()[::-1])
S=[2,3,4,6,8,16]
for n in range(0,7):
    assert E(G(n)-G(0)-(2**n-1)*(G(1)-G(0))-sum((j**n-i**n-(j-i)*(2**n-1))*T(j) for i,j in zip(S,S[1:])))==0
print('section 4 and 7 identities ok')
print('leading 1/N ratio of (2): hap 2^(L-1), geno 4^(L-1):',[(sp.Rational(2*2**L,4),sp.Rational(8*4**L,32)) for L in (2,3,4)])
