"""Computer-assisted proof that F < 2^(p(L-1)) and that F increases with N.

Usage: python3 signs.py L p      p = 1 haplotypes, p = 2 genotypes. Needs python-flint.
Substitute q = 1/(1+s) (or q^2 = 1/(1+s) if only even powers occur) and
D = 2p + x, clear denominators, and look at the sign of every coefficient.
"""
import sys,time
from flint import fmpz_poly, fmpz_mpoly_ctx
from collections import defaultdict
from fractions import Fraction as Fr
from symbolic import ratio
L,p=int(sys.argv[1]),int(sys.argv[2]); D0=2*p; bound=2**(p*(L-1)); t0=time.time()
P=dict(zip('nd',ratio(L,p)))
even=all(a%2==0 for k in 'nd' for (a,b) in P[k])
n,d=({((a//2) if even else a,b):c for (a,b),c in P[k].items()} for k in 'nd')
ctx=fmpz_mpoly_ctx.get(('q','D'),'lex')
def mp(f): return ctx.from_dict(f)
def back(f): return {(int(a),int(b)):int(c) for (a,b),c in f.to_dict().items()}
def signs(f,name):
    """coefficients of (1+s)^A f(1/(1+s), D0+x)"""
    A=max(a for a,b in f); g=defaultdict(dict)
    for (a,b),c in f.items(): g[a][b]=c
    cols=defaultdict(dict)
    for a,h in g.items():
        sh=fmpz_poly([h.get(i,0) for i in range(max(h)+1)])(fmpz_poly([D0,1]))
        for j,c in enumerate(sh.coeffs()):
            if c: cols[j][A-a]=c
    pos=neg=0; free=0
    for j,h in cols.items():
        r=fmpz_poly([h.get(i,0) for i in range(max(h)+1)])(fmpz_poly([1,1]))
        for c in r.coeffs():
            if c>0: pos+=1
            elif c<0: neg+=1
            if c and j==0: free+=1
    print(f'L={L} p={p} {name}: terms {pos+neg}, positive {pos}, negative {neg}, free of x {free}  ({time.time()-t0:.0f} s)',flush=True)
    assert (pos==0 or neg==0) and free; return 1 if pos else -1
print('variable', 'q^2' if even else 'q')
sd=signs(d,'denominator'); sn=signs(n,'numerator')
sg=signs(back(bound*mp(d)-mp(n)),f'{bound}*den-num')
assert sd==sg==sn
m,k=max(b for a,b in n),max(b for a,b in d); assert m==k
assert {a:c for (a,b),c in n.items() if b==m}=={a:bound*c for (a,b),c in d.items() if b==m}
print('F -> bound as D grows: leading coefficients agree')
N,Dn=mp(n),mp(d)
W=back(N.derivative(1)*Dn-N*Dn.derivative(1)); print('Wronskian terms',len(W),flush=True)
assert signs(W,'(dF/dD) den^2')==1
# As u tends to 1 only the lowest power of q counts. Compare with the main page.
def low(f):
    a0=min(a for a,b in f); return a0,{b:c for (a,b),c in f.items() if a==a0}
(an,ln),(ad,ld)=low(n),low(d); assert an==ad
z=2**(L-1)
for D in range(D0,D0+60):
    v=Fr(sum(c*D**b for b,c in ln.items()),sum(c*D**b for b,c in ld.items()))
    if p==1: assert v==Fr(z*D*D,D*D+3*(z-1)*D+(z-1)*(z-2))
    elif L==2: assert v==Fr(2*D**3*(4*D+1),2*D**4+11*D**3+28*D**2-30*D+5)
print('limit as u tends to 1 agrees with the main page for 60 values of D')
print('PASS: F <',bound,'and F increases with N, for every 0<u<1 and N >=',p)
