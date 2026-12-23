"""Computer-assisted part of Theorem 7: beta/(beta+1)-g(beta) < c (beta+1)^-(beta+3) on [1,2].
On [p,q]: if w*=q/(q+1)-c(q+1)^-(q+3) does not overshoot at exponent p, then g>=w* on [p,q], and
w*>=beta/(beta+1)-c(beta+1)^-(beta+3) there. All in ball arithmetic (certify_dde.classify).
usage: certify_bound.py | certify_bound.py P Q CELLS C   (one interval with another constant, fractions as 6/5)"""
import sys
if sys.flags.optimize: sys.exit('refusing to run under -O')
from flint import arb, fmpq
import certify_dde as C
C.setup(60,30,32)
# exact value: beta=2, w=1/2 gives v(2)=1/2-(1-(1/2)^3)/3=5/24.  The cells alone do not notice a wrong sign in the integrator.
S=C.Sol(fmpq(2),fmpq(1,2)); S.step()
if not abs(S.at_int(2)-arb(5)/24)<arb(10)**-20: sys.exit('REJECTED: the integrator misses the exact value v(2)=5/24, it gives '+S.at_int(2).str(15))
print('integrator: exact value v(2)=5/24 met to 1e-20',flush=True)
def cells(p,q,n,c):
    k=0
    for i in range(n):
        a=p+(q-p)*fmpq(i,n); b=p+(q-p)*fmpq(i+1,n)
        w=arb(b)/(b+1)-arb(c)*(arb(b)+1)**(-(arb(b)+3))
        if a==1:                                            # g(1)=1/e
            if not w<1/arb(1).exp(): sys.exit('REJECTED: c=%s is too small in the first cell [%s,%s]'%(c,a,b))
        else:
            r=C.classify(a,w)
            if r[0]!=-1: sys.exit('REJECTED: c=%s not proved on the cell [%s,%s]: at exponent %s the gain w* %s'%(c,a,b,a,'overshoots' if r[0]==1 else 'is undecided'))
        k+=1
    print('proved on [%s,%s] with c=%s, %d cells'%(p,q,c,k),flush=True)
if len(sys.argv)>1:
    if len(sys.argv)!=5: sys.exit('usage: certify_bound.py | certify_bound.py P Q CELLS C')
    fr=lambda t: fmpq(*map(int,t.split('/')))
    cells(fr(sys.argv[1]),fr(sys.argv[2]),int(sys.argv[3]),fr(sys.argv[4])); sys.exit(0)
cells(fmpq(1),fmpq(3,2),400,fmpq(11,5))
cells(fmpq(3,2),fmpq(2),500,fmpq(1))
# cross-check of the paper proof (Theorem 7) at isolated beta >= 2: w* must be classified 'no overshoot',
# and beta/(beta+1) must overshoot for every beta >= 1
for i in range(0,61):
    b=fmpq(2)+fmpq(i,10)
    C.setup(60,30,32 if b<4 else 64)
    w=arb(b)/(b+1)-(arb(b)+1)**(-(arb(b)+3)); r=C.classify(b,w); assert r[0]==-1,(b,r[:2])
for i in range(1,61):
    b=fmpq(1)+fmpq(i,10); C.setup(60,30,32 if b<4 else 64); r=C.classify(b,arb(b)/(b+1)); assert r[0]==1,(b,r[:2])
print('isolated cross-checks passed')
