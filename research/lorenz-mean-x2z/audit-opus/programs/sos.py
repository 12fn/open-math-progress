# referee's own exact check of the certificates: python-flint fmpq_mpoly, Sylvester via fraction-free LDL
import sys,json
from fractions import Fraction as Fr
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx,Ordering
C=fmpq_mpoly_ctx.get(('X','Y','Z','q'),Ordering.lex)
X,Y,Z,q=C.gens()
def Q(s): f=Fr(s); return fmpq(f.numerator,f.denominator)
def P(ts,three=False):
    d={}
    for t in ts:
        e=tuple(t[:-1])+((0,) if three else ()); assert len(e)==4; d[e]=d.get(e,fmpq(0))+Q(t[-1])
    return C.from_dict(d)
be=fmpq(8,3)
iv=[]
for n in 'ABCDEFGHIJ':
    c=json.load(open(sys.argv[1]+'/%s.json'%n)); q0,q1,N=Q(c['q0']),Q(c['q1']),c['N']
    V=P(c['V'])
    LV=V.derivative(0)*(10*(Y-X))+V.derivative(1)*((q+1)*X-Y-q*X*Z)+V.derivative(2)*(be*(X*Y-Z))
    lhs=(q*(1-X**2*Z))/q1-LV
    t=(q-q0)/(q1-q0); S=C.from_dict({}); from math import comb
    idx=set(); sp={}; mineig=[]
    for b in c['blocks']:
        F=[P(f,True) for f in b['basis']]; m=len(F); g=b['gram']
        G=[[Q(g[min(i,j)][abs(i-j)]) for j in range(m)] for i in range(m)]
        # PD: all leading minors via LDL
        A=[r[:] for r in G]
        for k in range(m):
            assert A[k][k]>0
            for i in range(k+1,m):
                f=A[i][k]/A[k][k]
                for j in range(m): A[i][j]-=f*A[k][j]
        s=C.from_dict({})
        for i in range(m): s+= F[i]*sum((G[i][j]*F[j] for j in range(m)),C.from_dict({}))
        i=b['i']; assert 0<=i<=N; idx.add(i); S+=comb(N,i)*t**i*(1-t)**(N-i)*s; sp.setdefault(i,[]).extend(F)
        for f in F:
            assert f(1,1,1,0)==0 and f(-1,-1,1,0)==0
    assert lhs==S, n
    # span test by rank
    def inspan(fs,targets):
        fs=[f.to_dict() for f in fs]; ts=[f.to_dict() for f in targets]
        mons=sorted(set(k for f in fs+ts for k in f))
        M=lambda L: fmpq_mat(len(L),len(mons),[f.get(k,fmpq(0)) for f in L for k in mons])
        return M(fs).rank()==M(fs+ts).rank()
    T1=[(X-Y)**2,(Z-1)**2,(X**2-1)**2]; T2=T1[:2]+[X**2-1]
    r={i:(inspan(sp[i],T1) or inspan(sp[i],T2)) for i in sp}
    print(n,1+q0,1+q1,'N',N,'identity ok; span ok at i:',[i for i in r if r[i]],flush=True); iv.append((q0,q1))
    assert r[N] and (q0==0 or r[0])
assert iv[0][0]==0 and all(iv[k][1]>=iv[k+1][0] for k in range(9)) and iv[-1][1]==fmpq(69,2); print('cover r in (1,',1+iv[-1][1],']')
