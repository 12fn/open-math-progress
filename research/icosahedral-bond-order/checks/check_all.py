"""Standalone checker (Python standard library only, exact arithmetic) for every finite step in proof.md
except completeness of the six-set list, which classify_eigen.py and classify_minors.py establish separately.
Usage: python3 checks/check_all.py checks/certificate.json      exit code 0 iff everything holds."""
import json,sys
from fractions import Fraction as F
from itertools import combinations,permutations,product
from math import comb,prod
class Q5:                                   # p + q*sqrt5
    __slots__=('p','q')
    def __init__(s,p,q=0): s.p=F(p); s.q=F(q)
    def __add__(s,o): return Q5(s.p+o.p,s.q+o.q)
    def __sub__(s,o): return Q5(s.p-o.p,s.q-o.q)
    def __mul__(s,o): return Q5(s.p*o.p+5*s.q*o.q,s.p*o.q+s.q*o.p)
    def inv(s): n=s.p*s.p-5*s.q*s.q; return Q5(s.p/n,-s.q/n)
    def __eq__(s,o): return s.p==o.p and s.q==o.q
    def __hash__(s): return hash((s.p,s.q))
    def zero(s): return s.p==0 and s.q==0
    def pos(s):                             # > 0 ?
        if s.p>=0 and s.q>=0: return not s.zero()
        if s.p<=0 and s.q<=0: return False
        return (s.p*s.p>5*s.q*s.q)==(s.p>0)
ZERO,ONE=Q5(0),Q5(1)
def need(c,msg):
    if not c: print('FAIL:',msg); sys.exit(1)
def det(M):
    M=[r[:] for r in M]; n=len(M); d=ONE
    for c in range(n):
        p=next((r for r in range(c,n) if not M[r][c].zero()),None)
        if p is None: return ZERO
        if p!=c: M[p],M[c]=M[c],M[p]; d=ZERO-d
        d=d*M[c][c]; iv=M[c][c].inv()
        for r in range(c+1,n):
            f=M[r][c]*iv
            for k in range(c,n): M[r][k]=M[r][k]-f*M[c][k]
    return d
def solve3(A,s):
    d=det(A); iv=d.inv(); out=[]
    for j in range(3):
        B=[r[:] for r in A]
        for i in range(3): B[i][j]=s[i]
        out.append(det(B)*iv)
    return out
def parts(n,mx):
    if n==0: yield (); return
    for a in range(min(n,mx),0,-1):
        for r in parts(n-a,a): yield (a,)+r
val=lambda c: prod(x**x for x in c)         # 2^(nu*E): integers, so comparisons are exact
cert=json.load(open(sys.argv[1]))
num=lambda t: Q5(F(t[0],t[2]),F(t[1],t[2]))
# ---- 1. six-point sets: rank 3, positive semidefinite; extension lemma
need(len(cert['sets'])==6,'six sets expected'); profiles=set()
for S in cert['sets']:
    a,b=num(S['a']),num(S['b']); E={frozenset(e) for e in S['edges']}
    G=[[ONE if i==j else (a if frozenset((i,j)) in E else b) for j in range(6)] for i in range(6)]
    need((ONE-a).pos() and (a-b).pos() and not (ZERO-ONE-b).pos(),S['name']+': need -1<=b<a<1')
    for r in range(1,7):
        for T in combinations(range(6),r):
            d=det([[G[i][j] for j in T] for i in T])
            need(d.zero() if r>3 else (d.zero() or d.pos()),S['name']+': Gram matrix is not PSD of rank <=3')
    found=set(); 
    for five in combinations(range(6),5):
        B=next((B for B in combinations(five,3) if not det([[G[i][j] for j in B] for i in B]).zero()),None)
        need(B is not None,S['name']+': five coplanar vectors')
        for s in product((a,b),repeat=3):
            c=solve3([[G[i][j] for j in B] for i in B],list(s))
            nrm=ZERO
            for ci,si in zip(c,s): nrm=nrm+ci*si
            if not (nrm-ONE).zero(): continue
            v=[ZERO]*6
            for i in range(6):
                for ci,j in zip(c,B): v[i]=v[i]+ci*G[i][j]
            if all(v[i]==a or v[i]==b for i in five): found.add(tuple(v))
    new=[v for v in found if ONE not in v]              # value 1 with y_i means p = y_i
    ico=a==Q5(0,F(1,5)) and b==Q5(0,F(-1,5))
    if ico:
        want={tuple(ZERO-G[i][j] for j in range(6)) for i in range(6)}
        need(set(new)==want,S['name']+': extensions are not exactly the six antipodes')
    else: need(not new,S['name']+': unexpected extension')
    profiles.add((len(E),15-len(E)))
    print('ok  set %-38s extensions: %s'%(S['name'],'the six antipodes' if ico else 'none'))
# ---- 2. multiplicity caps
def least(items,total):                     # items = (weight,cost,max d): min total cost with given degree sum
    best={0:0}
    for w,g,mx in items:
        nb={}
        for t,c in best.items():
            for d in range(mx+1):
                u=t+w*d
                if u<=total and c+g(d)<nb.get(u,10**9): nb[u]=c+g(d)
        best=nb
    return best.get(total,10**9)
C2=lambda d:d*(d-1)//2
def seqs(n,s,cap,hi):                       # nonincreasing degree sequences with sum C(d,2) <= cap
    if n==0:
        if s==0: yield ()
        return
    for d in range(min(hi,s),-1,-1):
        if d*n<s: break
        if C2(d)<=cap:
            for r in seqs(n-1,s-d,cap-C2(d),d): yield (d,)+r
def oblique_ok(k,e):                        # True if the argument of Lemma 2 excludes e pairs at one angle != 90 deg
    B=k*(k-1)
    if least([(1,C2,k-1)]*k,2*e)>B: return True
    if k!=12: return False
    for d in seqs(12,2*e,B,11):             # deficiency argument of Lemma 2(ii)
        D=B-sum(map(C2,d)); ok=not any((2*e-x)%3==0 for x in range(D+1))
        if not ok:                          # a vertex of degree m has neighbour-degree sum <= 2(k-1)+m
            m=d[0]; ok=sum(sorted(d[1:])[:m])>2*(k-1)+m
        if not ok: return False
    return True
def line_max(k):                            # max weighted edges, all points paired up to one, lines C4-free
    L=(k+1)//2; w=[2]*(k//2)+[1]*(k%2); pr=list(combinations(range(L),2)); best=0
    for m in range(1<<len(pr)):
        nb=[0]*L; s=0
        for i,(x,y) in enumerate(pr):
            if m>>i&1: nb[x]|=1<<y; nb[y]|=1<<x; s+=w[x]*w[y]
        if s>best and all(bin(nb[x]&nb[y]).count('1')<=1 for x,y in pr): best=s
    return best
for k in range(5,13):
    cap=cert['caps'][str(k)]; nu=comb(k,2)
    for e in range(cap+1,nu+1): need(oblique_ok(k,e),'k=%d: %d equal oblique angles not excluded'%(k,e))
    if k>=8: need(line_max(k)+1<=cap,'k=%d: right-angle cap not implied by pairing up'%k)
    else:                                   # pure counting, integer points only
        for e in range(cap+1,nu+1):
            for ax in range(k//2+1):
                need(least([(2,lambda d:d*d-2*d,k-2)]*ax+[(1,C2,k-1)]*(k-2*ax),2*e)>2*(nu-ax),'k=%d: %d right angles not excluded'%(k,e))
print('ok  caps on the multiplicity of a single angle:',cert['caps'])
# ---- 3. partitions: everything allowed by the caps and by "top two <= nu-(k-6)" is below the maximum
for k in range(5,13):
    nu=comb(k,2); cap=cert['caps'][str(k)]; top=nu-max(k-6,0); T=tuple(cert['maxima'][str(k)]); need(sum(T)==nu,'k=%d: claimed maximum is not a partition'%k)
    tv=val(T); n=0
    def rest(a,b):                          # remaining parts <= b
        return parts(nu-a-b,b)
    for a in range(1,cap+1):
        for b in range(0,min(a,top-a,nu-a)+1):
            if b==0 and a<nu: continue
            if k>=7 and a+b==top: continue  # these are the exact case: X lies in the icosahedron
            # largest value is reached by a single remaining class when it fits; check all partitions up to size 10, else convexity bound
            r=nu-a-b
            if r<=30:
                for c in rest(a,b):
                    n+=1; v=val((a,b)+c)
                    need(v<tv or (k<7 and tuple(x for x in (a,b)+c if x)==T),'k=%d: partition %s is not below the claimed maximum'%(k,(a,b)+c))
            else:                           # parts <= b: x^x <= b^x
                n+=1; need(a**a*b**b*b**r<tv,'k=%d: crude bound fails at %s'%(k,(a,b)))
    print('ok  k=%d: %d partitions/bounds below %s'%(k,n,T))
# ---- 4. the icosahedron and all its subsets
phi=Q5(F(1,2),F(1,2)); m1=Q5(-1)
V=[]
for s in (ONE,m1):
    for t in (ONE,m1):
        V+=[(ZERO,s,t*phi),(s,t*phi,ZERO),(t*phi,ZERO,s)]
n2=ONE+phi*phi
def ip(u,v):
    x=ZERO
    for i in range(3): x=x+u[i]*v[i]
    return x*n2.inv()
r5=Q5(0,F(1,5)); col=[[None]*12 for _ in V]
for i in range(12):
    for j in range(12):
        x=ip(V[i],V[j]); need(x in (ONE,r5,ZERO-r5,m1),'icosahedron angle'); col[i][j]=[ONE,r5,ZERO-r5,m1].index(x)
cnt=lambda X:tuple(sum(col[i][j]==c for i,j in combinations(X,2)) for c in (1,2,3))
# symmetry group: colour-preserving permutations, generated by images of a basis
aut=[]
def ext(im):
    i=len(im)
    if i==12: aut.append(tuple(im)); return
    for x in range(12):
        if x not in im and all(col[i][j]==col[x][im[j]] for j in range(i)): ext(im+[x])
ext([]); need(len(aut)==120,'icosahedral group order')
for k in range(7,13):
    T=tuple(cert['maxima'][str(k)]); tv=val(T); best=[]
    for X in combinations(range(12),k):
        c=cnt(X); need(c[2]>=k-6,'antipodal count'); v=val(c)
        need(v<=tv,'k=%d: icosahedron subset beats the claimed maximum'%k)
        if v==tv: need(c[2]==k-6,'maximiser with extra antipodes'); best.append(frozenset(X))
    need(best,'k=%d: claimed maximum not attained'%k)
    orb={min(tuple(sorted(g[i] for i in X)) for g in aut) for X in best}
    need(len(orb)==cert['maximiser_classes'][str(k)],'k=%d: number of maximisers up to isometry is %d'%(k,len(orb)))
    print('ok  k=%d: maximum %s, classes of maximisers: %d, multiplicities %s'%(k,T,len(orb),sorted({cnt(X) for X in orb})))
# ---- 5. attainment for k = 4, 5, 6: regular tetrahedron; octahedron with and without one vertex
def tally(P):
    t={}
    for u,v in combinations(P,2): x=sum(i*j for i,j in zip(u,v)); t[x]=t.get(x,0)+1
    return sorted(t.values(),reverse=True)
octa=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
for k,P in ((4,[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]),(5,octa[:5]),(6,octa)):
    need(tally(P)==cert['maxima'][str(k)],'k=%d: claimed maximum not attained'%k); print('ok  k=%d: %s attained'%(k,tally(P)))
print('ALL CHECKS PASSED')
