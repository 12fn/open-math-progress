"""The ratio F = P_M/P_U as an explicit quotient of integer polynomials in q and D.

Needs python-flint. The linear equations from charges.py are solved over Q(q,D),
one class of states at a time. A class fixes, for each locus, the list of its
non-zero charges up to sign. The result is compared with separate exact
solutions at 18 points, among them the smallest populations.
"""
import time
from charges import *
import flint
ctx=flint.fmpz_mpoly_ctx.get(('q','D'),'lex'); q,D=ctx.gens()
t0=time.time(); one=ctx.constant(1); zero=ctx.constant(0)
class R:
    __slots__=('n','d')
    def __init__(s,n,d=None,red=True):
        if d is None: d=one
        if red:
            g=n.gcd(d) if n!=0 else d
            n=n//g; d=d//g
        s.n=n; s.d=d
    def __add__(a,b):
        if a.n==0: return b
        if b.n==0: return a
        g=a.d.gcd(b.d); u=b.d//g; return R(a.n*u+b.n*(a.d//g),a.d*u)
    def __neg__(a): return R(-a.n,a.d,False)
    def __sub__(a,b): return a+(-b)
    def __mul__(a,b):
        if a.n==0 or b.n==0: return R(zero)
        g=a.n.gcd(b.d); h=b.n.gcd(a.d)
        return R((a.n//g)*(b.n//h),(a.d//h)*(b.d//g),False)
    def inv(a): return R(a.d,a.n,False)
def coef(v,n,scheme):
    """transition weight as an element of Q(D)"""
    r=R(zero)
    for key,w in v.items():
        if scheme=='M':
            k,d=key,n; p=one*2**(n-key)
            for i in range(k): p=p*(D-2*i)
        else:
            k,d=key; p=one
            for i in range(k): p=p*(D-i)
        w=Fr(w); r=r+R(p*w.numerator, D**d*w.denominator)
    return r
def solveP(L,p,scheme):
    T=closure(L,p,scheme)
    cl=lambda s: tuple(sorted(tuple(sorted(tuple(sorted(-g[l]*e for g in s if g[l])) for e in (1,-1)))[0] for l in range(L)))
    classes=defaultdict(list)
    for s in T: classes[cl(s)].append(s)
    val={():R(one)}
    todo=sorted(classes.values(),key=lambda c:(lines(c[0]),len(c)))
    while todo:
        # a class is ready once everything outside it is solved
        for c in todo:
            if all(t in val or t in c for s in c for t in T[s]): break
        else: raise Exception('order')
        todo.remove(c)
        c=sorted(c,key=lambda s:-len(s)); ix={s:i for i,s in enumerate(c)}; n=len(c)
        A=[[R(zero)]*n for _ in c]; b=[R(zero)]*n
        for s in c:
            i=ix[s]; f=R(q**lines(s)); A[i][i]=R(one)
            for t,v in T[s].items():
                w=f*coef(v,len(s),scheme)
                if t in ix: A[i][ix[t]]=A[i][ix[t]]-w
                else: b[i]=b[i]+w*val[t]
        for i in range(n):
            pi=A[i][i].inv(); assert A[i][i].n!=0
            for j in range(i,n): A[i][j]=A[i][j]*pi
            b[i]=b[i]*pi
            for k in range(i+1,n):
                m=A[k][i]
                if m.n!=0:
                    for j in range(i,n): A[k][j]=A[k][j]-m*A[i][j]
                    b[k]=b[k]-m*b[i]
        for i in reversed(range(n)):
            for j in range(i+1,n): b[i]=b[i]-A[i][j]*b[j]
            val[c[i]]=b[i]
        print(scheme,'class of',n,'solved',round(time.time()-t0),'s',len(b[-1].n),len(b[-1].d),flush=True)
    return val[start(L,p)]
def ev(f,qv,Dv):
    r=Fr(0)
    for (a,b),c in f.to_dict().items(): r+=int(c)*qv**int(a)*Fr(Dv)**int(b)
    return r
def ratio(L,p):
    F=solveP(L,p,'M')*solveP(L,p,'U').inv()
    print('F has',len(F.n),'and',len(F.d),'terms, degrees in (q,D)',F.n.degrees(),F.d.degrees(),flush=True)
    TM,TU=closure(L,p,'M'),closure(L,p,'U'); k=0
    for N in (p,2,3,4,7,10**6):
        for qq in (Fr(1,10**6),Fr(1,3),Fr(999999,10**6)):
            ex=solve(TM,L,p,'M',N,qq)/solve(TU,L,p,'U',N,qq)
            assert ex==ev(F.n,qq,2*N)/ev(F.d,qq,2*N); k+=1
    print('symbolic F equals separate exact solutions at',k,'points',round(time.time()-t0),'s',flush=True)
    return tuple({(int(a),int(b)):int(c) for (a,b),c in x.to_dict().items()} for x in (F.n,F.d))
