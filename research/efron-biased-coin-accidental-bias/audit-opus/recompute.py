"""Independent audit computations. Nothing imported from the author's folder."""
import itertools, sys
from fractions import Fraction as F
import numpy as np
import sympy as sp

p = sp.symbols('p')

def prob_up(s, pp, qq):           # chance the next sign is +1 from imbalance s
    return F(1,2) if s == 0 else (pp if s < 0 else qq)

# ---------- A. brute-force enumeration of every path, symbolic in p ----------
def brute_symbolic(n):
    """dict (i,j)-> polynomial E[T_i T_j]; and list of polynomial means.  1-based."""
    acc, mean, tot = {}, {}, {}
    for T in itertools.product((1,-1), repeat=n):
        s = z = a = b = 0
        for t in T:
            if s == 0: z += 1
            elif s*t < 0: a += 1      # toward balance
            else: b += 1
            s += t
        key = (z,a,b)
        tot[key] = tot.get(key,0)+1
        for i in range(n):
            d = mean.setdefault(i+1,{}); d[key] = d.get(key,0)+T[i]
            for j in range(i+1,n):
                d = acc.setdefault((i+1,j+1),{}); d[key] = d.get(key,0)+T[i]*T[j]
    q = sp.Poly(1-p,p,domain="QQ"); P = sp.Poly(p,p,domain="QQ")
    pw = {}
    def mono(k):
        if k not in pw:
            z,a,b = k; pw[k] = P**a*q**b*sp.Rational(1,2**z)
        return pw[k]
    ev = lambda d: sum((mono(k)*c for k,c in d.items() if c), sp.Poly(0,p,domain="QQ"))
    assert ev(tot) == sp.Poly(1,p,domain="QQ")
    return {k:ev(d) for k,d in acc.items()}, {k:ev(d) for k,d in mean.items()}

# ---------- B. forward recursion (carry signed mass), any numeric type ----------
def cov_forward(n, pfun):
    """pfun(k), k>=1: chance of moving toward 0 at distance k. Exact E T_iT_j."""
    def step(m, sign):
        out = {}
        for s,v in m.items():
            u = pfun(0)*0+F(1,2) if s == 0 else (pfun(-s) if s<0 else 1-pfun(s))
            if isinstance(v,float): u = float(u)
            out[s+1] = out.get(s+1,0)+v*u
            out[s-1] = out.get(s-1,0)+(v*(1-u))*sign
        return out
    M = [[None]*n for _ in range(n)]
    law = {0:pfun(0)*0+1}
    for i in range(n):
        M[i][i] = pfun(0)*0+1
        g = step(law,-1)              # carries T_i
        for j in range(i+1,n):
            h = step(g,-1)            # carries T_i T_j
            M[i][j] = M[j][i] = sum(h.values())
            g = step(g,1)
        law = step(law,1)
    return M

def ldl_psd(A):
    """exact symmetric elimination; returns (psd?, rank)"""
    A = [r[:] for r in A]; n = len(A); alive = list(range(n)); rank = 0
    while alive:
        piv = next((i for i in alive if A[i][i] != 0), None)
        if piv is None:
            return all(A[i][j]==0 for i in alive for j in alive), rank
        if A[piv][piv] < 0: return False, rank
        rank += 1; alive.remove(piv)
        for i in alive:
            c = A[i][piv]/A[piv][piv]
            if c:
                for j in alive: A[i][j] -= c*A[piv][j]
    return True, rank

def main():
    N = 14
    acc, mean = brute_symbolic(N)
    assert all(m.is_zero for m in mean.values())
    # interval-weight identity and formula (3), as polynomial identities in p
    a = sp.Poly(2*p-1,p,domain="QQ"); q = sp.Poly(1-p,p,domain="QQ"); P = sp.Poly(p,p,domain="QQ"); Z = sp.Poly(0,p,domain="QQ"); one = sp.Poly(1,p,domain="QQ")
    def aK(i,j):                                  # a*K, no division
        return a if i==j else -acc[i,j]
    # survival f_t and P(|S_m|=1), own recursions
    f = []; law = {1:one}
    for t in range(N+1):
        f.append(sum((v for k,v in law.items() if k>0), Z))
        new = {}
        for k,v in law.items():
            if k>0:
                new[k-1]=new.get(k-1,Z)+v*P; new[k+1]=new.get(k+1,Z)+v*q
        law = new
    mass1 = []; law = {0:one}
    for t in range(N+1):
        mass1.append(law.get(1,Z)); new={}
        for k,v in law.items():
            if k==0: new[1]=new.get(1,Z)+v
            else:
                new[k-1]=new.get(k-1,Z)+v*P; new[k+1]=new.get(k+1,Z)+v*q
        law=new
    m = {1:one, **{i:P*a*mass1[i-2] for i in range(2,N+1)}}
    aD = lambda i,j: aK(i,j)-(aK(i-1,j) if i>1 else Z)
    cnt = 0
    for i in range(1,N+1):
        for j in range(i+1,N+1):
            assert aD(i,j) == a*m[i]*f[j-i-1]; cnt += 1
    print('A1 formula (3) times a: polynomial identity for all p,', cnt, 'entries, n =', N)
    for n in range(2,N+1):
        w = {(i,j): aD(i,j)-(aD(i,j+1) if j<n else Z) for i in range(1,n+1) for j in range(i,n+1)}
        for r in range(1,n+1):
            for s in range(r,n+1):
                assert sum((w[i,j] for i in range(1,r+1) for j in range(s,n+1)), Z) == aK(r,s)
        for i in range(1,n+1):                   # parity expressions for the diagonal
            if i==n or i%2==0: e = a-(aK(i-1,i) if i>1 else Z)
            else: e = a-aK(i,i+1)
            assert w[i,i]==e
        for r in range(3,n,2):
            assert w[r,r]==w[r+1,r+1]
    print('A2 interval identity (2) and parity diagonal: polynomial identities, 2<=n<=',N)
    gap = aK(3,3)-aK(3,4)
    assert gap == 2*P*q*a
    print('A3 a(1-K_34) = 2pq(2p-1) as polynomials')
    # source Prop 3.1: 2x2 off-diagonal blocks constant
    for r in range(1,N,2):
        for s in range(r+2,N,2):
            assert len({acc[x,y].as_expr() for x in (r,r+1) for y in (s,s+1)})==1
    print('A4 off-diagonal 2x2 blocks constant (source Prop 3.1)')

    # ---------- exact PSD / rank tests ----------
    ps = [F(1,2),F(1001,2000),F(51,100),F(11,20),F(3,5),F(2,3),F(7,10),F(3,4),F(4,5),F(9,10),F(19,20),F(999,1000),F(1)]
    for pp in ps:
        qq,aa = 1-pp,2*pp-1
        big = cov_forward(24, lambda k,pp=pp:pp)
        for i in range(N):
            for j in range(i+1,N):
                assert big[i][j]==F(str(acc[i+1,j+1].eval(sp.Rational(pp.numerator,pp.denominator))))
        for n in list(range(2,17))+[23,24]:
            S = [r[:n] for r in big[:n]]
            A = [[(2*pp if i==j else 0)-S[i][j] for j in range(n)] for i in range(n)]
            ok,rk = ldl_psd(A); assert ok, (pp,n)
            if F(1,2)<pp<1: assert rk==n-1,(pp,n,rk)
            if pp==F(1,2): assert rk==0
            if pp==1: assert rk==n-n//2 if n%2==0 else rk==(n+1)//2,(n,rk)
            if n>=4:
                g = 2*pp*qq*aa
                # shift out the gap on the complement of (e1-e2)/sqrt2
                V = lambda i,j: (F(1,2) if i==j else -F(1,2)) if i<2 and j<2 else 0
                Bm = [[A[i][j]-g*((i==j)-V(i,j)) for j in range(n)] for i in range(n)]
                ok,r2 = ldl_psd(Bm); assert ok and r2<=n-2,(pp,n,r2)
                if F(1,2)<pp<1 and n in(4,5,6,15,16,24): mult = n-1-r2; print(f'   p={pp} n={n}: second eigenvalue multiplicity {mult}')
    print('B exact PSD, simplicity and second eigenvalue: passed for', len(ps), 'biases')

    # ---------- floats, large n ----------
    worst = 0; w2 = 0
    for pp in (0.5,0.500001,0.505,0.55,0.62,0.75,0.88,0.97,0.9999,1.0):
        n=160
        M = cov_float(n, lambda k:pp)
        for nn in (4,5,37,n):
            ev = np.linalg.eigvalsh(M[:nn,:nn])
            worst=max(worst,abs(ev[-1]-2*pp)); w2=max(w2,abs(ev[-2]-(2*pp-2*pp*(1-pp)*(2*pp-1))))
    print('C float n<=160: max errors for lambda_1, lambda_2:', worst, w2)

def cov_float(n, pf):
    N=n+2; size=2*N+1; up=np.empty(size)
    for x in range(size):
        s=x-N; up[x]=0.5 if s==0 else (pf(-s) if s<0 else 1-pf(s))
    dn=1-up
    def st(m,sg):
        o=np.zeros(size); o[1:]+=(m*up)[:-1]; o[:-1]+=sg*(m*dn)[1:]; return o
    law=np.zeros(size); law[N]=1; M=np.eye(n)
    for i in range(n):
        g=st(law,-1)
        for j in range(i+1,n):
            M[i,j]=M[j,i]=(g*(up-dn)).sum(); g=st(g,1)
        law=st(law,1)
    return M

if __name__=='__main__': main()
