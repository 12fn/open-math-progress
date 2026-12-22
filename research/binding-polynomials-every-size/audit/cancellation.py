"""Independent finite-field stress test, supplemental to the paper argument."""
from random import Random
from itertools import product
from math import isqrt

P=1000003
def mul(xs):
    v=1
    for x in xs:
        v=v*x%P
    return v

def div(a,b):
    return a*pow(b,-1,P)%P

def elementary(xs):
    out=[1]
    for x in xs:
        out.append(0)
        for k in range(len(out)-1,0,-1):
            out[k]=(out[k]+x*out[k-1])%P
    return out

def test(L,H):
    random=Random(5000*L+H)
    def unit():
        return random.randrange(1,P)
    def units(n):
        return [unit() for _ in range(n)]
    rows=[range(u*L,(u+1)*L) for u in range(5)]
    cols=[range(u*H,(u+1)*H) for u in range(5)]
    n,m=5*L,5*H
    K=range(4)
    # Sample a nonsingular point of the fourth-root parameter cover in the
    # sense of nonzero entries, with a specified proportionality lambda.
    B=[units(4) for _ in K]
    lam=unit()
    r,c=units(n),units(m)
    for i in K:
        r[i]=mul(B[i])
        c[i]=div(mul(B[k][i] for k in K),lam)
    c[-1]=div(mul(r),mul(c[:-1]))
    assert mul(c)==mul(r)
    while True:
        g,h=units(n),units(m)
        if any(len(set(xs))!=len(xs) for xs in (g,h,[x*y%P for x,y in zip(g,r)],
                                               [x*y%P for x,y in zip(h,c)])):
            continue
        terms=[0,0]
        for i,j in product(range(2),range(2,4)):
            terms[(i+j)%2]+=mul([g[i],h[i],g[j],h[j],B[i][i],B[i][j],B[j][i],B[j][j]])
        if mul(terms):
            rhs=div(-terms[1],terms[0])
            z=pow(rhs,(P+1)//4,P)
            if z*z%P==rhs and rhs!=1:
                break
    def build(zeta):
        # All off-diagonals start random. Correct protected products first,
        # then one reference entry per noncentral group for the balance.
        w=[units(m) for _ in range(n)]
        for u in range(1,5):
            for a in [0,2]:
                j=cols[u][-1]
                w[a+1][j]=div(mul(w[a][k] for k in cols[u]),
                               mul(w[a+1][k] for k in cols[u][:-1]))
                i=rows[u][-1]
                w[i][a+1]=div(mul(w[k][a] for k in rows[u]),
                               mul(w[k][a+1] for k in rows[u][:-1]))
        def residuals(u):
            rt=[div(r[i],mul(w[i][j] for j in range(m) if j//H!=u)) for i in rows[u]]
            ct=[div(c[j],mul(w[i][j] for i in range(n) if i//L!=u)) for j in cols[u]]
            return rt,ct
        for u in range(1,5):
            rt,ct=residuals(u)
            i=rows[u][-1]
            w[i][H-1]=w[i][H-1]*div(mul(rt),mul(ct))%P
        for i in rows[0]:
            for j in cols[0]:
                w[i][j]=B[i][j] if i<4 and j<4 else 1
        for i,j in [(0,2),(0,3),(1,2),(1,3)]:
            w[i][j]=w[i][j]*pow(zeta,1 if (i+j)%2==0 else -1,P)%P
        for u in range(5):
            rt,ct=residuals(u)
            assert mul(rt)==mul(ct)
            R,C=rows[u],cols[u]
            for i,a in zip(R[:-1],rt):
                w[i][C[-1]]=div(a,mul(w[i][j] for j in C[:-1]))
            for j,b in zip(C,ct):
                w[R[-1]][j]=div(b,mul(w[i][j] for i in R[:-1]))
        assert [mul(row) for row in w]==r and [mul(col) for col in zip(*w)]==c
        for a in [0,2]:
            assert w[a][H-1]==w[a+1][H-1] and w[L-1][a]==w[L-1][a+1]
        return w

    def evaluate(w):
        # For each full-group pattern, remove its nonzero common factor.
        # Do not use the four-term identity. Iterate through all 32 active
        # selections and the 4 reference row/column inclusion patterns.
        # Sum every neutral subset via elementary symmetric coefficients.
        nr,nc=range(10,L-1),range(10,H-1)
        assert all(w[i][j]==1 for i in nr for j in nc)
        bad=0
        for full in range(16):
            S=[u for u in range(1,5) if (full>>(u-1))&1]
            a=[g[i]*mul(w[i][j] for u in S for j in cols[u])%P for i in rows[0]]
            b=[h[j]*mul(w[i][j] for u in S for i in rows[u])%P for j in cols[0]]
            totals=[[0]*(H-9) for _ in range(L-9)]
            for t in range(32):
                active=[2*i+((t>>i)&1) for i in range(5)]
                for x,y in product([0,1],repeat=2):
                    I=active+[L-1]*x
                    J=active+[H-1]*y
                    const=mul([a[i] for i in I]+[b[j] for j in J]+[w[i][j] for i in I for j in J])
                    er=elementary(a[i]*mul(w[i][j] for j in J)%P for i in nr)
                    ec=elementary(b[j]*mul(w[i][j] for i in I)%P for j in nc)
                    for i,v in enumerate(er,x):
                        row=totals[i]
                        z0=const*v%P
                        for j,u in enumerate(ec,y):
                            row[j]+=z0*u
            bad+=sum(bool(v%P) for row in totals for v in row)
        return bad
    first,second=build(z),build(z)
    assert first!=second
    failures=[evaluate(w) for w in (first,second)]
    assert failures==[0,0]
    control=evaluate(build(1))
    assert control>0
    print((n,m),'z',z,'nonzero subtotals of',16*(L-9)*(H-9),
          'at two points',failures,'control z=1',control,flush=True)

if __name__=='__main__':
    assert all(P%k for k in range(2,isqrt(P)+1))
    if not __debug__:
        raise RuntimeError('Assertions are required')
    for sizes in [(50,50),(48,53),(48,48),(51,48)]:
        test(*sizes)
