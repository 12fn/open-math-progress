"""Independent float re-evaluation of the star part of the finite certificate (own code, own formula (12))."""
from cata import balanced
def arm(l, M, n):                       # O(l) tridiagonal: L, trG, G00, (G^2)00, U
    e = (l+1)/(M-1); U = l+1+e; m = 2*l+1
    p = [((l-j//2) if j % 2 == 0 else j//2+1+e)/U for j in range(2*l)]
    L = sum(2*(2*l-j)*(n-2*(2*l-j))/(2*p[j]) for j in range(2*l))
    d = [(2/U if j % 2 == 0 else 0)+(p[j-1] if j else 0)+(p[j] if j < 2*l else 0) for j in range(m)]
    a = d[:]; b = d[:]                  # Schur pivots from the left and from the right
    for j in range(1, m): a[j] -= p[j-1]**2/a[j-1]
    for j in range(m-2, -1, -1): b[j] -= p[j]**2/b[j+1]
    tr = sum(1/(a[j]+b[j]-d[j]) for j in range(m))
    col = [1/b[0]]
    for j in range(1, m): col.append(col[-1]*p[j-1]/b[j])
    return L, tr, col[0], sum(x*x for x in col), U
def both(x3):
    ls = [x-1 for x in x3]; n = 4*sum(ls)+6; M = 1+x3[0]*x3[1]*x3[2]
    A = [arm(l, M, n) for l in ls]; N = [4*l+2 for l in ls]
    r = [2*a[2] for a in A]; T = 3*M+sum(r)
    K = sum(a[0]+n*(a[1]-2*a[3]/T) for a in A); P = 0; Q = 0
    for i in range(3):
        for j in range(i):
            s = r[i]+r[j]; D = M+s/2; K += N[i]*N[j]*(D-D*D/T-s/4); P += N[i]*N[j]
            Q += N[i]*N[j]*(A[i][4]+A[j][4]+4*A[3-i-j][4])/36
    base = 2*M*P/3+sum(a[0] for a in A)
    up_loose = base+Q+n*sum((2*l+1)*a[4]/2+l for l, a in zip(ls, A))
    return K, base, up_loose
if __name__ == '__main__':
    from fractions import Fraction
    from cata import index, star_system
    for t in ((2, 3, 5), (1, 4, 4), (1, 1, 7)):
        assert abs(both(t)[0]/float(index(star_system(*[x-1 for x in t]))[1])-1) < 1e-11
    cnt = 0; worst = (0,); wk = (0,)
    for m in range(8, 141):
        w = both([x+1 for x in balanced(m-2)])[0]
        for x in range(1, m//3+1):
            for y in range(x, (m-x)//2+1):
                z = m-x-y
                if z-x <= 1: continue
                cnt += m < 120; K, lo, up = both((x, y, z)); assert lo <= K <= up < w, (x, y, z)
                worst = max(worst, (up/w, (x, y, z))); wk = max(wk, (K/w, (x, y, z)))
    print('triples with m<120:', cnt, '; also checked m=120..140; worst upper/balanced', worst, 'worst true ratio', wk)
