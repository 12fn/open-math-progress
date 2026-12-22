"""Exact re-check of every numerical inequality in proof.md sections 3 and 4.
Each is evaluated at the threshold and on a long grid; monotonicity beyond is argued in AUDIT.md."""
from fractions import Fraction as F
from math import log
Hn = [F(0)]
for i in range(1, 1501): Hn.append(Hn[-1]+F(1, i))
tight = {}
def ck(name, lhs, rhs, strict=False):
    assert lhs < rhs or (lhs == rhs and not strict), (name, float(lhs), float(rhs))
    r = float(F(lhs)/F(rhs)) if rhs else 0
    tight[name] = max(tight.get(name, 0), r)
for s in range(120, 1501): ck('H_s<=s/20', Hn[s], F(s, 20))
for k in range(1, 1500): ck('(k+2)H_k/k nondecreasing', F(k+2, k)*Hn[k], F(k+3, k+1)*Hn[k+1])
for H in list(range(120, 400))+[1000, 1400]:
    n = 4*H+6; h3 = H+3
    ck('sec3 final', F(H, 4)+F(13*H, 3)+14+F(9, 8)*(H+2)*F(H, 20)+F(9, 8*H)*(H*H+F(11*H, 2)), F(H*H, 9), True)
    ck('sec3 cubic gap', F(H*H, 9), F(h3**3-(H+2)**3, 27))
    ck('sec3 K* loss', F(h3, 9)+(F(h3, 3)**3+1)/H**2, F(H, 4))
    a, b, c = H//3, (H+1)//3, (H+2)//3
    M = 1+(a+1)*(b+1)*(c+1); t = F(h3, 3)
    ck('M* low', t**3-t/3, M); ck('M* high', M, t**3+1)
    N = [4*x+2 for x in (a, b, c)]; P = N[0]*N[1]+N[0]*N[2]+N[1]*N[2]
    ck('P* low', F(n*n, 3)-F(16, 3), P)
    ck('K*/D0', t**3-F(H, 4), F(2, 3)*M*P/F(2*n*n, 9))
    for q in range(2, H, 7):
        X = H-q-1
        ck('(5)', F((H+4-q)**3, 27)+1+9*(q-1)+4*X+F(H, 3)+2*q, F((H+2)**3, 27)+F(13*H, 3)+14)
def FF(x, n): return x*(8*(x-1)**2+(2*x-1)*(n-4*x+2)*Hn[x-1])
for m in list(range(120, 200))+[400, 1000]:
    n = 4*m-6
    for x in range(2, m, 1 if m < 130 else 13):
        d2 = FF(x+1, n)-2*FF(x, n)+FF(x-1, n)
        assert d2 == 8*x-24-F(2, x)+(6+F(1, x))*n+(4*n+16-48*x)*Hn[x-1]
        ck('second difference bound', d2, (4*Hn[m]+7)*n)
    ck('(8)', n*(2*Hn[m]+F(7, 2)), F(m**3, 200), True)
    ck('n/m', F(79, 20), F(n, m))
    h = m-2; bx = [(h-1+i)//3+1 for i in range(3)]; Vs = sum((x-F(m, 3))**2 for x in bx)
    Ps = F(n*n, 3)-8*Vs; ck('P*>=26/5 m^2', F(26, 5)*m*m, Ps); Ms = 1+bx[0]*bx[1]*bx[2]
    ck('near loss', 96*Hn[m]+64*m, F(m**3, 200)); ck('far loss', 6*m*m*Hn[m]+64*m, m**3, True)
    ck('near trace', F(8, 9)+F(8, 3*289)+F(12, m), 1, True); ck('near Q', F(4, 27)*(F(6, m)+1+F(6, 5)), F(1, 3))
    ck('far trace', 4*(F(2, 9)+F(4, 9)+F(3, m)), 3); ck('far Q', F(4, 27)*(4+F(6, m)), 1)
    ck('V<=m^2/289', F(m*m, 300)+F(2, 3), F(m*m, 289))
    if m < 135:
        for x in range(1, m//3+1):
            for y in range(x, (m-x)//2+1):
                z = m-x-y
                if z-x <= 1: continue
                V = sum((u-F(m, 3))**2 for u in (x, y, z)); D = V-Vs; Mm = 1+x*y*z
                ck('D>=2', 2, D); P = F(n*n, 3)-8*V
                N = [4*u-2 for u in (x, y, z)]; assert P == N[0]*N[1]+N[0]*N[2]+N[1]*N[2]
                gap = F(2, 3)*(Ps*Ms-P*Mm)
                if D <= F(m*m, 300):
                    ck('near V', V, F(m*m, 289)); ck('near V 4D/3', V, F(4, 3)*D); ck('near x', F(m, 4), x); ck('near z', z, F(2*m, 5))
                    ck('near M gap', F(3, 20)*m*D, Ms-Mm); ck('near M', F(9, 250)*m**3, Mm); ck('near B gap', F(7, 10)*m**3*D, gap, True)
                else:
                    ck('far V', V, F(2, 3)*m*m); ck('far M gap', m*D/20, Ms-Mm); ck('far B gap', m**3*D/6, gap, True)
                dF = sum(FF(u, n) for u in (x, y, z))-sum(FF(u, n) for u in bx)
                ck('(8) actual', dF, F(m**3)*D/200, True)
ck('near end', F(4, 3)+F(1, 200), (F(7, 10)-F(1, 200))*2, True); ck('far end', 5, (F(1, 6)-F(1, 200))*48, True)
ck('mD slack near', F(3, 20)*240, (F(1, 6)-F(4, 3*119))*240-F(2, 27))
for k, v in sorted(tight.items(), key=lambda z: -z[1]): print(f'{v:.5f}  {k}')
