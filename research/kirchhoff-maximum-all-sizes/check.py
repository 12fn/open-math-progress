"""Exact finite part of proof.md. Run through run.sh with assertions enabled."""
from fractions import Fraction as F
from pathlib import Path
from base.formula import star
from small import check_small


def balanced(h):
    return star(*((h-1+i)//3 for i in range(3)))[1]


def check_stars(winner):
    harm = [F(0)]
    for i in range(1,120):
        harm.append(harm[-1]+F(1,i))
    total = 0
    tight = None
    for m in range(8,120):
        n = 4*m-6
        def longitudinal(x):
            return x*(8*(x-1)**2+(2*x-1)*(n-4*x+2)*harm[x-1])
        fs = [longitudinal(x) for x in range(1,m)]
        for x in range(1,m//3+1):
            for y in range(x,(m-x)//2+1):
                z = m-x-y
                if z-x <= 1:
                    continue
                total += 1
                a,b,c = 4*x-2,4*y-2,4*z-2
                p = a*b+a*c+b*c
                M = 1+x*y*z
                B = F(2*p*M,3)
                L = (fs[x-1]+fs[y-1]+fs[z-1]
                     + F(n*n,8*(M-1))*(x*harm[x-1]+y*harm[y-1]+z*harm[z-1]))
                trace = F((2*(x*x+y*y+z*z)-m)*M,2*(M-1)) + m-3
                Q = F((p*m+3*(a*b*z+a*c*y+b*c*x))*M,36*(M-1))
                upper = B+L+n*trace+Q
                assert upper < winner[m-2], (x,y,z,upper)
                if m <= 24:
                    assert star(x-1,y-1,z-1)[1] <= upper, ('bound below true value',x,y,z)
                tight = max(tight or (0,), (upper/winner[m-2], (x,y,z)))
    assert total == 47267
    print('Unbalanced triples',total,'worst ratio below',
          1+(10**7*tight[0])//1,'/ 10000000 at shifted lengths',tight[1])


def check_multi(winner):
    rows = [tuple(map(int,line.split())) for line in Path('bounds.txt').read_text().splitlines()]
    assert [h for h,v in rows] == list(range(6,121))
    for h,v in rows:
        assert 0 < v < winner[h], (h,v)
    ratio,h = max((v/winner[h], h) for h,v in rows)
    print('Multiple nodes',len(rows),'sizes, worst ratio below',
          1+(10**7*ratio)//1,'/ 10000000 at h',h)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable Python assertions')
    check_small(star)
    winner = {h:balanced(h) for h in range(6,121)}
    check_stars(winner)
    check_multi(winner)
    print('All strict comparisons verified')
