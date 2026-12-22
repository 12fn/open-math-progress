"""Second check via integer counts, compared with check.py's full games."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import runpy

def distributions(last):
    # Weights have common denominator k!. Index is number of rounds.
    old, cur = [], [1]
    yield cur
    for k in range(1, last+1):
        nxt = [0]*(k+1)
        for t, w in enumerate(cur):
            nxt[t+1] += w
        for t, w in enumerate(old):
            nxt[t+1] += (k-1)**2*w
        assert sum(nxt) == factorial(k)
        assert not any(nxt[:(k+1)//2]) and nxt[k] == 1
        old, cur = cur, nxt
        yield cur

def evaluate(weights, s, trunk):
    normal = score = 0
    for t, w in enumerate(weights):
        x = max(0, s+1-t) if trunk else s-t
        normal += w*((x>0)-(x<0))
        score += w*x
    return Q(normal, sum(weights)), Q(score, sum(weights))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    raw = runpy.run_path(str(Path(__file__).with_name('check.py')))
    tested = 0
    for k, w in enumerate(distributions(152)):
        if k <= 9:
            for r in range(7):
                for trunk in (False,True):
                    g = raw['fan'](k,r,trunk)
                    actual = raw['play'](*raw['grounded'](g))
                    assert evaluate(w,k-r,trunk) == actual
                    tested += 1
        if k in (16,18,151):
            r = k//2-1
            normal, score = evaluate(w,k-r,False)
            print('ground', k, r, 'CGT', Q(k,2)-r, 'EVn', normal, 'EVs', score)
            if k in (16,18):
                assert raw['triple'](raw['fan'](k,r,False)) == (1, normal, score)
            if k == 151:
                assert normal < 0 and score < 0
        if k>=2:
            assert evaluate(w,k-1,True)[0] == 1-Q(1,factorial(k))
        if k%2:
            assert evaluate(w,k-(k+1)//2,True) == (0,0)
    print(tested, 'small games agree in both conventions. Family checks through k=152 OK.')
