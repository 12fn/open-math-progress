"""Exact hand examples, using one-based item sets and both reference orders."""
from fractions import Fraction as Q


def costs(s, d, weight=lambda i: 1):
    items = list(range(1, len(s)+1))
    rank = dict(zip(items, s))
    final = sorted(items, key=rank.get)

    def evaluate(start, end):
        k = r = t = 0
        for i in items:
            a = start.index(i)
            b = end.index(i)
            gained = set(end[:b]) - set(start[:a])
            lost = set(start[:a]) - set(end[:b])

            def bill(others):
                return sum(weight(i)*weight(j)*d(i, j) for j in others)

            k += bill(gained)
            r += abs(bill(gained) - bill(lost))
            t += bill(end[min(a,b):max(a,b)+1])
        return k, r, t

    direct = evaluate(items, final)
    fixed = evaluate(items, list(s))
    moved = evaluate(final, items)
    assert moved[:2] == direct[:2]
    return direct, fixed, moved


def split(group, cross, within=1):
    return lambda i, j: (0 if i == j else within if (i in group) == (j in group) else cross)


def run():
    six = (6,3,2,5,4,1)
    d = split({1,3,5}, 101)
    assert costs(six, d) == ((711,614,1014),)*3
    assert costs(six, d, lambda i: Q(4,5) if i in (1,6) else 1)[0][:2] == (Q(14826,25), Q(13492,25))
    assert costs(six, split({1,3,5}, 5))[0][:2] == (39,38)
    assert costs((2,3,4,1), split({1},5))[0:2] == ((7,14,18),(15,30,22))
    assert costs((3,1,4,2), split({1,2},5)) == ((7,14,22),(15,30,22),(7,14,14))
    a, b, c = costs((2,4,5,1,3), split({1,3,4},21))
    assert (a[0], a[2], c[2]) == (45,130,150)
    a, b, c = costs((2,4,1,5,3), split({1,2,4},20))
    assert (a[0], a[2], b[2]) == (80,103,46)
    for w in (1,4,5,100):
        a, _, _ = costs((2,4,1,3), split({},1), lambda i: w if i in (2,3) else 1)
        assert (a[0], a[2]) == (w*w+2*w, 6*w)
    a, _, _ = costs((2,4,1,3), lambda i,j: 5 if {i,j} == {2,3} else int(i != j))
    assert (a[0], a[2]) == (7,6)
    for e in (0,Q(1,10000),1):
        a = costs((3,2,1), split({2},1,e))[0]
        assert (a[0],a[2]) == (2+e,2+2*e)
        a = costs((2,3,1), split({1},1,e))[0]
        assert (a[0],a[2]) == (1+e,3+e)
        for n in range(3,12):
            a,b,_ = costs([n]+list(range(1,n)), split({n},1,e))
            assert (a[0],b[0]) == (1+(n-2)*e,n-1)
            assert (a[1],b[1],a[2]) == (2*a[0],2*b[0],3+(2*n-5)*e)
            if n >= 4:
                a = costs([3,1,4,2]+list(range(5,n+1)), split({3,4},1,e))[0]
                assert (a[0],a[2]) == (1+2*e,4+2*e)
    print('PASS prefix and slot examples, both inverse readings, weights and sharpness families')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
