"""Direct demand paging, physical slots, no symmetry reduction."""
# A pages 0,1,2. B pages 3,4,5. Dedicated A,A,B then shared,shared.
block = '52014351201234532014531201254352012435201234532012453201254352012043501234532012045301254'
rename = (0, 1, 2, 4, 3, 5)
start = (0, 1, 3, 2, 4)


def slots(p):
    return (0, 1, 3, 4) if p < 3 else (2, 3, 4)


def moves(c, p):
    if p in c:
        yield c
    else:
        for i in slots(p):
            yield c[:i] + (p,) + c[i+1:]


def follow(word):
    # With one missing page the next miss specifies what to evict.
    c = start
    for p, q in zip(word, word[1:] + [word[0]]):
        assert p not in c and q in c
        i = c.index(q)
        assert i in slots(p)
        c = c[:i] + (p,) + c[i+1:]
    assert c == start


def advance(cost, word):
    for p in word:
        best = {}
        for c, v in cost.items():
            w = v + (p not in c)
            for d in moves(c, p):
                if d not in best or best[d] > w:
                    best[d] = w
        cost = best
    return cost


if __name__ == '__main__':
    half = list(map(int, block))
    assert len(half) == 89
    period = half + [rename[p] for p in half]
    follow(period)
    once = advance({(-1,)*5: 0}, period)
    twice = advance(once, period)
    assert len(once) == 496 and min(once.values()) == 40
    assert once.keys() == twice.keys()
    assert min(twice[c]-once[c] for c in once) == 36
    print('PASS 178 legal misses, 496 endpoints, minimum 40, increase >= 36')
