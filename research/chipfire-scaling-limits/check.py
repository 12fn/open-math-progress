"""Finite tests only. Uses Python integers, including for decimal enclosures."""
from collections import Counter, deque
from random import Random


def play(mass, mode):
    """Raw game on (x,y), one legal firing at a time. No row assumptions."""
    chips, fired = Counter(), Counter()
    ready = deque()
    rng = Random(1781 + mass)
    if mass:
        chips[0, 0] = mass
    if mass >= 2:
        ready.append((0, 0))
    while ready:
        if mode == 'shuffle':
            ready.rotate(rng.randrange(len(ready)))
        x, y = v = ready.popleft() if mode == 'queue' else ready.pop()
        assert chips[v] >= 2
        chips[v] -= 2
        fired[v] += 1
        if chips[v] >= 2:
            ready.append(v)
        for w in ((x+1, y), (x, y+1)):
            chips[w] += 1
            if chips[w] == 2:
                ready.append(w)
    assert all(c in (0, 1) for c in chips.values())
    assert sum(chips.values()) == mass
    return dict(fired), set(chips), {v for v in chips if chips[v]}


def all_schedules(mass):
    """Explore all possible next moves. Merge identical chip configurations."""
    from functools import lru_cache

    @lru_cache(None)
    def paths(state):
        result = set()
        for (x,y), c in state:
            if c < 2:
                continue
            after = Counter(dict(state))
            after[x,y] -= 2
            after[x+1,y] += 1
            after[x,y+1] += 1
            for end, moves, height in paths(tuple(sorted((+after).items()))):
                result.add((end,moves+1,height))
        if not result:
            height = max((x+y+1 for (x,y),c in state), default=0)
            result.add((state,0,height))
        return result

    results = paths((((0,0),mass),) if mass else ())
    assert len(results) == 1
    end,moves,height = results.pop()
    assert all(c == 1 for site,c in end)
    assert set(dict(end)) == play(mass,'queue')[2]
    return height,moves


def rows(mass, compare=False):
    """Independent recurrence on signed distance, trimming unused sites."""
    u = {0: mass//2} if mass >= 2 else {}
    r = total = 0
    fired, visited, settled = {}, set(), set()
    if compare and mass:
        visited.add((0, 0))
        if mass % 2:
            settled.add((0, 0))
    centers = []
    while u:
        assert all(u[d] == u[-d] for d in u)
        assert all(u[d] > u.get(d+2, 0) for d in u if d >= 0)
        if r % 2 == 0:
            centers.append(u[0])
        total += sum(u.values())
        arrivals = Counter()
        for d, v in u.items():
            if compare:
                fired[(r-d)//2, (r+d)//2] = v
            arrivals[d-1] += v
            arrivals[d+1] += v
        r += 1
        if compare:
            for d, v in arrivals.items():
                site = (r-d)//2, (r+d)//2
                visited.add(site)
                if v % 2:
                    settled.add(site)
        u = {d: v//2 for d, v in arrivals.items() if v >= 2}
    height = r + int(mass > 0)
    if mass >= 2:
        assert height == 2*len(centers)
        assert all(height <= 2*(j+c) for j,c in enumerate(centers))
    if compare:
        for mode in ('queue', 'stack', 'shuffle'):
            assert play(mass, mode) == (fired, visited, settled)
        assert {x+y for x,y in visited} == set(range(height))
        assert sum(x+y for x,y in settled) == 2*total
        assert sum((x-y)**2 for x,y in settled) == 2*total
        if mass == 4:
            assert {x+y for x,y in settled} == {2,3}
    assert mass**2 <= 2*height**3 <= 9*mass**2
    assert (4*total)**3 <= 27*mass**5
    if mass >= 2:
        assert (8*total)**3 >= mass**5
    # Both inequalities (5), with positive denominators cleared.
    assert (90*total+20*mass)**3 >= (9*mass)**3 * (3*mass)**2
    assert 4*(150*height*mass-65*mass-240*total)**3 >= (18*mass)**3 * (15*mass)**2
    return height, total


def tests_for_comparison():
    # Includes negative values, both grid parities and nonzero affine shifts.
    count = 0
    for k in range(-10, 11):
        for kind in (0, 1):
            for slope, const in ((0, 0), (-7, 3), (11, -41)):
                def test(r,d):
                    assert (r-d) % 2 == 0
                    return k*((d*d+r)//2) + kind*((d*d-d)//2) + slope*d + const
                for r in range(1, 13):
                    for d in range(-20+(r%2), 21, 2):
                        parents = test(r-1,d-1) + test(r-1,d+1)
                        assert divmod(parents, 2) == (test(r,d),kind)
                        count += 1
    print('Exact polynomial checks',count)


if __name__ == '__main__':
    assert __debug__
    for mass in range(129):
        value = rows(mass, True)
        if mass % 2 and mass >= 3:
            assert value == previous
        previous = value
        if mass <= 10:
            assert value == all_schedules(mass)
            print('M, N, T',mass,*value)
    print('All legal orders checked for M=0..10 by merging identical configurations')
    print('M=0..128 passed in three legal orders, including site-level comparisons')
    nh = [1,2,4,6,10,16,24,38,60,92,144,226,362,570,906,1430]
    nt = [0,1,5,15,52,163,458,1359,4296,12890,38570]
    for n in range(16):
        h,t = rows(2**n)
        assert h == nh[n]
        if n < len(nt):
            assert t == nt[n]
    print('Paper tables passed, n=15 gives N, T',h,t)
    for m in [199,255,257,1000,1234,8191,16385,25001,32767]:
        rows(m)
    print('Nine additional non-powers passed')
    tests_for_comparison()
