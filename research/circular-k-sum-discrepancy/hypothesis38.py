"""disc(n,8) = 2 for n = 8m+3 and 8m+5: the arrangement of HYPOTHESIS-38.md,
tested by direct addition of all windows of eight."""

def arrangement(n):
    u = (3*n-1)//8 if n % 8 == 3 else (5*n-1)//8
    assert (8*u+1) % n == 0
    F = list(range(1, n+1, 2)) + list(range(n-1, 0, -2))
    return [F[i*u % n] for i in range(n)]

count = 0
for m in range(1, 501):
    for n in (8*m+3, 8*m+5):
        p = arrangement(n)
        assert sorted(p) == list(range(1, n+1))
        q = p+p
        dev = [sum(q[i:i+8])-4*(n+1) for i in range(n)]
        assert max(dev) == 2 and min(dev) == -2
        # The averaging argument for the lower bound: the windows starting at
        # i, i+8, ... (t of them) cover the circle three times, short of one
        # entry or with one entry too many.
        t, left = divmod(3*n+1, 8) if n % 8 == 5 else divmod(3*n-1, 8)
        assert left == 0 and (n-1)//2 > t
        count += 1
print('sizes checked', count, 'from 11 to', 8*500+5)
