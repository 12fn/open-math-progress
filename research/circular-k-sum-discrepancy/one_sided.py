"""One-sided against two-sided optimum.

1. At (30,11), (34,13) and (36,11) there are arrangements in which no k-sum is
   more than 3/2 above the mean. The two-sided optimum there is 5/2.
2. The one-sided lower bounds 2 (odd n) and 3/2 (even n) are never above the
   rounded bound B of Theorem 11 when gcd(n,k) = 1 and 3 <= k < n/2.
"""
from math import gcd

found = {
    (30, 11): '21 4 26 17 3 28 11 12 24 8 18 20 1 30 15 5 27 10 13 23 6 22 '
              '19 2 29 14 7 25 9 16',
    (34, 13): '5 29 16 8 30 9 22 20 3 32 13 15 26 6 27 18 2 34 10 23 19 4 31 '
              '14 12 28 7 24 21 1 33 11 17 25',
    (36, 11): '27 19 11 31 10 15 35 1 21 29 5 24 23 8 30 13 14 36 2 18 32 4 '
              '25 22 9 26 17 12 33 7 16 34 3 20 28 6'}
for (n, k), text in found.items():
    p = list(map(int, text.split()))
    assert sorted(p) == list(range(1, n+1))
    q = p+p
    twice = [2*sum(q[i:i+k])-k*(n+1) for i in range(n)]
    assert max(twice) == 3
    print(f'n {n} k {k}: highest sum 3/2 above the mean,',
          f'lowest {-min(twice)}/2 below')

pairs = equal = 0
for n in range(7, 401):
    for k in range(3, (n+1)//2):
        if gcd(n, k) > 1:
            continue
        b = pow(n, -1, k)
        b = min(b, k-b)
        B2 = -(-k//b)               # twice the rounded bound B
        B2 += (B2+n+1) % 2
        one = 4 if n % 2 else 3     # twice the one-sided bound
        assert one <= B2
        pairs += 1
        equal += one == B2
print('pairs', pairs, 'one-sided bound below or equal to B in all, equal in', equal)
