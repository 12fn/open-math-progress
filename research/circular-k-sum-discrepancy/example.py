"""The two examples of the README, by direct addition."""
from itertools import permutations

def sums(p, k):
    q = p+p
    return [sum(q[i:i+k]) for i in range(len(p))]

p = [1, 4, 7, 3, 2, 6, 5]
s = sums(p, 3)
print('seven numbers', *p, '| sums of three', *s)
assert sorted(p) == list(range(1, 8)) and max(abs(x-12) for x in s) == 2
best = min(max(abs(x-12) for x in sums([1]+list(q), 3))
           for q in permutations(range(2, 8)))
print('smallest possible deviation from 12:', best)

p = [1, 15, 10, 5, 19, 6, 9, 16, 2, 13, 12, 3, 17, 8, 7, 18, 4, 11, 14]
s = sums(p, 8)
print('nineteen numbers', *p, '| sums of eight', *s)
assert sorted(p) == list(range(1, 20)) and max(abs(x-80) for x in s) == 2
