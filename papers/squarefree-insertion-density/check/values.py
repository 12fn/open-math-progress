"""Tests the output of exact.cpp (exact.log) and prints the tables of the paper.

1. Every word listed has the stated length, is squarefree and has exactly the stated number of internal insertions.
   So these numbers are lower bounds for I(k) that do not depend on the search.
2. For k <= 45 the values of I and A agree with the unpruned enumeration (brute.log), and for 3 <= k <= 50 with
   Table 2 of Grytczuk, Kordulewski and Pawlik.
3. The inequalities of Theorem 1 hold, with equality on the right exactly at k = 35.
4. The range in which I(k+45) = I(k) + 11."""
import re
import sys


def need(ok, what):
    if not ok:
        print('FAILED:', what)
        sys.exit(1)


square = re.compile(r'(.+)\1').search
I, A, word = {1: 0}, {1: 4}, {1: '0'}
for line in open(sys.argv[1]):
    k, i, a, w = line.split()
    k = int(k)
    I[k], word[k] = int(i), w
    if a != '-1':
        A[k] = int(a)
need(sorted(I) == list(range(1, 358)), 'k runs from 1 to 357')


def covers(v, g):
    """Does the word v contain a square through position g? (the rest of v is squarefree)"""
    n = len(v)
    for p in range(1, n // 2 + 1):
        for j in (g, g - p):
            if j < 0 or j + p >= n or v[j] != v[j + p]:
                continue
            lo, hi = j, j + 1
            while hi - lo < p and hi + p < n and v[hi] == v[hi + p]:
                hi += 1
            while hi - lo < p and lo and v[lo - 1] == v[lo - 1 + p]:
                lo -= 1
            if hi - lo >= p:
                return True
    return False


for k, w in word.items():
    need(len(w) == k and set(w) <= set('012') and not square(w), 'word of length %d' % k)
    count = 0
    for g in range(1, k):
        c = next(x for x in '012' if x not in w[g - 1:g + 1])
        v = w[:g] + c + w[g:]
        bad = covers(v, g)
        if k <= 80:
            need(bad == (square(v) is not None), 'two square tests agree')
        count += not bad
    need(count == I[k], 'number of insertions for k = %d' % k)
print('357 words: length, squarefreeness and number of insertions are as stated')

for line in open(sys.argv[2]):
    k, _, i, a = map(int, line.split())
    need((i, a) == (I[k], A[k]), 'agreement with the unpruned enumeration')
print('I(k) and A(k) agree with the unpruned enumeration for k <= %d' % k)
inner = '2 3 4 3 2 3 3 3 4 4 4 5 5 5 6 6 6 7 7 7 8 8 8 9 9 9 10 10 10 11 11 11 12 11 11 11 12 12 12 12 12 13 13 13 14 14 14 15'
total = '6 7 6 6 6 6 6 6 6 7 7 7 8 8 8 9 9 9 10 10 10 11 11 11 12 12 12 13 13 13 14 14 14 15 14 15 16 15 14 15 15 15 16 16 16 17 17 17'
for k, (i, a) in enumerate(zip(map(int, inner.split()), map(int, total.split())), 3):
    need((i, a) == (I[k], A[k]), 'agreement with Table 2')
print('I(k) and A(k) agree with Table 2 of the source for 3 <= k <= 50')

excess = {k: 45 * I[k] - 11 * (k - 1) for k in I}
need(min(excess.values()) >= 0 and max(excess.values()) == 166, 'Theorem 1')
need([k for k in I if excess[k] == 166] == [35], '166 only at k = 35')
need(all(I[k] <= A[k] <= I[k] + 4 for k in A), 'I <= A <= I + 4')
print('0 <= 45 I(k) - 11(k-1) <= 166 for k <= 357, with 166 exactly at k = 35, where I = %d' % I[35])
print('for k >= 2 the least excess is', min(excess[k] for k in I if k > 1), 'and for 110 <= k <= 357 the range is',
      min(excess[k] for k in I if k >= 110), 'to', max(excess[k] for k in I if k >= 110))
fails = [k for k in range(1, 313) if I[k + 45] != I[k] + 11]
print('I(k+45) = I(k) + 11 for', max(fails) + 1, '<= k <= 312; it fails for', len(fails), 'values of k, the last one', max(fails))
print('\nI(k), 15 values in a row')
for k in range(1, 166, 15):
    print('%3d-%3d ' % (k, k + 14), ' '.join('%2d' % I[j] for j in range(k, k + 15)))
print('\nA(k) for k = 1 to %d' % max(A))
print(' '.join(str(A[k]) for k in sorted(A)))
