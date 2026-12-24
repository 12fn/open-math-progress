"""Theorem 2: the four words left over by Lemma 6 of Mol, Rampersad and Shallit, and why four is attained in every length.

T is the Thue-Morse word 0110100110010110... The words 001T and 0010T have all exponents below 7/3. The second arises from
the first by inserting 0 after four letters. T has no factor of length 2p+1 with period p, so a forbidden factor of dT with
|d| = 3 or 4 starts in d and has a period at most 3|d|. It lies in the first |d| + ceil(7p/3) <= 32 letters."""
from itertools import product


def bad(w):
    """The first factor with exponent at least 7/3, or None."""
    for p in range(1, len(w)):
        m = -(-7 * p // 3)
        for i in range(len(w) - m + 1):
            if w[i + p:i + m] == w[i:i + m - p]:
                return w[i:i + m]
    return None


def need(ok, what):
    if not ok:
        raise SystemExit('CHECK FAILED: ' + what)


T = ''.join(str(bin(i).count('1') % 2) for i in range(64))
for w in ('0011001101', '1011001100', '1100110010', '0100110011'):
    need(not bad(w), w)
    out = []
    for a in '01':
        v = w[:5] + a + w[5:]
        need(bad(v), v)
        out.append('%s.%s.%s contains %s' % (w[:5], a, w[5:], bad(v)))
    print('; '.join(out))
base, result = '001' + T, '0010' + T
need(base[:4] + '0' + base[4:] == result, 'insertion after four letters')
need(not bad(base[:3 + 21]) and not bad(result[:4 + 28]), 'prefixes')
print('001T = %s... and 0010T = %s... have no exponent >= 7/3 in the prefixes of 24 and 32 letters' % (base[:12], result[:13]))
# Which bit works at the gap after four letters?
for n in (8, 9):
    found = []
    for w in map(''.join, product('01', repeat=n)):
        if not bad(w):
            for a in '01':
                if not bad(w[:4] + a + w[4:]):
                    need(a == w[3] or (n == 8 and a == w[4]), 'the new bit doubles a neighbour')
                    found.append(w + '+' + a)
    print('length %d, legal insertions after four letters: %s' % (n, ' '.join(found)))
print('each of them doubles a run of length one, so the gap next to it, nearer to an end, gives the same word')

# The factorization of Karhumaki and Shallit: every strictly legal word is u mu(v) u' with |u|, |u'| <= 2. Quoted in a remark.
total = 0
for n in range(1, 15):
    for w in map(''.join, product('01', repeat=n)):
        if not bad(w):
            total += 1
            need(any(all(w[j] != w[j + 1] for j in range(i, n - k, 2))
                     for i in range(3) for k in range(3) if i + k <= n and (n - i - k) % 2 == 0), 'factorization of ' + w)
print('the factorization u mu(v) u\' with |u|, |u\'| <= 2 exists for all %d strictly legal words of length 1 to 14' % total)
