"""The small examples in the README and in Section 1, from the definition alone."""
from itertools import product

def squares(w):
    """All (start, half length) with equal letter counts in the two halves."""
    return [(i, h) for h in range(1, len(w)//2+1) for i in range(len(w)-2*h+1)
            if sorted(w[i:i+h]) == sorted(w[i+h:i+2*h])]

def types(w):
    """The letter counts (zeros, ones) of the squares, each once, with an example."""
    out = {}
    for i, h in squares(w):
        s = w[i:i+2*h]
        out.setdefault((s.count('0'), s.count('1')), s[:h] + '|' + s[h:])
    return out

for w in ('0110', '01010', '0000'):
    print(w, 'squares:', [w[i:i+2*h] for i, h in squares(w)], 'types:', sorted(types(w)))

print('greatest number of types in a word of 0s and 1s, lengths 1 to 12, with the first word that attains it')
for n in range(1, 13):
    best, word = 0, '0'*n
    for t in product('01', repeat=n):
        c = len(types(''.join(t)))
        if c > best: best, word = c, ''.join(t)
    print(f'{n:3} {best:3}  {word}')
    if n == 8:
        for v, s in sorted(types(word).items(), key=lambda z: sum(z[0])): print('        zeros, ones =', v, ' ', s)
