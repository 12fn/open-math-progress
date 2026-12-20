"""Write the proof's finite witnesses to standard output. No search is needed."""
import itertools
import json

bits = (0, 1)
pairs = list(itertools.product(bits, repeat=2))
z, x = '01', '+-'
terms = [[1, x[b] + z[b] + x[b ^ d] + z[d] + x[1-d]] for b, d in pairs]
terms.extend([2, '0' + x[c] + z[c] + x[1-c] + '1'] for c in bits)
decoder = [[(-1)**(c*d + a*e + d*e) for d, e in pairs] for a, c in pairs]

masks = {}
for m in map(''.join, itertools.product('01*', repeat=3)):
    def contains(a, b, c):
        return int(all(ch in ('*', str(bit)) for ch, bit in zip(m, (a, b, c))))

    even = [contains(a, a^c, c) for a, c in pairs]
    odd = [contains(1-a, 1-(a^c), 1-c) for a, c in pairs]
    masks[m] = [even, odd, 4 - m.count('*') - int(m[1] == '*')]

data = dict(terms=terms, decoder8=decoder, masks=masks,
            demand=[20, 12, 11, 12, 16, 20], capacity=50)
print(json.dumps(data).replace('], "', '],\n "').replace('}, "', '},\n "'))
