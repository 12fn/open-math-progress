"""Render the certified bases in the original 512 variables."""
from pathlib import Path
import json
import sys


def expanded(name, obj, fibers):
    representatives = []
    weights = [None]*512
    linear = []
    for row in obj['columns']:
        words = fibers[tuple(row[:4])]
        rep = min(words)
        representatives.append(rep)
        for word in words:
            weights[word] = row[-1] + int(word != rep)
            if word != rep:
                linear.append((word,rep))

    yield '# ' + name.capitalize() + ' tree. Each line below the weights is a binomial.'
    yield '# The first monomial leads. Bits list states at vertices 0 through 8.'
    yield '# Weights in binary word order from p000000000 through p111111111'
    for j in range(0,512,16):
        yield '# ' + ' '.join(f'{w:3d}' for w in weights[j:j+16])
    yield '# Linear binomials'
    for u,v in sorted(linear):
        yield f'p{u:09b} - p{v:09b}'
    yield '# Quadratic binomials'
    for rule in obj['reductions']:
        a,b,c,d = [representatives[i] for i in rule]
        yield f'p{a:09b}*p{b:09b} - p{c:09b}*p{d:09b}'


if __name__=='__main__':
    from check import inverse_images, verify
    for name in ['comb','fork','split']:
        data = json.loads(Path('certificates',name+'.json').read_text())
        print(verify(name,data))
        rendered = '\n'.join(expanded(name,data,inverse_images(name)))+'\n'
        target = Path('bases',name+'.txt')
        if '--check' in sys.argv:
            if rendered != target.read_text():
                raise SystemExit(f'{target} differs')
        else:
            target.write_text(rendered)
