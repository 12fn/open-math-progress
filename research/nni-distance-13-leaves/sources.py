"""Generate one shape per unrooted isomorphism class via all rooted shapes."""
from functools import cache

@cache
def binary(n):
    if n == 1:
        return ['x']
    return [(a,b) for i in range(1,n//2+1)
            for a in binary(i) for b in binary(n-i)
            if i < n-i or str(a) <= str(b)]

def norm(t):
    return t if t=='x' else tuple(sorted(map(norm,t),key=str))

def reroot(t,s='x'):
    if t == 'x':
        yield s
    else:
        for x,y in (t,t[::-1]):
            yield from reroot(x,tuple(sorted((y,s),key=str)))

def colour(t):
    pairs = iter("abcdef")
    singles = iter("ghijklmn")
    def visit(t):
        if t == 'x':
            return next(singles)
        if t == ('x','x'):
            c=next(pairs)
            return f'({c},{c})'
        return '('+visit(t[0])+','+visit(t[1])+')'
    return visit(t)

if __name__ == "__main__":
    S = set()
    for t in binary(12):
        if 'x' in t:
            continue
        S.add(min((colour(r) for r in [norm(t),*reroot(norm(t))] if 'x' not in r)))
    for row in sorted(S,key=lambda x:(len(set(x)),x)):
        print(row)
