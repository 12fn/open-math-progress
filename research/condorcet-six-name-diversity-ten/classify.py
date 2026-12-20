"""Check the whole list of local survivors by relabelling and exact extension."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

NAMES = '0123456789'
TRIPLES = sorted(combinations(NAMES, 3), key=lambda t: t[::-1])
SIXES = list(combinations(NAMES, 6))
# Zero-based (index in sorted triple, forbidden position).
DIGITS = [(0,1), (0,2), (1,0), (1,2), (2,0), (2,1)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rules(word):
    out = {}
    for t,d in zip(TRIPLES, word):
        i,j = DIGITS[int(d)]
        out[t] = (t[i],j)
    return out


def admitted(f):
    """Insert the new greatest name in all slots. Check all newly closed rules."""
    orders = ['']
    for z in NAMES:
        checks = [(t,x,j) for t,(x,j) in f.items() if t[-1]==z]
        nxt = []
        for u in orders:
            for k in range(len(u)+1):
                p = u[:k] + z + u[k:]
                pos = {x:i for i,x in enumerate(p)}
                for t,x,j in checks:
                    if sum(pos[y]<pos[x] for y in t) == j:
                        break
                else:
                    nxt.append(p)
        orders = nxt
    return sorted(orders)


def orbit(f, orders):
    """All relabellings of f that still admit the identity (no reversal)."""
    orbit_words = {}
    for p in orders:
        rename = dict(zip(p,NAMES))
        digits = {}
        for t,(x,j) in f.items():
            new = tuple(sorted(rename[a] for a in t))
            digits[new] = str(DIGITS.index((new.index(rename[x]),j)))
        orbit_words.setdefault(''.join(digits[t] for t in TRIPLES), p)
    return orbit_words


def obstruction(f):
    """For these representatives T = 012389 works with either 4 or 7."""
    T = '012389'
    for extra in '47':
        local = [(t,x,j) for t,(x,j) in f.items() if set(t)<=set(T+extra)]
        kept = set()
        for p in permutations(T+extra):
            if all(sorted(t,key=p.index)[j]!=x for t,x,j in local):
                kept.add(''.join(x for x in p if x!=extra))
        if len(kept)<39:
            return T,extra
    raise ValueError('no short obstruction')


def census(orders):
    hist = Counter()
    for S in SIXES:
        drop = str.maketrans('', '', ''.join(x for x in NAMES if x not in S))
        hist[len({p.translate(drop) for p in orders})] += 1
    return hist


def classify(folder):
    source = (folder/'systems.txt').read_text().splitlines()
    left = set(source)
    require(len(left)==13704 and sorted(left)==source, 'wrong system set')
    require(all(len(w)==120 and set(w)<=set('012345') for w in left), 'malformed system')
    classes = Counter()
    winner = []
    hints = {}
    print('representative  orbit_size  orders  minimum')
    while left:
        word = min(left)
        f = rules(word)
        orders = admitted(f)
        maps = orbit(f,orders)
        group = set(maps)
        require(word in group and group <= left, 'wrong orbit partition')
        left -= group
        hist = census(orders)
        m = min(hist)
        classes[(len(group),len(orders),m)] += 1
        print(word,len(group),len(orders),m)
        if m >= 39:
            winner.append((word,orders))
            for image,p in maps.items():
                hints[image] = '+' + p
        else:
            T,z = obstruction(f)
            for image,p in maps.items():
                S = ''.join(sorted(str(p.index(x)) for x in T))
                hints[image] = '-' + S + str(p.index(z))
    print('orbit size, orders, minimum and multiplicity', sorted(classes.items()))
    require(len(winner)==1, 'expected a single winning orbit')
    word,orders = winner[0]
    require((folder/'rules.txt').read_text()==word+'\n', 'wrong rule certificate')
    require((folder/'orders.txt').read_text()==''.join(w+'\n' for w in orders),
            'full domain mismatch')
    require(len(orders)==1100 and classes[1100,1100,39]==1, 'wrong winning orbit')
    require(Counter(j for x,j in rules(word).values())=={0:60,2:60}, 'wrong balance')
    Path('work/extensions.txt').write_text(''.join(hints[w]+'\n' for w in source))
    print('PASS one winning orbit under relabelling, 60 never first, 60 never last')


if __name__ == '__main__':
    classify(Path(sys.argv[1]))
