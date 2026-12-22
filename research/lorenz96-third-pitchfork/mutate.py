"""Corrupt each certificate entry in turn and replay the independent checker."""
from check import read, check
from fractions import Fraction
from copy import deepcopy

def paths(obj, path=()):
    if isinstance(obj, dict):
        for k, v in obj.items():
            yield from paths(v, path+(k,))
    elif isinstance(obj, list):
        for k, v in enumerate(obj):
            yield from paths(v, path+(k,))
    else:
        yield path

def corrupt(original, path):
    bad = deepcopy(original)
    obj = bad
    for i in path[:-1]:
        obj = obj[i]
    i = path[-1]
    if path[0] == 'brackets':
        obj[i] = '10' if i == 0 else '-10'
    elif isinstance(obj[i], str):
        obj[i] = str(Fraction(obj[i])+1)
    else:
        obj[i] += 1
    try:
        check(bad)
    except ValueError:
        return
    raise RuntimeError(f'accepted corruption at {path}')

c = read()
check(c)
for k in c:
    trials = list(paths(c[k], (k,)))
    for path in trials:
        corrupt(c, path)
    print(k, len(trials), 'mutations rejected')
check(c)
print('PASS: all corruptions rejected and original accepted')
