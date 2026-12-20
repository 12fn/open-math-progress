"""Recover a labelled shortest path from coloured search output."""
import re
import sys
from ast import literal_eval

def moves(t):
    if isinstance(t,tuple):
        for a,b in (t,t[::-1]):
            if isinstance(a,tuple):
                x,y = a
                yield (x,(y,b))
                yield (y,(x,b))
                for u in moves(a):
                    yield (u,b)

def unordered(t,leaf):
    if type(t) is not tuple:
        return leaf(t)
    return tuple(sorted((unordered(u,leaf) for u in t),key=str))

def read(s):
    return literal_eval(re.sub('[a-z]',lambda m:repr(m[0]),s))

with open(sys.argv[1]) as file:
    src=read(next(file).split()[0])
    chain=[read(line.split()[1]) for line in file if line[0].isdigit()][::-1]
label=['root']
def number(t):
    if type(t) is tuple:
        return tuple(map(number,t))
    label.append(t)
    return len(label)-1

current=number(src)
print(str(current).replace(' ',''))
for row in chain[1:]:
    target=unordered(row,str)
    current=next(v for v in moves(current) if unordered(v,label.__getitem__)==target)
    print(str(current).replace(' ',''))
