"""Lossless, line-oriented records of the finite case lists. See certs/README.md."""
from pathlib import Path
import sys


def check(name, lines):
    if not __debug__:
        raise RuntimeError('Checks need assertions')
    path = Path('certs') / (name + '.txt')
    generated = ''.join(line + '\n' for line in sorted(lines))
    if sys.argv[1:] == ['--emit']:
        path.write_text(generated)
    elif generated != path.read_text():
        raise ValueError('Certificate mismatch in ' + str(path))


def bit(s):
    return '*' if len(s)==2 else str(next(iter(s)))


def zgroup(g):
    return ' '.join(''.join(bit(x) for x in t) for t in g)


def xterm(t):
    middle = ''.join(bit(b) for b in (*t.f,*t.g))
    pairs = ''.join(str(2*p+q) for p,q in sorted(t.h))
    return str(t.s)+bit(t.x)+bit(t.u)+middle+bit(t.v)+bit(t.y)+'/'+pairs
