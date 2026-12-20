#!/usr/bin/env python3
"""Positive controls and deliberate failures, on temporary copies in this folder."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
import sys
sys.dont_write_bytecode = True
import independent

root = Path(__file__).resolve().parent


def check(cmd, n, path, reason=None):
    p = run([sys.executable, str(root/cmd), str(n), str(path)], stdout=PIPE, stderr=PIPE,
            text=True)
    if reason is None:
        if p.returncode:
            raise RuntimeError(f'positive control failed for {path}\n{p.stderr}')
    elif p.returncode == 0 or f'ValueError: {reason}' not in p.stderr:
        raise RuntimeError(f'expected rejection for {path} ({reason})\n{p.stderr}')


def test(where, n, kind, reason, corrupt):
    name = ('ex52' if n == 7 else str(n))+'.'+kind
    src, dst = root/'certificates'/name, where/name
    cmd = f'verify_{kind}.py'
    check(cmd, n, src)
    bad = corrupt(src.read_text())
    if bad == src.read_text():
        raise RuntimeError('missing mutation')
    dst.write_text(bad)
    check(cmd, n, dst, reason)
    try:
        if kind == 'grid':
            data = {7:(30,14,16,4),13:(100,43,57,2),14:(118,52,66,16),15:(132,57,75,20),
                    17:(172,78,94,8),19:(211,95,116,28)}
            independent.score(n, dst, data[n])
        elif kind == 'bound':
            independent.upper(n, dst, {13:58,14:66,15:75,17:95,19:116}[n])
        else:
            independent.mixing(n, {13:58,17:95}[n], dst)
    except ValueError as exc:
        if str(exc) != 'independent check failed':
            raise
    else:
        raise RuntimeError(f'second checker accepted corrupted {name}')
    print(name, 'passed, mutation rejected:', reason)


def lower_u(s):
    return 'U 0 0 1.00000000000000\n'+s.split('\n',1)[1]


def even_cut(s):
    lines = s.splitlines()
    i = next(i for i,line in enumerate(lines) if line.startswith('C '))
    lines[i] += ' 1'
    return '\n'.join(lines)+'\n'


def destroy_mixture(s):
    return ''.join(line.split()[0]+' '+'1'+'0'*(len(line.split()[1])-1)+'\n' for line in s.splitlines())


with TemporaryDirectory(dir=root) as d:
    folder = Path(d)
    for n in (7,13,14,15,17,19):
        test(folder,n,'grid','wrong counts' if n != 7 else 'differs from transcription',
             lambda s: ('1' if s[0]=='0' else '0') + s[1:])
        if n != 7:
            test(folder,n,'bound','nonpositive pivot',lower_u)
        if n in (13,17):
            test(folder,n,'mix','mixture does not clear threshold',destroy_mixture)
    test(folder,14,'bound','invalid odd square',even_cut)
