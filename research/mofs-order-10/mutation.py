"""Negative controls. Use from the root after compiling check_max.cpp."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE, STDOUT
import sys

import check
import check_vectors
import check_table
import maximal


def rejected(fn, *args, reason=None):
    try:
        fn(*args)
    except ValueError as e:
        if reason and reason not in str(e):
            raise
        return
    raise RuntimeError(f'{fn.__module__} accepted a mutation')


def flip(s):
    return bytes([s[0]^1])+s[1:]


def run_bad(cmd, reason):
    r = run(cmd,stdout=PIPE,stderr=STDOUT,text=True)
    if r.returncode==0 or reason not in r.stdout:
        raise RuntimeError(f'unexpected result for {cmd}: {r.returncode}\n{r.stdout[:1000]}')


def main(tmp):
    path = tmp/'bad'
    for k in (26,33,36,39):
        orig = Path(f'cert/mofs{k}').read_bytes()
        check.check(orig,10,k)
        for data,reason in ((flip(orig),'unbalanced'),(orig[:101]+orig[:101]+orig[202:],'pair'),
                            (orig[:-1],'LF'), (b'X'+orig[1:],'alphabet')):
            rejected(check.check,data,10,k,reason=reason)
            if k!=26:
                rejected(maximal.verify,data,k)
                path.write_bytes(data)
                run_bad(['./check_max',str(path),str(k)],
                        {'unbalanced':'unbalanced','pair':'not orthogonal',
                         'LF':'missing LF','alphabet':'not binary'}[reason])
        print('PASS bit, duplicate, missing LF, alphabet mutations',k)

    # Deleting a fixed square preserves shift closure. Force the checker
    # to detect an actual mate, even though balance and all pairs pass.
    fewer=Path('cert/mofs33').read_bytes()[101:]
    check.check(fewer,10,32)
    rejected(maximal.verify,fewer,32,reason='mate exists')
    # Another valid but extendible family of a supported size.
    fewer=Path('cert/mofs36').read_bytes()[303:]
    check.check(fewer,10,33)
    path.write_bytes(fewer)
    run_bad(['./check_max',str(path),'33'],'dimension')
    print('PASS extendible subfamilies')

    table = Path('proof.md').read_text()
    raw = Path('cert/mofs39').read_bytes()
    rejected(check_table.verify,table,flip(raw),reason='mismatch')
    rejected(check_table.verify,table.replace('0010101011','1010101011',1),raw,reason='mismatch')
    print('PASS table mutations')

    for w in (16,20,24,28):
        raw=Path(f'cert/H{w}').read_bytes()
        rejected(check_vectors.check,flip(raw),w,reason='distance')
    raw=Path('cert/split24').read_bytes()
    rejected(check_vectors.check,flip(raw),24,True,reason='segment')
    rejected(check_vectors.check,raw[:25]+raw[:25]+raw[50:],24,True,reason='distance')
    print('PASS vector mutations')

    if '--lean' in sys.argv:
        # Keep the theorem and change just the low bit of code zero.
        src=Path('lean/Mofs.lean').read_text()
        marker='  | 0 => '
        head,rest=src.split(marker,1)
        word,tail=rest.split('\n',1)
        bad=tmp/'Bad.lean'
        bad.write_text(head+marker+str(int(word)^1)+'\n'+tail)
        run_bad(['lean/run',str(bad)],'is false')
        print('PASS Lean rejects changed first cell')


if __name__=='__main__':
    with TemporaryDirectory(dir=Path.cwd()) as t:
        main(Path(t))
