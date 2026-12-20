"""Classify an input and optionally print a checked witness as one JSON record.

  python3 label.py 2 3 7
  python3 label.py 6 9 11 --emit
  python3 label.py 4 17 67 --four --emit

--emit prints [a,b,m,rows] on standard output, with diagnostics on standard error.
For Section 4 use the separate binary stream generator in large.cpp.
"""
import argparse
import json
from pathlib import Path
import sys
from check import check

LAB=Path(__file__).with_name('lab')

def valid(a,b,m):
    return a>=2 and not a%2 and b>=3 and b%2 and m>=2

def lookup(a,b,m):
    if a>32 and not (b==3 and a<=128 and m==11):return
    if b>25:return
    options=('three',) if a>32 else ('twentyfive',) if b==25 else ('grid','extra','top','more')
    for name in options:
        with (LAB/(name+'.jsonl')).open() as src:
            for line in src:
                if line.startswith(f'[{a},{b},{m},'):
                    return json.loads(line)[3]

def result(a,b,m):
    """Return (established value or None, method name)."""
    if not valid(a,b,m):raise ValueError('require a even >=2, b odd >=3 and m>=2')
    if m<=b:return 4,'m <= b'
    if 4*b-3*m>4:return 4,'lower bound on m'
    if m>=4*b:return 4,'upper bound on m'
    if a==2 and m==4*b-1:return 4,'two-copy boundary'
    D=(m-b)&-(m-b)
    if a%D:return 4,'divisibility'
    if not m%2:return 3,'small even' if b<9 else 'even'
    if b>=900 and (m<4*b-1 or a>=6):return 3,'large'
    if m==4*b-1 and a==4 and b>=2900:return 3,'large'
    if b<=25:
        if (b,m)==(3,11) and a%16==8:return 3,"variable"
        from low import tables
        if (b,m,D,int(a//D%2==0)) in tables('slab'):return 3,'slab'
        import mixed
        try:mixed.get(a,b,m)
        except ValueError:pass
        else:return 3,'mixed'
        if lookup(a,b,m) is not None:return 3,'direct'
    return None,'open'

def witness(a,b,m,four_only=False):
    k,method=result(a,b,m)
    if four_only or k==4:
        from four import four
        return 4,list(four(a,b,m))
    if method=='small even':
        from lifting import lift
        return 3,list(lift(a,b,m))
    if method=='even':
        from even import three
        return 3,list(three(a,b,m))
    if method=='slab':
        from odd import three
        return 3,list(three(a,b,m))
    if method=='variable':
        from variable import three
        return 3,list(three(a))
    if method=='mixed':
        from mixed import three
        return 3,list(three(a,b,m))
    if method=='direct':return 3,lookup(a,b,m)
    if method=='large':raise ValueError('Use large.cpp for binary output. See RESULT.md for instructions.')
    raise ValueError('The minimum is open here. Use --four for an upper-bound witness.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    for arg in ('a','b','m'):p.add_argument(arg,type=int)
    p.add_argument('--emit',action='store_true')
    p.add_argument('--four',action='store_true')
    opt=p.parse_args()
    a,b,m=opt.a,opt.b,opt.m
    if not valid(a,b,m):p.error('require a even >=2, b odd >=3 and m>=2')
    k,method=result(a,b,m)
    out=sys.stderr if opt.emit else sys.stdout
    print('chi_la =',k if k else '3 or 4',f'({method})',file=out)
    if opt.emit or opt.four:
        try:count,rows=witness(a,b,m,opt.four)
        except ValueError as e:p.error(str(e))
        print('Checked vertex sums',check(a,b,m,rows,count),file=out)
        if opt.emit:print(json.dumps([a,b,m,rows],separators=(',',':')))
