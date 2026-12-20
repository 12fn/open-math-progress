"""Independent replay of the affine exclusions. No search files needed."""
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
import os
import subprocess
import tempfile
from verify_powers import read_special,valuation
import sys

# Label the points in one orbit by the first time the point is attained.
@lru_cache(None)
def cycle(A,B,phase,h):
    inv4=pow(4,-1,h)
    c=A*pow(1024,-1,h)%h if A==5446 else A*inv4%h
    point=(c+2048*B*pow(2,-phase,h))%h
    index={}
    while point not in index:
        index[point]=len(index)
        point=(c+(point-c)*inv4**2)%h
    return index

def clauses(A,B,phase,bank):
    for (kind,a,r,c,p),forbidden in bank:
        if kind:
            if A!=kind:continue
        elif A!=20 or c*B%a==0:continue
        row=set()
        for h,res in forbidden:
            orbit=cycle(A,B,phase,h)
            if res in orbit:
                row.add((len(orbit),orbit[res]))
        yield bool(kind),row

# A negative condition from a small divisor. The current q is a larger prime.
def exclude(A,B,phase):
    for h in range(3,1000,2):
        orbit=cycle(A,B,phase,h)
        if 0 in orbit:yield len(orbit),orbit[0]

@lru_cache(None)
def pattern(n,p):
    return ((1<<(((n+p-1)//p)*p))-1)//((1<<p)-1)

def bounded(A,B,phase,bank):
    n=1<<14
    live=(1<<n)-1
    for p,r in exclude(A,B,phase):
        live &= ~(pattern(n,p)<<r)
    for small,row in clauses(A,B,phase,bank):
        if small:
            options=0
            for p,r in row:options |= pattern(n,p)<<r
            live &= options
        if not live:return
    raise ValueError(f'bounded survivor at {A} {B} {phase}, t={(live&-live).bit_length()-1}')

def lift(p,r,m,x):
    g=gcd(m,p)
    if (x-r)%g:return None
    d=p//g
    return d,((r-x)//g*pow(m//g,-1,d))%d

def consistent(rows,absent,budget=200000):
    # Each atom is a congruence for the remaining exponent parameter.
    # Rows are disjunctions. Equal or weaker rows can be discarded.
    rows=sorted(set(map(frozenset,rows)),key=lambda row:(len(row),sorted(row)))
    keep=[]
    for row in rows:
        if not row:return False
        if not any(prev<=row for prev in keep):keep.append(row)
    weight=Counter(p for row in keep for p,r in row)
    def visit(pos,neg):
        nonlocal budget
        budget-=1
        if budget<0:raise RuntimeError('search budget')
        if not pos:return True
        # Prefer a short list of frequently occurring periods.
        # Scores affect only the order of a complete branching.
        best=min(pos,key=lambda row:0 if len(row)==1 else
                 len(row)*sum(1/weight[p] for p,r in row))
        for p,r in best:
            left=set()
            for h,t in neg:
                z=lift(h,t,p,r)
                if z is None:continue
                if z[0]==1:break
                left.add(z)
            else:
                nextrows=[]
                for row in pos:
                    nxt=set()
                    for h,t in row:
                        z=lift(h,t,p,r)
                        if z is None:continue
                        if z[0]==1:break
                        nxt.add(z)
                    else:
                        if not nxt:break
                        for h,t in nxt:weight.setdefault(h,1)
                        nextrows.append(nxt)
                else:
                    if visit(nextrows,left):return True
        return False
    return visit(keep,set(absent))

def unbounded(A,B,phase,bank):
    n=630
    live=(1<<n)-1
    neg=list(exclude(A,B,phase))
    for p,r in neg:
        if n%p==0:live &= ~(pattern(n,p)<<r)
    disjunctions=[]
    for _,row in clauses(A,B,phase,bank):
        if (1,0) in row:continue
        mask=0
        for p,r in row:
            g=gcd(n,p)
            if g==1:
                mask=-1
                break
            mask |= pattern(n,g)<<(r%g)
        live &= mask
        if not live:return []
        disjunctions.append(row)
    residual=[]
    while live:
        t=(live&-live).bit_length()-1
        live &= live-1
        rows=[]
        for row in disjunctions:
            req={z for p,r in row if (z:=lift(p,r,n,t)) is not None}
            if (1,0) not in req:rows.append(req)
        absent=[z for p,r in neg if (z:=lift(p,r,n,t)) is not None]
        if consistent(rows,absent):residual.append(phase+4*t)
    return residual

def getbank(binary,source):
    spec=[tuple(map(int,l.split())) for l in source.splitlines()]
    if not all(len(row)==5 for row in spec):raise ValueError('format')
    if len(set(spec))!=len(spec):raise ValueError('duplicate')
    run=subprocess.run([binary],input=source,text=True,capture_output=True,check=True)
    bank=[]
    for key,line in zip(spec,run.stdout.splitlines(),strict=True):
        vals=list(map(int,line.split()))
        if tuple(vals[:5])!=key or len(vals)%2==0:raise ValueError('output')
        bans=list(zip(vals[5::2],vals[6::2]))
        if (1,0) in bans:raise ValueError(f'unconditional collision at {key}')
        bank.append((key,bans))
    return bank

def check(bank,e):
    failures=[]
    for (Q,phase),(A,B) in read_special(e).items():
        phase=phase-e+11
        bounded(A,B,phase,bank)
        left=unbounded(A,B,phase,bank)
        cycle.cache_clear()
        if left:
            print('surviving classes',A,B,phase,left,flush=True)
            failures.append((A,B,phase,left))
    if failures:raise ValueError('incomplete')
    print('Verified all affine exclusions',flush=True)

def main(e):
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as name:
        binary=Path(name)/'affine'
        subprocess.run(['g++','-O3','-std=c++20',f'-DEXPONENT={e}','affine.cpp','-o',binary],
                       check=True,env=dict(os.environ,TMPDIR=name))
        source=Path('affine.txt' if e==11 else 'affine12.txt').read_text()
        bank=getbank(binary,source)
        print('Verified',len(bank),'rows',flush=True)
        check(bank,e)
        try:getbank(binary,'0 7 0 1 19\n')
        except ValueError as e:
            if 'unconditional collision' not in str(e):raise
            print('Rejected bad slope',flush=True)
        else:raise ValueError('slope mutation passed')
        try:bounded(20,1,0,[r for r in bank if r[0][0]!=20])
        except ValueError as e:
            if 'bounded survivor' not in str(e):raise
            print('Rejected removal of the periodic rows at 5',flush=True)
        else:raise ValueError('coverage mutation passed')
if __name__=='__main__':main(valuation(sys.argv[1:]))
