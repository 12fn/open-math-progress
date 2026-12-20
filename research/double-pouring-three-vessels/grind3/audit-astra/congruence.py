"""Compare two independent row derivations. Solve in terms of the
original exponent variable by pairwise compatibility, without lifting.
"""
from cases import *
from functools import lru_cache
from math import lcm
import subprocess,sys

def read(e):
    name={10:'ten',11:'affine',12:'affine12'}[e]
    source=table(name+'.txt')
    own=[tuple(map(int,l.split())) for l in Path('bans%d'%e).read_text().splitlines()]
    assert [r[:5] for r in own]==source
    exe=Path.cwd()/'submitted-rows'
    subprocess.run(['g++','-std=c++20','-O3',f'-DEXPONENT={e}',root/('check.cpp' if e==10 else 'affine.cpp'),'-o',exe],check=True)
    if e==10:
        assert table('chain.txt')==[(0,163,123,8265,114688)]
        assert divmod(163*28195,114688)==(40,8265)
        rows=subprocess.check_output([exe,root/'chain.txt',root/'ten.txt'],text=True).splitlines()
        assert rows.pop(0)=='0'
        compare=[(r[0],)+r[5:] for r in own]
    else:
        rows=subprocess.check_output([exe],text=True,input=(root/(name+'.txt')).read_text()).splitlines()
        compare=own
    for i,(r,line) in enumerate(zip(compare,rows,strict=True)):
        p=tuple(map(int,line.split()))
        assert p==r,(i,e,r[:5],len(p),len(r),set(p)-set(r))
    print(e,'identical bans on',len(rows),'rows with',sum((len(r)-5)//2 for r in own),'pairs',flush=True)
    return [(r[:5],list(zip(r[5::2],r[6::2]))) for r in own]

def solve(e,phase,A,B,rows):
    # For each h determine all b that can occur as nu and a period in t.
    # Scale by slope denominator to make every comparison integral.
    den=1024 if A==5446 else 4
    inc=2520 if e==10 else 4
    @lru_cache(None)
    def orbit(h):
        a=A*pow(den,-1,h)%h
        step=pow(2,inc,h)
        vals={}
        z=den*B*pow(2,e-phase,h)%h
        # z represents the displaced numerator times den.
        while True:
            val=(a+z*pow(den,-1,h))%h
            if val in vals:break
            vals[val]=len(vals)
            z=z*pow(step,-1,h)%h
        assert vals[val]==0
        return vals
    def project(h,b):
        index=orbit(h)
        if b in index:return (len(index),index[b])
    neg=set()
    if e>10:
        neg={res for h in range(3,1000,2) if (res:=project(h,0))}
    pos=set()
    def records():
        for (kind,a,r,c,p),bans in rows:
            if e==10:
                if kind!=phase:continue
            elif kind!=A and not(kind==0 and A==20 and c*B%a):continue
            yield kind,frozenset(res for h,b in bans if (res:=project(h,b)))
    if e>10:
        # Exact bounded test by direct iteration over possible exponents.
        live=set(range(1<<14))
        for p,r in neg:live.difference_update(range(r,1<<14,p))
    for kind,clause in records():
        if (1,0) in clause:continue
        if e>10 and kind and live:
            live={t for t in live if any(t%p==r for p,r in clause)}
        pos.add(clause)
    if e>10:assert not live
    # Congruences throughout remain about the original t, all pairs of
    # selected congruences must agree mod gcd. Never compute CRT lifts.
    seen=0
    # Filter incrementally. After each decision the remaining literals
    # have already been checked against every earlier choice. Meeting
    # the last gcd constraint therefore gives joint compatibility.
    def visit(clauses,avoid,M,m,x):
        nonlocal seen
        seen+=1
        M=lcm(M,m)
        bans=[]
        for p,r in avoid:
            if (x-r)%gcd(p,m):continue
            if M%p==0:return
            bans.append((p,r))
        unsat=[]
        for row in clauses:
            choices=[]
            for p,r in row:
                if (x-r)%gcd(p,m):continue
                if M%p==0:break
                choices.append((p,r))
            else:
                if not choices:return
                unsat.append(choices)
        if not unsat:raise ValueError(('unresolved',phase,A,B,m,x,M))
        # Give preference, among short clauses, to decisions with
        # small new modulus. This changes the traversal order only.
        first=min(unsat,key=lambda row:(len(row),sum(p//gcd(p,M) for p,r in row)))
        unsat.remove(first)
        for p,r in first:visit(unsat,bans,M,p,r)
    # A fixed modulus is only a split, not a bound on the exponent.
    short=sorted(pos,key=len)
    if e==10:visit(short,neg,1,1,0)
    else:
        basis=630
        for t in range(basis):visit(short,neg,1,basis,t)
    orbit.cache_clear()
    return seen

def run(e):
    rows=read(e)
    if e==10:
        assert {x[0] for x,y in rows}=={227,867,1103,1343,1825}
        cases=[(phase,20,13 if phase in (227,867) else 1) for phase in (227,867,1103,1343,1825)]
    else:cases=[r[1:] for r in table('special'+('12' if e==12 else '')+'.txt')]
    visits=0
    for c in cases:
        count=solve(e,*c,rows);visits+=count
        print('phase and slope',*c,'nodes',count,flush=True)
    print(e,len(cases),'exclusions passed, compatibility nodes',visits,flush=True)
if __name__=='__main__':
    for e in map(int,sys.argv[1:] or [10,11,12]):run(e)
