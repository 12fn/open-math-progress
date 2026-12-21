"""Compare printed construction tables with the data used by the proof check."""
import re
from pathlib import Path
import formulas as f
from certify import A,lin
from endpoints import scheme
from table import cases
if not __debug__:raise RuntimeError('enable asserts')

doc=Path('proof.md').read_text()
def tab(name):
    head='| '+name+' |'
    assert doc.count(head)==1
    body=doc.split(head)[1].split('\n\n',1)[0]
    return [[x.strip().replace('$','') for x in row.split('|')[1:-1]]
            for row in body.splitlines()[2:]]
def parse(s,env):
    m=re.fullmatch(r'(\d*)([anth]?)(\+h)?([+-]\d+)?',s)
    assert m,s
    c,i,h,b=m.groups()
    return int(c or '1')*(env[i] if i else 1)+(env['h'] if h else 0)+int(b or '0')
def sequence(s,env):
    return [parse(x,env) for x in s.split(',')] if s!='none' else []
def tuples(s,env):
    return [tuple(sequence(x,env)) for x in re.findall(r'\(([^()]*)\)',s)]
def same(seq,other):
    assert list(map(lin,seq))==list(map(lin,other)),(seq,other)

for header,fn in [('Runs',f.near_scheme),('Four runs',scheme)]:
    lines=tab('$b$ | '+header)
    assert len(lines)==4
    for i,(b,runs,extra) in enumerate(lines):
        env={'a':A(1,1)}
        assert int(b)==i
        assert (tuples(runs,env),tuples(extra,env))==fn(env['a'],i)
for b,pos,dif in tab('$b$ | Missing positions'):
    a=A(1,1)
    _,extra=f.near_scheme(a,int(b))
    def fmt(v):
        w=lin(v)
        return w.a,w.b
    assert sorted(map(fmt,sequence(pos,{'a':a})))==sorted(fmt(i) for p in extra for i in p)
    assert sorted(map(fmt,sequence(dif,{'a':a})))==sorted(fmt(y-x) for x,y in extra)

base=tab('Case | Type')
assert len(base)==3
for (label,M,xy,skip,extra),r in zip(base,(3,7,13)):
    assert int(label.split()[0])==r
    n=A(1,1);t=2*n+1 if r==13 else A(1,2)
    env={'n':n,'t':t}
    s,g,e,mode,J,L,k=cases(t,n)['13o' if r==13 else str(r)]
    assert M==mode and e==int(r==3)
    same(sequence(xy,env),[s+1,s+2*t+2+g])
    same(sequence(skip,env),J)
    assert tuples(extra,env)==L

ordinary=tab('Case | $X,Y$')
assert len(ordinary)==3
for (label,xy,skip,extra),(r,h) in zip(ordinary,[(1,0),(1,1),(13,0)]):
    assert int(label.split()[0])==r and int('odd' in label)==h
    n=A(1,2 if r==13 else 1);t=2*n+h
    env={'n':n,'t':t}
    x,y,M,J,L=f.middle(r,t,n,h,h)
    assert M=='B'
    same(sequence(xy,env),[x,y])
    same(sequence(skip,env),J)
    assert tuples(extra,env)==L
small=doc.split('The entire middle list is')[1].split('$$')[1]
assert tuples(small,{})==f.middle(13,2,1,0,2,True)[-1]

params={}
for r,cs,M,xy,skip in tab('$r$ | $c$ | Type'):
    for c in map(int,cs.split(',')):
        params[int(r),c]=(M,xy,skip)
assert set(params)=={(r,c) for r in (9,15) for c in range(6)}
for r,t0,step in f.families:
    if r not in (9,15):continue
    t=A(step,t0);n=A(step//2,t0//2);h=t0%2
    env={'t':t,'n':n,'h':h}
    m,xy,skip=params[r,t0%6]
    x,y,M,J,L=f.middle(r,t,n,h,t0%6,not step)
    assert m==M and L==[]
    same(sequence(xy,env),[x,y])
    same(list(dict.fromkeys(map(lin,sequence(skip,env)))),J)
rows=tab('$r$ | $c$ or singleton')
assert len(rows)==len(f.words)
assert {(int(r),int(c.replace('t=','-'))):s for r,c,s in rows}==f.words

# Each weight sum is at most quadratic after the specified breakpoints.
for t in (2,3,4):
    for r,total in zip((1,3,7,9,13,15),(-12*(t-1),-2*(t-1),-18*t,-8*t-4,-6*t-6,-14*t-16)):
        v=18*t+r
        U=(5*v+19)//18
        M=v//2-2*t
        B=4*M-2*t
        C=B-6*t
        def weight(K,i):return max(-C,6*i-B) if i<K else max(C//2,2*B-6*i)
        def S(K):return sum(weight(K,i) for i in range(1,v//2+1))
        assert total==S(U+1)
        if r in (9,15):
            assert S(U)==(10*t+8 if r==9 else 4*t+8)
            assert S(U)-weight(U,v//3)==(-6*t-6 if r==9 else -12*t-18)
print('Printed construction tables agree with code. Weight totals checked.')
