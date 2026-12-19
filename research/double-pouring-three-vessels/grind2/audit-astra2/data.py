"""Read certificate data only. No executing the proof or previous audit."""
from pathlib import Path
from ast import parse, Assign, literal_eval
from math import gcd
import re
root = Path('..')
names = 'four five six seven eight nine ten'.split()
def data(e):
    source = (root/f'check_{names[e-4]}.py').read_text()
    # check_four writes repeated entries as [23]*4, etc.
    source = re.sub(r"\[(-?\d+)\]\*4",lambda m:str([int(m[1])]*4),source)
    tree = parse(source)
    return {s.targets[0].id:literal_eval(s.value) for s in tree.body
            if isinstance(s, Assign) and s.targets[0].id in ('CASES','CHOICES','REMAINING')}
def read(name):
    return [tuple(map(int,line.split())) for line in (root/(name+'.txt')).read_text().splitlines()]
def inputs():
    for f in ('chains','more','last'):
        for row in read(f):
            yield 0,f,-1,row
    for f in ('edge','wide'):
        for a,p,d in read(f):
            yield 0,f,-1,(55999,56000,a,p,d)
    for e,name in enumerate(names,4):
        cases=data(e)['CASES']
        S=4**(e-2)
        U=1<<[30,35,36,37,38,44,45][e-4]
        f='affine' if e==4 else name
        for i,a,p,d in read(f):
            A,B,mu=cases[i]
            L=(10000*(A*U+B*S))//(S*U)
            assert L*S<=10000*A<=(L+1)*S
            yield e,f,i,(L,L+1,a,p,d)
def choices(e):
    a=2**(e-2)
    table=data(e)['CHOICES']
    assert set(table)=={q for q in range(5*a) if gcd(q,5*a)==1}
    for q,phases in table.items():
        assert len(phases)==4
        for mu,cs in enumerate(phases):
            opts=[(3,cs)] if e==4 else [(3,h) for h in cs] if e<=6 else list(cs)
            assert opts and len(set(opts))==len(opts)
            for C,h in opts:
                b,rem=divmod(4*C*q+h,5)
                assert not rem and b%2 and -5*a<h<10*a
            yield q,mu,opts
def records():
    lines=Path('excluded.dat').read_text().splitlines()
    rows=list(inputs())
    assert len(lines)==len(rows)
    for (e,f,i,row),line in zip(rows,lines):
        x=list(map(int,line.split()))
        assert tuple(x[:6])==(e,*row) and len(x)%2==0
        yield e,f,i,row,list(zip(x[6::2],x[7::2]))
if __name__=='__main__':
    with open('rows.dat','w') as out:
        for e,f,i,row in inputs():
            print(e,*row,file=out)
    with open('choices.dat','w') as out:
        for e in range(4,11):
            count=0
            for q,mu,opts in choices(e):
                for C,h in opts:
                    print(e,q,mu,C,h,file=out)
                    count+=1
            print('valuation',e,'choices',count,'cases',len(data(e)['CASES']))
    for f in ('chains','more','last','edge','wide','affine',*names[1:]):
        rows=read(f)
        print(f,len(rows),'families',sum(bool(x[-1]) for x in rows),'factors',sum(not x[-1] for x in rows))
