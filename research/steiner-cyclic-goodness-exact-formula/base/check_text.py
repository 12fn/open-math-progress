"""Check transcription of the parameter tables in the paper against the code."""
from pathlib import Path
import re
from certify import A,lin
from endpoints import scheme
from table import cases,small

doc=Path('proof.md').read_text()

def tab(name):
    text=doc.split('| '+name+' |',1)[1].split('\n\n',1)[0]
    return [[s.strip().replace('$','') for s in row.split('|')[1:-1]]
            for row in text.splitlines()[2:]]

def affine(s,env):
    m=re.fullmatch(r'(\d*)([ant]?)([+-]\d+)?',s)
    c,i,b=m.groups()
    return int(c or '1')*env.get(i,1)+int(b or '0')

def tuples(s,env):
    return [tuple(affine(y,env) for y in x.split(','))
            for x in re.findall(r'\(([^()]*)\)',s)]

def check_text():
    a=A(1,1)
    schemes=tab('$b$ | Four runs')
    assert len(schemes)==4
    for i,(b,r,p) in enumerate(schemes):
        assert int(b)==i
        assert (tuples(r,{'a':a}),tuples(p,{'a':a}))==scheme(a,i)
    ins={key.lower():s for k,s in tab('Case | Inserted rows') for key in k.split(', ')}
    base=tab('Case | Type')
    assert len(base)==len(ins)==9
    for name,typ,g,e,off,omit in base:
        key=name.lower()
        n=A(1,3 if key=='9e' else 1)
        t=2*n+int(key.endswith('o')) if key[-1] in 'eo' else A(1,2)
        env={'t':t,'n':n}
        r=int(key.rstrip('eo'))
        v=18*t+r
        s,G,E,T,J,L,k=cases(t,n)[key]
        assert (typ,int(g),int(e),5*t+int(off))==(T,G,E,k)
        skips=[] if omit=='none' else [affine(x,env) for x in omit.split(',')]
        assert list(map(lin,skips))==list(map(lin,J))
        inserts=tuples(ins[key],env)
        assert [(x,y) for x,y,z in inserts]==L
        for x,y,z in inserts:
            assert z==x+y or x+y+z==v
            assert k<=z and 2*z<v
    for t,p,z in tab('$t$ | Pairs'):
        assert tuples(p,{})==small[int(t)]
        v=18*int(t)+9
        assert list(map(int,z.split(',')))==[min(x+y,v-x-y) for x,y in small[int(t)]]
    # The total has degree at most two in t after the breakpoints are fixed.
    for t in (2,3,4):
        for r,S in zip((1,3,7,9,13,15),(-12*(t-1),-2*(t-1),-18*t,-8*t-4,-6*t-6,-14*t-16)):
            v=18*t+r
            K=(5*v+19)//18+1
            M=v//2-2*t
            B=4*M-2*t
            C=B-6*t
            assert S==sum(max(-C,6*i-B) if i<K else max(C//2,2*B-6*i) for i in range(1,v//2+1))
    print("Paper rows, skipped indices, extra pairs and thresholds agree with code.")

if __name__=='__main__':check_text()
