"""Attach one disjunction of four-class cases to an unordered direct CNF."""
import io,contextlib
from direct import make
from graph import V,N
from itertools import islice
from sys import argv
buf=io.StringIO()
with contextlib.redirect_stdout(buf): make(6,order=False)
head,base=buf.getvalue().split('\n',1)
n,m=map(int,head.split()[2:])
# R(v) forces a choice from the last 2 colours.
for v in V:
    for c in range(4):
        base+=f'-{n+v+1} -{6*v+c+1} 0\n'
    base+=f'-{n+v+1} {6*v+5} {6*v+6} 0\n'
n+=50
m+=250
pins=[[f' {6*v+i+1} 0\n' for i in range(4)]+[f' {n-49+v} 0\n'] for v in V]
def build(lines):
    out=[]
    for s,line in enumerate(lines,n+1):
        a,b,c,d=map(int,line.split())
        rows=[a,b,c,d]
        r=(1<<50)-1
        for x in rows:
            assert x>0 and x&r==x
            r^=x
        assert r.bit_count()>=2
        first=(r&-r).bit_length()-1
        minus=str(-s)
        out.append(''.join(minus+pins[v][0 if a>>v&1 else 1 if b>>v&1 else 2 if c>>v&1 else 3 if d>>v&1 else 4] for v in V))
        out.append(f'{minus} {6*first+5} 0\n')
    cnt=len(out)//2
    assert cnt>0
    return f'p cnf {n+cnt} {m+cnt*51+1}\n'+base+''.join(out)+' '.join(str(n+i+1) for i in range(cnt))+' 0\n'
if __name__=='__main__':
    with open(argv[1]) as f: print(build(list(islice(f,int(argv[2]),int(argv[3])))),end='')
