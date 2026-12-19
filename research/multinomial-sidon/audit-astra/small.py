"""Directly compare both supplied entry points, and separately cover, with subset enumeration."""
from pathlib import Path
from itertools import accumulate, combinations, combinations_with_replacement, product
from subprocess import run
from tempfile import TemporaryDirectory
from random import Random
from enumerate import rows
import os

def sidon(v):
    s={a+b for a,b in combinations_with_replacement(v,2)}
    return len(s)==len(v)*(len(v)+1)//2

def optimum(v):
    for k in range(len(v),-1,-1):
        if any(sidon(x) for x in combinations(v,k)):
            return k

def invoke(exe,n,u,line):
    p.write_text(line)
    r=run([exe,str(n),str(u),str(p)],capture_output=True,text=True)
    assert r.returncode in (0,1) and ('REJECT:' in r.stderr if r.returncode else 'OK n=' in r.stdout),r
    return r.returncode==0

drivers=['./serial','./parallel']
os.environ['SIDON_JOBS']='2'
with TemporaryDirectory(dir='.') as folder:
    p=Path(folder)/'input'
    for n in range(1,7):
        v,_ = rows(n) if n>=5 else (list(map(int,run(['./dump',str(n)],check=True,capture_output=True,text=True).stdout.split())),None)
        # Handle the tiny cases, which have empty collision families.
        cap=[optimum(v[:i]) for i in range(1,len(v)+1)]
        passed=failed=0
        for bits in product((0,1),repeat=len(v)):
            cert=list(accumulate(bits))
            ok=all(b>=a for a,b in zip(cap,cert))
            line='\n'.join(map(str,cert))+'\n'
            for exe in drivers:
                assert invoke(exe,n,cert[-1],line)==ok,(exe,n,cert,cap)
            passed+=ok
            failed+=not ok
        print('profile n',n,'exact',cap,'each driver accepted',passed,'rejected',failed,flush=True)
    for exe in drivers:
        for cert in ['1 2','1 2 3 4','1 2 3 x','1 3 3','1 2 1','1 2 3.0','1 a 3']:
            assert not invoke(exe,3,3,cert),(exe,cert)
        assert not invoke(exe,3,2,'1 2 3')
        print('parser',exe,'8 negative checks passed')
        print('parser',exe,'order and target followed by junk, undelimited signed entries, accepted',
              invoke(exe,'3x','3x','1+2+3'))
    rng=Random(493810)
    examples=[list(range(1,i+1)) for i in range(1,16)]
    for _ in range(200):
        m=rng.randrange(4,16)
        examples.append(sorted(rng.sample(range(1,rng.randrange(m+1,10*m)),m)))
    for a in examples:
        p.write_text('\n'.join(map(str,a))+'\n')
        output=run(['./cover',str(p)],check=True,capture_output=True,text=True).stdout.splitlines()
        result=output[-1].split()
        witness=list(map(int,output[-2].split()[1:]))
        assert result[0]=='OPTIMAL' and int(result[result.index('max_keep')+1])==len(witness)==optimum(a)
        assert sidon(witness) and set(witness)<=set(a)
    print('cover exact matches and valid witnesses',len(examples))
