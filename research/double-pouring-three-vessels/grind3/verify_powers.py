"""Independent check for the power-of-two witnesses. Run with 11 or 12."""
from pathlib import Path
from math import gcd
import os
import sys
import tempfile
import subprocess
import checksmall

def valuation(args):
    if args not in (['11'],['12']):raise ValueError('select 11 or 12')
    return int(args[0])

def rows(source,e):
    out={}
    for l in source.splitlines():
        Q,mu,*v=map(int,l.split())
        if (Q,mu) in out or len(v)%2 or not v:
            raise ValueError('choice format')
        out[Q,mu]=list(zip(v[::2],v[1::2]))
    m=5*2**(e-2)
    if set(out)!={(Q,u) for Q in range(m) if gcd(Q,m)==1 for u in range(4)}:
        raise ValueError('group coverage')
    return out

def read_special(e):
    out={}
    filename='special.txt' if e==11 else 'special12.txt'
    for line in Path(filename).read_text().splitlines():
        Q,mu,A,B=map(int,line.split())
        standard=A in (20,21,22) and 1<=B<=39
        extra=e==12 and (Q,mu,A,B)==(4079,2,5446,-17)
        if not (standard or extra) or (Q,mu) in out:
            raise ValueError('unexpected exception')
        out[Q,mu]=A,B
    return out

def residue(C,h,Q,e):
    m=5*2**(e-2)
    u=(4*C+h*pow(Q,-1,m))%m
    size=(23<=C<=197) if e==11 else (77<=C<=947 and all(48<=((C<<i)%5120)<=5072 for i in range(5)))
    if not(size and C%2 and C%5 in (2,3) and 2*abs(h)<m and u%10==5):
        raise ValueError('slope or residue')
    return u//5

def prepare(work,e):
    for src in ('small','ranks'):
        subprocess.run(['g++','-O3','-std=c++20',f'-DEXPONENT={e}',src+'.cpp','-o',work/src],
                       check=True,env=dict(os.environ,TMPDIR=str(work)))
    x=rows(Path('eleven.txt' if e==11 else 'twelve.txt').read_text(),e)
    pairs={(C,residue(C,h,Q,e)) for (Q,mu),r in x.items() for C,h in r}
    result=subprocess.run([work/'small'],text=True,check=True,capture_output=True,
                          input=''.join(f'{c} {r}\n' for c,r in sorted(pairs)))
    ok=set()
    dyadic=[]
    for line in result.stdout.splitlines():
        if line.startswith('R '):
            c,r,t=map(int,line.split()[1:])
            if t:ok.add((c,r))
        elif line.startswith('D '):dyadic.append(line[2:])
        else:raise ValueError('unexpected output')
    if pairs!=ok:raise ValueError(f'early reversal for {pairs-ok}')
    print('Verified early reversals for',len(ok),'pairs',flush=True)
    return x,ok,dyadic

def verify(binary,groups,ok,dyadic,special,e):
    data=[str(len(dyadic)),*dyadic,str(len(groups))]
    for key,choices in groups.items():
        Q,mu=key
        F=special.get(key,())
        data.append(' '.join(map(str,(Q,mu,int(bool(F)),len(choices),*F))))
        for C,h in choices:
            r=residue(C,h,Q,e)
            if (C,r) not in ok:raise ValueError('unverified residue')
            short=int(checksmall.check(C,r,h,Q,e))
            data.append(f'{C} {h} {short}')
    r=subprocess.run([binary],text=True,capture_output=True,input='\n'.join(data)+'\n')
    if r.returncode==1 and r.stderr.startswith('survivors '):raise ValueError(r.stderr)
    r.check_returncode()
    print(r.stdout.strip(),flush=True)

def main(e):
    special=read_special(e)
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as name:
        work=Path(name)
        x,ok,d=prepare(work,e)
        if not special.keys()<=x.keys():raise ValueError('unexpected group')
        key=(1,0)
        try:verify(work/'ranks',{key:x[key]},ok,d,{},e)
        except ValueError as err:
            if not str(err).startswith('survivors 1 0 '):raise
            print('Rejected removal of the first exception',flush=True)
        else:raise ValueError('mutation accepted')
        # Process the four phases separately to limit memory use.
        for u in range(4):
            groups={k:v for k,v in x.items() if k[1]==u}
            verify(work/'ranks',groups,ok,d,special,e)
        print('Verified',sum(map(len,x.values())),'choices with',len(special),'listed exceptions')
if __name__=='__main__':main(valuation(sys.argv[1:]))
