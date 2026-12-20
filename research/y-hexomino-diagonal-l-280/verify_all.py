"""Verify the lower and upper bounds from the delivered text certificates.

All paths relative to the project root. Each negative entry is a replay
plan and a transcript. Acceptance requires re-solving it to exhaustion.
"""
import argparse
from collections import Counter
from pathlib import Path
import subprocess
import corners
from verify import verify, require

def arithmetic():
    area_ok=set()
    boards=set()
    for w in range(1,41):
        for W in range(w+1,841):
            area=W*W-(W-w)**2
            if area>6*279 or area%6:
                continue
            area_ok.add((w,W))
            require(w%2==0 and area%12==0,'parity')
            if W%2==0 or w%4==0:
                boards.add((w,W))
    return area_ok,boards

def lines(directory):
    for name in ('D','corners','R','tips'):
        yield from (directory/(name+'.txt')).read_text().splitlines()

def parse(record):
    a=record.split()
    require(a and a[0] in ('D','R','M') and a[-1]=='NO','bad record or verdict')
    require(all(x.isascii() and x.isdecimal() and str(int(x))==x for x in a[1:-1]),
            'noncanonical integer')
    w,W=map(int,a[1:3])
    require(1<=w<=40 and 1<=W<=840,'dimensions out of range')
    if a[0]=='D':
        require(len(a)==7 and a[3] in ('0','1','2') and 1<=int(a[4])<=26,'DFS options')
        require(W<=64,'DFS side')
    if a[0]=='R':
        require(len(a)>=7,'short row record')
        d,h=map(int,a[3:5])
        require(4<=h<=15 and d>=W-w and d+h<=W and W<64,'row split')
    return a

def coverage(records):
    area_ok,boards=arithmetic()
    todo=boards.copy()
    counts=Counter()
    plans=[]
    for line in records:
        a=parse(line)
        w,W=map(int,a[1:3])
        kind=a[0]
        if kind=='D' and a[3]=='2':
            kind='tip'
            # W is r in this kind of certificate.
            targets={(u,v) for u,v in boards if u==w and v-u>=W+4}
        else:
            targets={(w,W)}
        require(targets and targets<=todo,f'unexpected or repeated target in {line}')
        todo-=targets
        counts[kind]+=len(targets)
        plans.append((kind,a))
    require(not todo,f'unaccounted boards {sorted(todo)}')
    print(f'{len(area_ok)} boards after area, {len(boards)} after coloring, '
          f'{len(plans)} plans covering {dict(counts)}',flush=True)
    return plans

def run(a,verbose=False):
    def compute(args):
        return subprocess.check_output(args,text=True,stderr=None if verbose else subprocess.DEVNULL).split()
    method,w,W=a[:3]
    if method=='M':
        got=corners.test(int(w),int(W)).split()
        expected=a[3:]
    else:
        got=compute(['./check' if method=='D' else './rows', *a[1:5]])
        expected=a[5:]
    require(got==expected and got[-1]=='NO',f'wrong transcript for {a[:5]}, obtained {got}')
    label='tip' if method=='D' and a[3]=='2' else method
    print('verified',label,w,W,flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--part',choices=['all','R','M','D','tip','coverage'],default='all')
    p.add_argument('--verbose',action='store_true')
    args=p.parse_args()
    require(verify(Path('panel.txt').read_text())==(47,24,280),'wrong upper bound')
    print('verified upper bound')
    plans=coverage(lines(Path('cert')))
    for kind,a in plans:
        if args.part in ('all',kind):run(a,args.verbose)
    if args.part=='all':print('PASS: 280 is the minimum')
    else:print('partial replay only:',args.part)

if __name__=='__main__':
    main()
