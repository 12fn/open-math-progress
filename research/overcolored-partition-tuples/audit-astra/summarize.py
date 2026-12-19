#!/usr/bin/env python3
"""Validate and join the exact counts, test ranges and modular histograms."""
from pathlib import Path
import re
import csv
from collections import defaultdict

folder=Path(__file__).resolve().parent


def verify(value, *msg):
    if not value: raise ValueError(msg)


def readlog(path, size):
    log=(folder/path).read_text()
    verify(f'degrees 0..{size-1} ' in log and 'Exit status: 0' in log,path)
    groups=re.findall(
        r'^\(([0-9,]+)\) prefix=5001 OK histogram (.+?) nonzeros_by_class (.+)\n'
        r'  offset=(\d+) checks=(\d+) last_degree=(\d+) failures=0\n'
        r'  offset=(\d+) checks=(\d+) last_degree=(\d+) failures=0$',log,re.M)
    data={}
    for case,hist,counts,*tests in groups:
        h=list(map(int,hist.split()))
        nz=list(map(int,counts.split()))
        verify(len(h)==5 and sum(h)==size and min(h)>0 and len(nz)==25 and
               sum(nz)==sum(h[1:]),'histograms',case)
        for offset,v in enumerate(nz):
            verify(0<=v<=len(range(offset,size,25)),'class',offset,v)
        a,b=map(int,(tests[0],tests[3]))
        verify((a,b)==((10,15) if len(data)<5 else (20,5)),case,a,b)
        for o,n,l in (tests[:3],tests[3:]):
            seq=range(int(o),size,25)
            verify(len(seq)==int(n) and seq[-1]==int(l) and nz[int(o)]==0,case,o)
        data[case]=h,nz,a,b
    verify(len(data)==9,path)
    return data,log


def main():
    first,_=readlog('large.log',1<<27)
    final,log=readlog('extended.log',1<<28)
    halves=[list(map(int,h.split())) for h in
            re.findall('^first half histogram (.+)$',log,re.M)]
    verify(list(first)==list(final) and [v[0] for v in first.values()]==halves,
           'overlap')
    exact=defaultdict(list)
    with (folder/'small.csv').open() as f:
        next(f)
        for r,s,k,n,v in csv.reader(f):
            vs=exact[','.join([r,s,k])]
            verify(len(vs)==int(n),'degree')
            vs.append(int(v))
    verify(list(final)==list(exact),'tuple lists')
    print('triple | offset | exact at n=0 | extra | exact at n=0 | nonzero in 25n+0,5,10,15,20')
    t=0
    for key,(h,nz,a,b) in final.items():
        u=exact[key]
        verify(len(u)==51 and all(x%5==0 for o in (a,b) for x in u[o::25]),key)
        t+=sum(len(range(o,1<<28,25)) for o in (a,b))
        print(key,a,u[a],b,u[b],nz[::5],sep=' | ')
    verify(f'progression tests={t} failures=0' in log,t)
    print('Total',t,'unique progression tests. All nine first-half histograms agree.')

if __name__=='__main__': main()
