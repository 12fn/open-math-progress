#!/usr/bin/env python3
"""Differential tests by literal set compatibility and intersections.

No packed states, no shifts. Check the number of *all* complete prefixes
in some small direct searches and of sorted words at their cutoff width.
Also count certificate windows independently of the cell graph and files.
"""
from itertools import combinations
from collections import Counter
from pathlib import Path

HERE=Path(__file__).resolve().parent


def populations(k,h,sizes,stop=None):
    cols=[c for m in sizes for c in combinations(range(h),m)
          if all(b-a>=k+1 for a,b in combinations(c,2))]
    domain=set(cols)
    # For each vertical pair of sets, at what horizontal distances can it occur?
    allowed={c:[set() for _ in range(k+1)] for c in cols}
    for a in cols:
        for b in cols:
            gap=min((abs(i-j) for i in a for j in b), default=k+1)
            for d in range(max(1,k+1-gap), k+1):
                allowed[a][d].add(b)
    hist=Counter()
    def walk(prefix):
        extension=domain
        for d,previous in enumerate(reversed(prefix[-k:]),1):
            extension=extension.intersection(allowed[previous][d])
            if not extension:
                return
        n=len(prefix)+1
        hist[n]+=len(extension)
        if n!=stop:
            for col in extension:
                walk(prefix+(col,))
    walk(())
    return hist


def expect(a,b):
    if a!=b:
        raise AssertionError((a,b))


if __name__=='__main__':
    for k,h,states,boards in [(4,10,1189,4680),(6,19,224509,1118097)]:
        hist=populations(k,h,range(2+(h-1)//(k+1)),k+1)
        expect((hist[k],hist[k+1]),(states,boards))
        print(f'k={k} R={h} words by width',dict(sorted(hist.items())))
    for k,m,hs in [(4,1,[11,12]),(4,2,[24,25]),(6,1,[22,23,24]),(6,2,[35])]:
        raw=(HERE/f'p{k}{m}.txt').read_text().splitlines()
        alt=(HERE/f'v{k}{m}.txt').read_text().splitlines()
        width=sum(row.split()[3]=='min_span' for row in alt)
        for h in hs:
            hist=populations(k,h,[m])
            row=next(r.split() for r in raw if int(r.split()[2])==h)
            expect((max(hist),sum(hist.values())),tuple(map(int,row[4:6])))
            if max(hist)>=width:
                row=next(r.split() for r in alt if r.split()[3]=='max' and int(r.split()[2])==h)
                expect(hist[width],int(row[5]))
            print(f'k={k} m={m} H={h} max={max(hist)} words={sum(hist.values())} at_width_{width}={hist[width]}')
