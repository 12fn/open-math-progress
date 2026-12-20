#!/usr/bin/env python3
"""Check a binary proof of a cost floor. No solver or search code is used."""
from pathlib import Path
import argparse
import lzma
from itertools import combinations
from check import D, read_instance, require, R, T

SCALE = 10000

def verify(file, target):
    costs = read_instance()
    # Interpret the odd sets in lower.txt independently. Only their supports
    # are shared with this proof. Prices in lower.txt play no role here.
    entries = (D/'cert/lower.txt').read_text().splitlines()[27:]
    weights = [1]*650
    deductions = [[] for _ in range(8125)]
    pairs = list(combinations(T,2))
    for row in entries:
        support = [int(i)-325 for i in row.split()[1:]]
        require(len(support)%2==1 and len(set(support))==len(support), 'not an odd set')
        require(all(0<=i<650 for i in support), 'out-of-range vertex')
        r = support[0]//26
        require(all(i//26==r for i in support), 'not one round')
        teams = {i%26 for i in support}
        for e,(a,b) in enumerate(pairs):
            if a in teams and b in teams:
                deductions[25*e+r].append(len(weights))
        weights.append(len(support)//2)
    data = []
    for e,(a,b) in enumerate(pairs):
        opt = []
        for r in R:
            h = e*25+r
            c = SCALE * min(costs[r,a,b],costs[r,b,a])
            opt.append((h,r*26+a,r*26+b,c,deductions[h]))
        data.append(opt)

    nodes = leaves = 0
    weakest = None
    def check(domain):
        nonlocal nodes, leaves, weakest
        nodes += 1
        line = file.readline().split()
        require(line, 'incomplete tree')
        if line[0]=='B':
            require(len(line)==2, 'branch syntax')
            h = int(line[1])
            require(0<=h<8125, 'unknown branch variable')
            e = h//25
            chosen, = [g for g in domain[e] if g[0]==h]
            # First child uses the specified meeting, eliminating all
            # other games touching either team in this round.
            yes = domain.copy()
            for f,(a,b) in enumerate(pairs):
                if f==e:
                    yes[f] = [chosen]
                elif a in pairs[e] or b in pairs[e]:
                    yes[f] = [g for g in domain[f] if g[0]%25!=h%25]
            check(yes)
            no = domain.copy()
            no[e] = [g for g in domain[e] if g[0]!=h]
            check(no)
            return
        require(line[0]=='L', 'unknown node')
        y = list(map(int,line[1:]))
        require(len(y)==len(weights) and max(y[650:],default=0)<=0, 'bad leaf potentials')
        leaves += 1
        value = sum(v*b for v,b in zip(y,weights))
        for options in domain:
            if not options: return  # impossible to cover this pair
            low = None
            for _,i,j,w,pen in options:
                residual = w-y[i]-y[j]
                for t in pen:
                    residual -= y[t]
                if low is None or residual < low:
                    low = residual
            value += low
        if weakest is None or value < weakest:
            weakest = value
        require(value>(target-1)*SCALE, f'leaf {leaves} proves only {value}/{SCALE}')
    check(data)
    require(not file.read().strip(), 'trailing nodes')
    return nodes, leaves, weakest

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--tree',type=Path,default=D/'cert/tree.txt.xz')
    p.add_argument('--target',type=int,default=10850)
    args = p.parse_args()
    with (lzma.open if args.tree.suffix=='.xz' else open)(args.tree,'rt') as f:
        n,l,v=verify(f,args.target)
    print('verified',n,'nodes,',l,'leaves, weakest finite bound',v,'/',SCALE,'=>',args.target)
