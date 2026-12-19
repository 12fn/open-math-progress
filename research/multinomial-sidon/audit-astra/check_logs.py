"""Read-only consistency checks on the completed runs. No output of this program feeds any search."""
from pathlib import Path
from itertools import combinations_with_replacement
from math import comb
import sys

for filename in sys.argv[1:]:
    lines=Path(filename).read_text().splitlines()
    assert lines[-1].strip()=='Exit status: 0'
    header=lines[0].split()
    summary,=[line.split() for line in lines if line.startswith(('OPTIMAL ', 'PROVED '))]
    result=dict(zip(summary[1::2],summary[2::2]))
    vals=list(map(int, Path(result['input']).read_text().split()))
    order=int(result['input'][-2:])
    N=len(vals)
    assert int(header[3])==N
    steps=[list(map(int,l.split()[1:6:2])) for l in lines if l.startswith('m ')]
    assert all(k>0 for i,d,k in steps) and sum(k for i,d,k in steps)==int(result['nodes'])
    sidon=int(result.get('max_keep',result.get('max_keep_at_most')))
    if summary[0]=='OPTIMAL':
        m,edges,keep,drop=map(int,lines[1].split()[1::2])
        assert m+keep+drop==N and len(steps)==m
        prev=0
        for j,(i,cost,_) in enumerate(steps,1):
            assert i==j and cost-prev in (0,1)
            prev=cost
        assert prev+drop==int(result['min_delete'])==N-sidon
        assert int(result['excluded'])==sidon+1
        wit,=[list(map(int,l.split()[1:])) for l in lines if l.startswith('witness ')]
        pc=len({x+y for x,y in combinations_with_replacement(wit,2)})
        assert len(wit)==len(set(wit))==sidon and set(wit)<=set(vals)
        assert pc==comb(sidon+1,2)==int(result['witness_sums'])
        print(filename,'all',m,'reduced optima logged, final witness has',pc,'distinct sums')
    else:
        r=[0]+list(map(int,Path(header[1]).read_text().split()))
        assert [(i,k) for i,k,_ in sorted(steps)]==[(i,i-r[i]) for i in range(1,N+1) if r[i]==r[i-1]]
        assert N-sidon==len(steps)==int(result['min_delete_at_least'])
        print(filename,'all',len(steps),'nontrivial cost tests logged exactly once')
    print('OK',order,'upper',sidon,'excludes',sidon+1)
