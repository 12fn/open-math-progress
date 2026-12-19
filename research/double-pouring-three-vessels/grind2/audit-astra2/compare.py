"""Differential tests, separate from the independent calculations."""
import subprocess
import sys
from data import records,names
from collections import defaultdict
sets=defaultdict(dict)
for e,f,i,params,ex in records():
    if params[-1]:
        assert tuple(sorted(set(ex)))==tuple(ex)
        sets[e].setdefault(params,ex)
        assert sets[e][params]==ex
for e,group in sorted(sets.items()):
    mode='--band' if not e else '--affine' if e==4 else '--'+names[e-4]
    text=''.join(' '.join(map(str,r))+'\n' for r in group)
    result=subprocess.check_output([sys.argv[1],mode],input=text,text=True).splitlines()
    assert len(result)==len(group)
    for params,s in zip(group,result):
        terms=list(map(int,s.split()))
        assert len(terms)==1+2*terms[0]
        assert group[params]==list(zip(terms[1::2],terms[2::2])),(mode,params)
    print(mode,'distinct rows',len(group),'full lists identical',flush=True)
