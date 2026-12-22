"""Corrupt copies in memory. Each mutant must be rejected by the offline verifier."""
from check import check,read,atlas_check,check_strip
from local import small,compare
import json,copy

def rejects(what,fn,*args):
    try:fn(*args)
    except AssertionError:
        print('rejected',what)
        return
    raise RuntimeError('accepted '+what)
atlas=atlas_check()
bounds=json.load(open('bounds.json'));local=json.load(open('local.json'))
for name in ('block','groups','chain','decorated'):
    p=copy.deepcopy(local)
    if name=='block':p[name]-=1
    if name=='groups':p[name][0][-1]-=1
    if name=='chain':p[name][0]+=1
    if name=='decorated':p[name][1]-=1
    if name=='decorated':rejects(name,compare,bounds,p)
    else:rejects(name,small,p)
n='tdT'
for m in 'LU':
    s=n+m;g=read(s,'json');r=read(s,'vec');q=bounds[n][m]
    p=copy.deepcopy(g);p[2]+=1
    rejects(s+' width',check_strip,atlas,n,m,p)
    p=copy.deepcopy(g);p[4][0][2]=3
    rejects(s+' edge',check_strip,atlas,n,m,p)
    p=copy.deepcopy(r);p[0][-2]=0
    assert r[0][-2]>0
    rejects(s+' reachability',check,atlas,n,m,g,p,q)
    p=copy.deepcopy(r);p[0][-1]*=10000
    rejects(s+' transfer weight',check,atlas,n,m,g,p,q)
    rejects(s+' missing state',check,atlas,n,m,g,r[1:],q)
    rejects(s+' endpoint',check,atlas,n,m,g,r,q+(1 if m=='L' else -1))
