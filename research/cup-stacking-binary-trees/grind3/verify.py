"""Extends allv2/check.py. Recompute populations and optionally expand moves."""
import sys,gzip,json
from pathlib import Path
from collections import defaultdict
if not __debug__:raise SystemExit('Do not use -O')
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
import importlib.util
spec=importlib.util.spec_from_file_location("allv2check", here.parent/"allv2"/"check.py")
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
old.KS=(3,2,1,6)
def depth(x):return old.depth(x) if x>0 else x-1
def dist(x,y):
    if x>0 and y>0:return old.dist(x,y)
    return abs(depth(x)-depth(y))
def vertices(m,l):
    return range(1<<(m-6) if l==-2 else 1<<(m-3) if l==-1 else 1-l,2<<m)
def play(m,l,moves):
    pos=dict.fromkeys(vertices(m,l),1)
    for x,y in moves:
        assert pos[x]>0 and pos[y]>0 and pos[x]==dist(x,y)
        pos[y]+=pos[x];pos[x]=0
    return {x:b for x,b in pos.items() if b}
def mass(m,l):return 254<<(m-7) if l==-2 else 15<<(m-3) if l==-1 else (2<<m)-1+l
def shift(x,side):return old.shift(x,2+side) if x>0 else x+1
def reject_number(token):
    raise ValueError('Non-integer in certificate')
def read(fn):
    with gzip.open(fn,'rt') as f:
        return json.load(f,parse_float=reject_number,parse_constant=reject_number)
def pack(seq,target):
    # An arbitrary path target. Send each side to the target from its far end.
    def end(seq):
        return end(seq[:-1][::-1])+[(seq[0],seq[-1])] if len(seq)>1 else []
    i=seq.index(target)
    return end(seq[:i][::-1])+([(seq[0],target)] if i else [])+end(seq[i+1:])+([(seq[-1],target)] if i+1<len(seq) else [])
def check(rows,w,m,l,explicit=False):
    subs=[]
    for row in rows:
        if row[0]=='tail':
            _,t,n,k=row
            h,prior,prev,mv=subs[-1]
            assert all(type(i) is int for i in (t,n,k))
            assert prior==0 and t>=h-k+1 and t>0
            pop=defaultdict(list,{ty:list(vs) for ty,vs in prev.items()})
            y=pop[n,k].pop()
            if not pop[n,k]:del pop[n,k]
            pop[n+t,k].append(y)
            out=[]
            if explicit:
                x=1+h-k-t
                out=mv+pack(list(range(1-t,1)),x)+[(x,y)]
        elif len(row)==2:
            t,out=row;h=7
            assert type(t) is int and t>=-2
            assert all(type(x) is int for mv in out for x in mv)
            pop=defaultdict(list)
            for x,b in play(h,t,out).items():pop[b,h-depth(x)].append(x)
        else:
            i,j,ops=row
            assert type(i) is type(j) is int
            assert 0<=i<len(subs) and 0<=j<len(subs)
            a,b=subs[i],subs[j]
            h=a[0]+1
            assert h==b[0]+1
            if a[1]<0:
                assert b[1]==a[1];t=a[1]
            else:
                assert a[1]>=1 and b[1]==0
                t=a[1]-1
            pools=[];out=[]
            for side,(_,_,q,ms) in enumerate([a,b]):
                if explicit:
                    out.extend((shift(x,side),shift(y,side)) for x,y in ms)
                pools.append({ty:[shift(x,side) if explicit else 0 for x in values] for ty,values in q.items()})
            pop=defaultdict(list)
            for d,r,k,hs in ops:
                assert all(type(i) is int for i in (d,r,k,*hs))
                assert d in (0,1) and r>0 and 0<=k<=3
                dst=pools[d][r,k].pop()
                for z in hs:
                    assert 0<=z<=3
                    size=2*h-k-z
                    src=pools[1-d][size,z].pop()
                    if explicit:out.append((src,dst))
                    r+=size
                pop[r,k].append(dst)
            for pool in pools:
                for ty,vs in pool.items():
                    if vs:pop[ty].extend(vs)
        assert all(0<=k<=3 and b>0 for b,k in pop)
        assert sum(b*len(vs) for (b,k),vs in pop.items())==mass(h,t)
        subs.append((h,t,pop,out))
    assert (m,l)==(h,t)
    assert all(b+k==w for b,k in pop)
    if explicit:
        result=play(m,l,out)
        assert result=={x:b for (b,k),vs in pop.items() for x in vs if m-depth(x)==k}
        if explicit=="raw":return out,result
        if l>=0:
            c=w-m
            assert c>l
            def host(x):return old.shift(x,1<<c) if x>0 else 1<<(c+x-1)
            mv=[(host(x),host(y)) for x,y in out]+[(host(x),1) for x in result]
            old.check_z_moves(m,l,c,mv)
            return mv
        return out
    return {k:len(vs) for (b,k),vs in pop.items()}
