"""Standalone certificate reader. No dependency on the generators."""
from geometry import atlas_check,check_strip,keys
import json,sys,gzip
from itertools import product
from math import prod

def transfer(record,rows):
    name,m,w,V,E,A=record
    n=len(V)
    # positions 0..n-1, n..2n-1, root last (dummy in upper runs)
    r=2*n
    edges=[tuple(sorted((i,j+d*n))) for i,j,d in E]+[(i,r) for i in A]
    pending=edges+[(i+n,j+n if j!=r else r) for i,j in edges if j<n or j==r]
    initial=bytes(range(n))+bytes([r])
    allowed={j for i,j,d in E if d}|{r}
    x={}
    for row in rows:
        assert len(row)==n+3 and all(type(i)==int for i in row)
        s=bytes(row[:-2]);age,value=row[-2:]
        assert age>=0 and value>0 and s not in x
        assert (age==0)==(s==initial)
        for i,c in zip(initial,s):
            assert c<=i and (c==i or (i in allowed and c in allowed and s[c]==c))
        z=s[:-1]+bytes(range(n,r))+s[-1:]
        assert all(z[i]!=z[j] for i,j in pending)
        x[s]=value,age
    assert initial in x
    before=x
    x={k[:-1]+bytes(range(n,r))+k[-1:]:v for k,v in x.items()}
    # At each pivot choose a subset of DISTINCT neighbour blocks.
    # Remove first byte and rename merged block after its least surviving site.
    for i in range(n):
        nbr=[b-i for a,b in edges if a==i]
        tests=[(a-i-1,b-i-1) for a,b in pending if a>i]
        y={}
        for s,(value,age) in x.items():
            assert s[0]==i
            tail=s[1:];others=tail.find(bytes([i]))
            opts=[()]
            for c in set(s[j] for j in nbr):
                assert c!=i
                opts += [u+(c,) for u in opts]
            for u in opts:
                if others<0 and not u:continue
                label=min(u+((i+1+others,) if others>=0 else ()))
                z=tail.translate(bytes.maketrans(bytes((i,)+u),bytes([label])*(len(u)+1)))
                for a,b in tests:
                    if z[a]==z[b]:break
                else:
                    if z in y:
                        val,h=y[z];y[z]=val+value,min(h,age)
                    else:y[z]=value,age
        x=y
    after={bytes(c-n if c!=r else r for c in s):v for s,v in x.items()}
    assert after.keys()==before.keys()
    for s,(v,h) in before.items():
        assert h==0 or after[s][1]<h
    return [(after[s][0],v) for s,(v,h) in before.items()]

def check(atlas,name,m,record,rows,q):
    power=check_strip(atlas,name,m,record)
    assert type(q)==int and 0<q<4000000
    a=q**power;b=1000000**power
    ratios=transfer(record,rows)
    if m=='U':assert all(t*b<a*v for t,v in ratios)
    else:assert all(t*b>a*v for t,v in ratios)

def read(name,ext):
    with (gzip.open('data/'+name+'.vec.gz') if ext=='vec' else open('data/'+name+'.'+ext)) as f:return json.load(f)
if __name__=='__main__':
    atlas=atlas_check()
    bounds=json.load(open('bounds.json'))
    assert set(keys)==set(bounds)
    for name in keys:
        assert set(bounds[name])==set('UL')
        for m in 'LU':
            s=name+m
            if sys.argv[1:] and s not in sys.argv[1:]:continue
            q=bounds[name][m]
            rows=read(s,'vec');record=read(s,'json')
            check(atlas,name,m,record,rows,q)
            print(s,record[2],len(rows),q,flush=True)
