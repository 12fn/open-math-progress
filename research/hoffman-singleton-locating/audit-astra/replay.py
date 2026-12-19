"""Reconstruct each DIMACS file independently, then replay archived DRAT forwards.
No dependency on graph.py, batch.py or direct.py. Run using Python 3 without -O.
"""
import sys, json, lzma, subprocess, time, tempfile, resource
from pathlib import Path
from hashlib import sha256
from itertools import combinations,islice
from concurrent.futures import ThreadPoolExecutor
assert __debug__
V=range(50)
# Use the paper's edge predicate and map back to the audit vertex numbering.
def coords(v):
    return (v%2, (v//2)%5, (v//10)*(1+v%2)%5)
def edge(a,b):
    (p,i,x),(q,j,y)=sorted([coords(a),coords(b)])
    if p==q:return i==j and (x-y)%5 in ({1,4} if p==0 else {2,3})
    return x==(i*j+y)%5
edges=[(u,v) for u,v in combinations(V,2) if edge(u,v)]
assert edges==[tuple(map(int,line.split())) for line in Path('graph.txt').read_text().splitlines()]
nbr=[[u for u in V if edge(v,u)] for v in V]
def template():
    clauses=[]
    # X,Y in vertex-major order. 6 bits of each kind per vertex.
    X=[list(range(6*i+1,6*i+7)) for i in V]
    for v in V:
        clauses.append(X[v])
        clauses.extend([-x,-y] for x,y in combinations(X[v],2))
        for x in X[v]:
            y=x+300
            seen=[x+(u-v)*6 for u in nbr[v]]
            clauses.append([-y]+seen)
            clauses.extend([y,-p] for p in seen)
            clauses.append([-y,-x])
    clauses.extend(zip(*X))
    d=601
    for v in V:
        for u in range(v+1,50):
            if edge(u,v):continue
            for i in range(6):
                y,z=X[v][i]+300,X[u][i]+300
                clauses.extend([[-d-i,y,z],[-d-i,-y,-z]])
            for x1,x2 in zip(X[v],X[u]):
                clauses.append([-x1,-x2,*range(d,d+6)])
            d+=6
    assert d==6901
    for row in X:
        clauses.extend([-d,-p] for p in row[:4])
        clauses.append([-d]+row[4:])
        d+=1
    assert len(clauses)==22656 and d==6951
    return ''.join(' '.join(str(x) for x in c)+' 0\n' for c in clauses).encode()
base=template()
def formula(rows):
    end=6950+len(rows)
    head=f'p cnf {end} {22657+51*len(rows)}\n'.encode()
    parts=[head,base]
    for number,row in enumerate(rows,6951):
        fields=row.split()
        assert len(fields)==4
        literals=[6901+i for i in V]
        for k,field in enumerate(fields):
            x=int(field)
            assert 0<x<2**50
            while x:
                v=x.bit_length()-1
                assert literals[v]==6901+v
                literals[v]=1+6*v+k
                x^=1<<v
        free=[i for i in V if literals[i]>300]
        assert len(free)>=2
        literals.append(5+6*min(free))
        parts.append(''.join(f'-{number} {x} 0\n' for x in literals).encode())
    parts.append((' '.join(map(str,range(6951,end+1)))+' 0\n').encode())
    return b''.join(parts)
def verify(tag,rows):
    p=Path('proofs')/tag
    record=json.loads(p.with_suffix('.json').read_text())
    job,start=map(int,tag.split('-'))
    assert (record['job'],record['begin'],record['end'])==(job,start,start+len(rows))
    assert record['input']==sha256(b''.join(rows)).hexdigest()
    assert record['solve']['exit']==20 and 's UNSATISFIABLE' in record['solve']['stdout'].splitlines()
    assert record['check']['exit']==0 and 's VERIFIED' in record['check']['stdout'].splitlines()
    cnf=formula(rows)
    proof=lzma.decompress(p.with_suffix('.drat.xz').read_bytes())
    assert record['cnf']==sha256(cnf).hexdigest()
    assert record['drat']==sha256(proof).hexdigest()
    with tempfile.TemporaryDirectory(dir='.') as d:
        f=Path(d)/'case.cnf'
        g=Path(d)/'case.drat'
        f.write_bytes(cnf)
        g.write_bytes(proof)
        begin=time.monotonic()
        r=subprocess.run(['./drat-trim',str(f),str(g),'-i','-U','-f'],capture_output=True)
        elapsed=time.monotonic()-begin
        log=(r.stdout+r.stderr).decode().replace('\r','')
        if r.returncode or 's VERIFIED' not in log.splitlines():
            raise RuntimeError((tag,r.returncode,log))
    return tag,len(rows),elapsed,log
def run(jobs,workers):
    n=0
    times=0
    seen=set()
    def collect(fut):
        nonlocal n,times
        tag,count,seconds,log=fut.result()
        print(f'batch {tag} {count} {seconds:.6f}\n{log}',end='',flush=True)
        n+=count
        times+=seconds
        seen.add(tag)
    sizes={}
    for line in Path('split.log').read_text().splitlines():
        if line.startswith('done '):
            a=line.split()
            assert int(a[1]) not in sizes
            sizes[int(a[1])]=int(a[6])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        pending=[]
        for i in jobs:
            with open(f'cubes/{i}.txt','rb') as f:
                start=0
                while rows:=list(islice(f,1024)):
                    tag=f'{i:02d}-{start:07d}'
                    pending.append(pool.submit(verify,tag,rows))
                    start+=len(rows)
                    if len(pending)==workers:collect(pending.pop(0))
                assert start==sizes[i]
        for fut in pending:collect(fut)
    if set(jobs)==set(range(34)):
        assert set(sizes)==set(jobs)
        assert seen=={p.stem for p in Path('proofs').glob('*.json')}
        assert seen=={p.name.split('.')[0] for p in Path('proofs').glob('*.drat.xz')}
    print('VERIFIED',len(seen),'batches covering',n,'cases, checker seconds',times)
if __name__=='__main__':
    resource.setrlimit(resource.RLIMIT_AS,(1500*1024**2,)*2)
    lo,hi,workers=map(int,sys.argv[1:])
    run(range(lo,hi),workers)
